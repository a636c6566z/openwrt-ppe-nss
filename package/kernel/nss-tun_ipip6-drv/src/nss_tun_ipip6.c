/*
 * nss-tun-ipip6-drv -- NSS IPIP6 (IPv4-in-IPv6) tunnel offload.
 *
 * The tunnel lives in its own module. nss-wifi-drv stays the one
 * host driver that owns the NSS core, its rings and its message transport; this
 * module reaches the firmware only through the transport nss-wifi-drv exports
 * (nss_wifi_core_get, nss_msg_send, nss_flow_dyn_alloc/free). For each ip6tnl
 * device it builds the firmware's node pair -- an inner encapsulating node and an
 * outer decapsulating node, cross-referenced by sibling_if_num -- so the firmware
 * can carry IPv4 inside IPv6.
 *
 * The node pair and the create payload follow the vendor NSS tunipip6 ABI
 * (FW 11.4): NSS_DYNAMIC_INTERFACE_TYPE_TUNIPIP6_INNER/OUTER, ENCAP_IF_CREATE
 * to the inner node, DECAP_IF_CREATE to the outer.
 */
/*
 * Lock ordering (process context):
 *
 * There is no total order for the four module mutexes.  The nesting used is:
 *   nss_tun_rule_lock -> nss_tun_lock
 *   nss_tun_rule_lock -> nss_tun_br_lock
 * nss_tun_lock, nss_tun_br_lock and nss_tun_fb_lock are not nested with
 * each other; nss_tun_fb_lock is a leaf.  Release nss_tun_lock before
 * taking another module mutex, and never take nss_tun_rule_lock under
 * nss_tun_lock.
 *
 * RTNL is external to this order.  NETDEV notifier/init paths can hold it
 * before rule/br/tunnel locks, while nss_tun_rule_lock paths use
 * rtnl_trylock() for FDB lookup to avoid an RTNL/rule_lock AB-BA cycle.
 * NETEVENT callbacks can run in atomic context and only schedule work;
 * they must not take these mutexes.
 */
#include <linux/module.h>
#include <linux/mutex.h>
#include <linux/spinlock.h>
#include <linux/workqueue.h>
#include <linux/stddef.h>
#include <linux/atomic.h>
#include <linux/ip.h>
#include <linux/jhash.h>
#include <linux/tcp.h>
#include <linux/udp.h>
#include <linux/netfilter_netdev.h>
#include <net/ip.h>
#include <linux/netdevice.h>
#include <linux/notifier.h>
#include <linux/rtnetlink.h>
#include <net/net_namespace.h>
#include <net/ip6_tunnel.h>
#include <net/dst_cache.h>
#include <net/neighbour.h>
#include <net/netevent.h>
#include <net/route.h>
#include <linux/if_bridge.h>
#include <linux/gfp.h>
#include <linux/dma-mapping.h>
#include <linux/etherdevice.h>
#include <linux/if_ether.h>
#include <nss-wifi-drv/nss_transport.h>
#include <linux/debugfs.h>
#include <linux/if_arp.h>
#include <linux/netfilter.h>
#include <linux/rcupdate.h>
#include <linux/seq_file.h>
#include <linux/slab.h>
#include <linux/unaligned.h>
#include <net/flow_offload.h>
#include <net/dsa.h>
#include <net/pkt_cls.h>
#include <net/netfilter/nf_conntrack.h>
#include <net/netfilter/nf_conntrack_acct.h>
#include <net/netfilter/nf_flow_table.h>

#define NSS_TUNIPIP6_FMR_MAX		255

/*
  * Gate for the outer-v6 rule: the v6 rule that gives the firmware
  * the tunnel's outer connection (flow = local v6, proto 4). Without it
  * the decap direction has no v6 CE entry to match and DL stays in software.
  *
  * The knob doubles as a disarm control: an outer rule of the wrong shape
  * swallows the tunnel's return traffic, so with it OFF nothing in this
  * module changes beyond withdrawing the outer rules -- that is the
  * recovery path if a created rule breaks DL. When ON, the rule is built
  * per tunnel, and only once an inner-v4 rule is installed for that tunnel
  * AND the tunnel's dst_cache is satisfied: UL traffic through ip6_tunnel
  * populates the cache, and only then may the outer rule be created. The
  * setter and the builder live in the outer-rule block below; they are
  * forward-declared here because the parameter is.
 */
/* default ON: build the outer-v6 rule per tunnel. The knob also serves
 * as a debug/disarm control (setting it 0 withdraws the outer rules via
 * nss_tun_outer_disarm_all).
 */
static bool nss_tun_outer_rule = true;
static int nss_tun_outer_rule_set(const char *val,
				  const struct kernel_param *kp);
static void nss_tun_outer_kick_all(void);
static void nss_tun_outer_disarm_all(void);
static void nss_tun_walk_kick(void);
static void nss_tun_bridge_release(struct net_device *br);
static void nss_tun_retiring_collect(int ifindex, struct list_head *reap);
static void nss_tun_retiring_destroy(struct list_head *reap);
static void nss_tun_retiring_reap_ifindex(int ifindex);
static void nss_tun_retiring_reap(void);
static bool nss_tun_retry_retiring_outer(int ifindex);

static const struct kernel_param_ops nss_tun_outer_rule_ops = {
	.set = nss_tun_outer_rule_set,
	.get = param_get_bool,
};
module_param_cb(tunnel_outer_rule, &nss_tun_outer_rule_ops,
		&nss_tun_outer_rule, 0644);
MODULE_PARM_DESC(tunnel_outer_rule, "build the outer-v6 rule per tunnel once UL has populated its dst_cache (default ON; set 0 to withdraw)");

/*
 * Operator override for a bridged egress, used only when the
 * bridge FDB names no member (learning off in the offload setup, or
 * the entry aged out). The value is the firmware number (DSA index)
 * of the WAN member; it is validated against the bridge's actual DSA
 * members on every attempt, so a stale or wrong value resolves to a
 * skip, never to a rule with a guessed port. 0 (default) is pure
 * automatic resolution. This is operator-supplied board knowledge,
 * like the tunnel endpoints themselves.
 */
static int nss_tun_outer_egress_ifnum;
module_param_named(outer_egress_ifnum, nss_tun_outer_egress_ifnum,
		   int, 0644);
MODULE_PARM_DESC(outer_egress_ifnum, "firmware ifnum of the WAN member when the tunnel egress is a bridge and the FDB names none (0 = auto)");

/*
 * The firmware ships with default connection tables and can refuse host
 * registration of additional tables. The vendor 807x NSS driver sends
 * CONN_CFG_RULE only for a requested count other than the default; this
 * driver attempts its own registration behind ce_init. A refusal unmaps
 * and frees the host pages and leaves the firmware's defaults serving; an
 * accepted table is deliberately left mapped at module teardown.
 */
static int nss_tun_ce_init_enable = 1;
module_param_named(ce_init, nss_tun_ce_init_enable, int, 0444);
MODULE_PARM_DESC(ce_init, "attempt host CE table registration at load (default: 1; firmware with its own tables can refuse it, leaving those defaults in service)");

/* One firmware node pair per tunnel device, kept so NETDEV_DOWN can free it. */
struct nss_tun {
	struct list_head list;
	struct net_device *dev;
	int ifindex;
	int inner;
	int outer;
	struct in6_addr local;	/* tunnel local v6 -- offer matching */
	struct in6_addr remote;	/* tunnel remote (AFTR) v6 */
	u32 flowlabel;		/* create payload inputs, compared on NETDEV_CHANGE */
	u32 flags;		/* encoded tunnel flags sent in create */
	u8 hop_limit;		/* hop limit sent in create */
	/* Per-walk deltas banked by the CE walk and flushed into the
	 * device stats at the end of the walk: the firmware reports
	 * per-connection counters per walk, and the device stats are
	 * where ip -s link shows what the offload carried.
	 */
	u64 stats_pending_rx_pkts, stats_pending_tx_pkts;
	u64 stats_pending_rx_bytes, stats_pending_tx_bytes;
};

static DEFINE_MUTEX(nss_tun_lock);
static LIST_HEAD(nss_tun_list);
/* Tunnels kept alive after NETDEV_DOWN because a rule DESTROY failed: the
 * firmware may still reference their dynamic nodes. Freed after a later
 * DESTROY succeeds or at module teardown.
 */
static LIST_HEAD(nss_tun_retiring);
/* NETDEV_CHANGE rebuilt a UP tunnel's node pair from changed create inputs;
 * failed withdrawals leave the old pair in service (fail closed).
 */
static atomic_t nss_tun_param_rebuilds = ATOMIC_INIT(0);
static atomic_t nss_tun_param_failed = ATOMIC_INIT(0);

static struct nss_tun *nss_tun_find(struct net_device *dev)
{
	struct nss_tun *t;

	list_for_each_entry(t, &nss_tun_list, list)
		if (t->dev == dev)
			return t;
	return NULL;
}

/* The managed tunnel on @ifindex, or NULL. The CE walk banks stats under
 * the rule lock, so nss_tun_lock is taken inside it; no path takes the
 * rule lock under nss_tun_lock. The returned entry is only stable while
 * the caller holds nss_tun_rule_lock: tunnel teardown withdraws its rules
 * under that lock before freeing the entry.
 */
static struct nss_tun *nss_tun_by_ifindex(int ifindex)
{
	struct nss_tun *t;

	mutex_lock(&nss_tun_lock);
	list_for_each_entry(t, &nss_tun_list, list)
		if (t->ifindex == ifindex) {
			mutex_unlock(&nss_tun_lock);
			return t;
		}
	mutex_unlock(&nss_tun_lock);
	return NULL;
}

/* Build { cmn header + create payload } and send it to one node. nss_msg_send
 * fills version/len and waits for the firmware's answer.
 */
static int nss_tun_send_create(struct nss_core *core, int if_num, u32 type,
			       const struct nss_tunipip6_create_msg *create)
{
	struct {
		struct nss_cmn_msg cm;
		struct nss_tunipip6_create_msg tun;
	} msg = {};

	msg.cm.interface = if_num;
	msg.cm.type = type;
	msg.tun = *create;
	return nss_msg_send(core, &msg, sizeof(msg));
}

/* RX callback for the tunnel inner (encap) node. The firmware's
  * decapsulation exception for a flow that has no inner connection entry
  * arrives on the inner node's interface number as bare IP (the firmware
  * already stripped the outer header), which nss_data_recv()'s generic
  * Ethernet path would misparse. The callback routes the inner packet and,
  * mirroring the vendor tunipip6 glue, hands a downlink packet (route not
  * crossing another tunnel) back up the stack with netif_receive_skb(),
  * while an uplink packet whose route still crosses a tunnel is
  * re-encapsulated and transmitted. This is what lets a not-yet-offloaded
  * flow's SYN-ACK reach conntrack and establish.
  */
static void nss_tun_encap_exception(struct net_device *dev, struct sk_buff *skb,
			    struct napi_struct *napi)
{
	const struct net_device_ops *ops = dev->netdev_ops;
	struct netdev_queue *queue;
	struct iphdr *iph;
	struct rtable *rt;
	struct flowi4 fl4 = {};
	unsigned int hlen;
	u16 tot_len;
	int cpu;

	if (unlikely(!pskb_may_pull(skb, sizeof(struct iphdr))))
		goto drop;
	skb_reset_network_header(skb);
	iph = ip_hdr(skb);
	if (iph->version != IPVERSION)
		goto drop;

	/* Only the destination and the DF bit are read here, both inside the
	 * fixed header, but the uplink branch hands the packet to the tunnel
	 * with no further validation -- the downlink branch goes through
	 * ip_rcv(), which checks it again -- so a truncated or
	 * self-contradictory header is rejected here. The buffer is linear
	 * and exactly the payload the firmware reported, so the pull is a
	 * length check. Padding behind the inner packet can make the buffer
	 * longer than tot_len; the tunnel should carry the packet, so trim.
	 */
	hlen = (unsigned int)iph->ihl << 2;
	if (hlen < sizeof(*iph) || !pskb_may_pull(skb, hlen))
		goto drop;
	tot_len = ntohs(iph->tot_len);
	if (tot_len < hlen || skb->len < tot_len)
		goto drop;
	if (skb->len > tot_len)
		__skb_trim(skb, tot_len);

	/* The tunnel device's own netns: interface indexes and the FIB are
	 * per-netns, and the node this packet came from is bound in it.
	 * Resolve without an oif first: the route itself decides whether the
	 * destination is local (deliver up) or behind a tunnel (xmit). Only
	 * when that route selects a different ip6tnl device is the lookup
	 * redone pinned to this device, so another tunnel's dst is not paired
	 * with this device's xmit path. An oif-pinned lookup for a LAN
	 * destination resolves through the tunnel instead of the local route.
	 */
	fl4.daddr = iph->daddr;
	rt = ip_route_output_key(dev_net(dev), &fl4);
	if (IS_ERR(rt))
		goto drop;

	if (rt->dst.dev->type == ARPHRD_TUNNEL6 && rt->dst.dev != dev) {
		ip_rt_put(rt);
		fl4 = (struct flowi4){};
		fl4.daddr = iph->daddr;
		fl4.flowi4_oif = dev->ifindex;
		rt = ip_route_output_key(dev_net(dev), &fl4);
		if (IS_ERR(rt))
			goto drop;
	}

	if (rt->dst.dev->type != ARPHRD_TUNNEL6) {
		skb->dev = dev;
		skb->protocol = htons(ETH_P_IP);
		skb->pkt_type = PACKET_HOST;
		skb->skb_iif = dev->ifindex;
		skb->ip_summed = CHECKSUM_NONE;
		ip_rt_put(rt);
		netif_receive_skb(skb);
		return;
	}

	skb_dst_drop(skb);
	skb_dst_set(skb, &rt->dst);
	if (!(iph->frag_off & htons(IP_DF)))
		skb->ignore_df = true;
	skb->protocol = htons(ETH_P_IP);
	skb->pkt_type = PACKET_HOST;
	skb->skb_iif = dev->ifindex;
	skb->dev = dev;
	skb->ip_summed = CHECKSUM_NONE;
	cpu = smp_processor_id();
	queue = skb_get_tx_queue(dev, skb);
	HARD_TX_LOCK(dev, queue, cpu);
	if (unlikely(netif_xmit_frozen_or_stopped(queue))) {
		HARD_TX_UNLOCK(dev, queue);
		skb_dst_drop(skb);
		dev_kfree_skb_any(skb);
		return;
	}
	ops->ndo_start_xmit(skb, dev);
	HARD_TX_UNLOCK(dev, queue);
	return;

drop:
	dev_kfree_skb_any(skb);
}

static int nss_tun_create(struct net_device *dev)
{
	struct ip6_tnl *tun = netdev_priv(dev);
	struct flowi6 *fl6 = &tun->fl.u.ip6;
	struct nss_tunipip6_create_msg create = {};
	struct nss_core *core = nss_wifi_core_get();
	struct nss_tun *t;
	bool retiring = false;
	int i, inner, outer, ret;

	if (!core)
		return -ENODEV;

	/* NETDEV_UP can reach a device already on the
	 * list (a replayed register event, or an up after a failed
	 * first attempt): allocating a second node pair would leak the
	 * first and free() only one.
	 */
	mutex_lock(&nss_tun_lock);
	list_for_each_entry(t, &nss_tun_list, list)
		if (t->ifindex == dev->ifindex) {
			mutex_unlock(&nss_tun_lock);
			return 0;
		}
	list_for_each_entry(t, &nss_tun_retiring, list)
		if (t->ifindex == dev->ifindex) {
			retiring = true;
			break;
		}
	mutex_unlock(&nss_tun_lock);

	/* ipip6 kind only. The kernel's fallback device (ip6tnl0: kind
	 * ip6ip6, DOWN at boot, parms.proto IPPROTO_IPV6) and a plain ip6ip6 tunnel
	 * have the same proto and are not tunipip6 offload targets. The 807x NSS
	 * vendor client filters by ARPHRD_TUNNEL6 only; the IPQ95xx PPE client adds
	 * its own NETDEV_REGISTER fallback check. parms.proto == IPPROTO_IPIP is
	 * exactly the ipip6 kind.
	 */
	if (tun->parms.proto != IPPROTO_IPIP)
		return 0;

	/* An ifindex cannot be rebuilt while its previous nodes are held
	 * for a firmware rule whose DESTROY is still pending.
	 */
	if (retiring && !nss_tun_retry_retiring_outer(dev->ifindex)) {
		pr_warn_ratelimited("nss-tun-ipip6: %s retiring tunnel still has a pending destroy\n",
				    dev->name);
		return -EBUSY;
	}

	inner = nss_flow_dyn_alloc(core, NSS_DYNAMIC_INTERFACE_TYPE_TUNIPIP6_INNER);
	if (inner < 0)
		return inner;
	outer = nss_flow_dyn_alloc(core, NSS_DYNAMIC_INTERFACE_TYPE_TUNIPIP6_OUTER);
	if (outer < 0) {
		nss_flow_dyn_free(core, NSS_DYNAMIC_INTERFACE_TYPE_TUNIPIP6_INNER, inner);
		return outer;
	}
	nss_flow_reg_iface(core, inner, dev);
	nss_flow_reg_iface(core, outer, dev);
	nss_flow_reg_rx_cb(core, inner, nss_tun_encap_exception);

	for (i = 0; i < 4; i++) {
		create.saddr[i] = ntohl(fl6->saddr.s6_addr32[i]);
		create.daddr[i] = ntohl(fl6->daddr.s6_addr32[i]);
	}
	create.flowlabel = fl6->flowlabel;
	create.flags = ntohl(tun->parms.flags);
	create.hop_limit = tun->parms.hop_limit;
	create.ttl_inherit = false;
	create.tos_inherit = true;
	create.frag_id_update = false;
	create.fmr_max = NSS_TUNIPIP6_FMR_MAX;

	/* The encapsulating (inner) node is created first, pointing at its outer
	 * sibling; then the decapsulating (outer) node points back at the inner.
	 */
	create.sibling_if_num = outer;
	ret = nss_tun_send_create(core, inner, NSS_TUNIPIP6_TX_ENCAP_IF_CREATE, &create);
	if (ret)
		goto err;
	create.sibling_if_num = inner;
	ret = nss_tun_send_create(core, outer, NSS_TUNIPIP6_TX_DECAP_IF_CREATE, &create);
	if (ret)
		goto err;

	t = kzalloc(sizeof(*t), GFP_KERNEL);
	if (!t) {
		ret = -ENOMEM;
		goto err;
	}
	t->dev = dev;
	t->ifindex = dev->ifindex;
	t->inner = inner;
	t->outer = outer;
	t->local = fl6->saddr;
	t->remote = fl6->daddr;
	t->flowlabel = fl6->flowlabel;
	t->flags = create.flags;
	t->hop_limit = create.hop_limit;
	dev_hold(dev);
	mutex_lock(&nss_tun_lock);
	list_add(&t->list, &nss_tun_list);
	mutex_unlock(&nss_tun_lock);
	netdev_info(dev, "nss tunipip6 nodes built: inner %d outer %d\n", inner, outer);
	return 0;

err:
	nss_flow_unreg_rx_cb(core, inner);
	nss_flow_unreg_iface(core, inner);
	nss_flow_unreg_iface(core, outer);
	nss_flow_dyn_free(core, NSS_DYNAMIC_INTERFACE_TYPE_TUNIPIP6_OUTER, outer);
	nss_flow_dyn_free(core, NSS_DYNAMIC_INTERFACE_TYPE_TUNIPIP6_INNER, inner);
	return ret;
}

/* Defined with the rule table below: withdraw every installed rule that
 * points at the tunnel on @ifindex, so no rule outlives the firmware nodes
 * it names. Called before the nodes are freed.
 */
static bool nss_tun_rules_withdraw_tun(int ifindex, bool drop_on_fail);

/* Defined in the outer-rule block below: withdraw (and drop the record
 * of) the outer-v6 rule of the tunnel on @ifindex. Returns true when a
 * failed DESTROY left the record pending, so its tunnel nodes must stay
 * alive. The caller of nss_tun_rules_withdraw_tun() holds the rule lock,
 * and so does this.
 * nss_tun_dir_ifnum() is defined with the flow backend further down; the
 * outer rule's egress resolution uses it too.
 */
static bool nss_tun_outer_withdraw_tun(int ifindex);
static void nss_tun_outer_withdraw_all(void);
static int nss_tun_dir_ifnum(int ifindex, int *ifnum, u32 *mtu);

/* Free an entry already removed from the list, with its firmware nodes.
 * nss_tun_free() below removes the entry from the list first, so this
 * must not search the list again: the re-search would find nothing and
 * return early, leaking the nodes, the dev reference and the entry.
 */
static void nss_tun_destroy(struct nss_tun *t)
{
	struct nss_core *core = nss_wifi_core_get();

	if (core) {
		nss_flow_unreg_rx_cb(core, t->inner);
		nss_flow_unreg_iface(core, t->inner);
		nss_flow_unreg_iface(core, t->outer);
		nss_flow_dyn_free(core, NSS_DYNAMIC_INTERFACE_TYPE_TUNIPIP6_OUTER, t->outer);
		nss_flow_dyn_free(core, NSS_DYNAMIC_INTERFACE_TYPE_TUNIPIP6_INNER, t->inner);
	}
	if (t->dev)
		dev_put(t->dev);
	kfree(t);
}

static void nss_tun_retiring_collect(int ifindex, struct list_head *reap)
{
	struct nss_tun *t, *tmp;

	mutex_lock(&nss_tun_lock);
	list_for_each_entry_safe(t, tmp, &nss_tun_retiring, list)
		if (ifindex < 0 || t->ifindex == ifindex)
			list_move_tail(&t->list, reap);
	mutex_unlock(&nss_tun_lock);
}

static void nss_tun_retiring_destroy(struct list_head *reap)
{
	struct nss_tun *t, *tmp;

	list_for_each_entry_safe(t, tmp, reap, list) {
		list_del(&t->list);
		nss_tun_destroy(t);
	}
}

static void nss_tun_retiring_reap_ifindex(int ifindex)
{
	LIST_HEAD(reap);

	nss_tun_retiring_collect(ifindex, &reap);
	nss_tun_retiring_destroy(&reap);
}

static void nss_tun_retiring_reap(void)
{
	nss_tun_retiring_reap_ifindex(-1);
}

static void nss_tun_free(struct net_device *dev)
{
	struct nss_tun *t;
	bool outer_pending;

	mutex_lock(&nss_tun_lock);
	t = nss_tun_find(dev);
	if (t)
		list_del(&t->list);
	mutex_unlock(&nss_tun_lock);

	if (!t)
		return;

	/* The tunnel is going away: withdraw any rule still here while the
	 * nodes they name exist. Depending on netdevice notifier order the
	 * flowtable's FLOW_CLS_DESTROY has already taken some, sending
	 * DESTROY there for live installed rules before the nodes are freed.
	 */
	outer_pending = nss_tun_rules_withdraw_tun(t->ifindex, true);
	if (outer_pending) {
		/* A firmware rule may still name the outer node: keep the
		 * node pair until a retry succeeds, instead of freeing nodes
		 * the rule points at. Release the receive callback and the
		 * interface bindings before retiring the pair, and drop the
		 * device reference, so the pending firmware state does not
		 * hold the netdevice unregister waiting.
		 */
		struct nss_core *core = nss_wifi_core_get();

		if (core) {
			nss_flow_unreg_rx_cb(core, t->inner);
			nss_flow_unreg_iface(core, t->inner);
			nss_flow_unreg_iface(core, t->outer);
		}
		t->dev = NULL;
		dev_put(dev);
		mutex_lock(&nss_tun_lock);
		list_add_tail(&t->list, &nss_tun_retiring);
		mutex_unlock(&nss_tun_lock);
		pr_warn_ratelimited("nss-tun-ipip6: %s retiring tunnel nodes until outer destroy succeeds\n",
				    dev->name);
		return;
	}
	nss_tun_destroy(t);
}

struct nss_tun_rule;
static void nss_tun_mtu_changed(struct net_device *dev);
static void nss_tun_param_changed(struct net_device *dev);

static int nss_tun_netdev_event(struct notifier_block *nb, unsigned long event,
			    void *ptr)
{
	struct net_device *dev = netdev_notifier_info_to_dev(ptr);

	if (event == NETDEV_UNREGISTER && netif_is_bridge_master(dev)) {
		nss_tun_bridge_release(dev);
		return NOTIFY_DONE;
	}
	if (dev->type != ARPHRD_TUNNEL6)
		return NOTIFY_DONE;

	if (event == NETDEV_UP)
		nss_tun_create(dev);
	else if (event == NETDEV_DOWN)
		nss_tun_free(dev);
	else if (event == NETDEV_CHANGEMTU)
		nss_tun_mtu_changed(dev);
	else if (event == NETDEV_CHANGE)
		nss_tun_param_changed(dev);

	return NOTIFY_DONE;
}

static struct notifier_block nss_tun_nb = {
	.notifier_call = nss_tun_netdev_event,
};

/*
 * NSS FW connection-engine (CE) table registration using the FW 11.4 ABI
 * from vendor qca-nss-drv (nss_ipv4.h / nss_ipv6.h). The firmware has its own
 * CE/CME tables and can refuse host table registration, leaving its defaults
 * serving. An accepted registration's DMA-bound pages are deliberately left
 * mapped at module teardown; a refusal unmaps and frees them. Registration is
 * once per family, load-triggered and idempotent.
 * Type numbers and payload layout mirror the vendor byte for byte.
 */
#define NSS_CE_CONN_TABLE_SIZE_MSG	10
#define NSS_CE_CONN_CFG_RULE_MSG	5
#define NSS_CE_NUM_CONN_REQUEST		1024
#define NSS_CE_MAX_CONN			4096
#define NSS_CE_MAX_TABLE_BYTES		(1U << 20)
/* Interface numbers the firmware dispatches on (nss-wifi-drv nss_drv.h):
 * NSS_SPECIAL_IF_START(156) + 5 (IPv4) / + 7 (IPv6).
 */
#define NSS_CE_IPV4_IF_NUM			161
#define NSS_CE_IPV6_IF_NUM			163

struct nss_conn_table_size_msg {
	__be32 num_conn;
	__be32 ce_table_size;
	__be32 cme_table_size;
};

struct nss_conn_cfg_rule_msg {
	__be32 num_conn;
	__be32 ce_mem;
	__be32 cme_mem;
};

struct nss_conn_table_size_xact {
	struct nss_cmn_msg cm;
	struct nss_conn_table_size_msg size;
};

struct nss_conn_cfg_rule_xact {
	struct nss_cmn_msg cm;
	struct nss_conn_cfg_rule_msg cfg;
};

/* A table the firmware accepted outlives the module on purpose (the firmware
 * DMAs it); accepted pages are deliberately not unmapped at module teardown.
 * A refused registration is unmapped and freed in nss_tun_ce_init_family().
 * nss_tun_ce_registered[] keeps the accepted registration one-shot per
 * family; the accepted page pointers, DMA addresses and sizes have no
 * reader after the configuration message is sent, so they are not kept.
 */
static bool nss_tun_ce_registered[2];

static int nss_tun_ce_init_family(struct nss_core *core, int if_num, int slot,
				  const char *name)
{
	struct device *dev = nss_wifi_dev_get();
	struct nss_conn_table_size_xact size = {};
	struct nss_conn_cfg_rule_xact cfg = {};
	void *ce_mem, *cme_mem;
	dma_addr_t ce_dma, cme_dma;
	unsigned long ce_order, cme_order;
	u32 ce_size, cme_size, num_conn = NSS_CE_NUM_CONN_REQUEST;
	int ret;

	if (!dev)
		return -ENODEV;
	if (nss_tun_ce_registered[slot])	/* idempotent: one shot per family */
		return -EALREADY;

	/* type 10: how large must the CE/CME tables be for NSS_CE_NUM_CONN? */
	size.cm.interface = if_num;
	size.cm.type = NSS_CE_CONN_TABLE_SIZE_MSG;
	size.size.num_conn = htonl(NSS_CE_NUM_CONN_REQUEST);
	ret = nss_msg_send(core, &size, sizeof(size));
	if (ret)
		return ret;
	if (size.cm.error)
		return -EIO;
	ce_size = ntohl(size.size.ce_table_size);
	cme_size = ntohl(size.size.cme_table_size);
	/* The vendor carries the count the firmware answered with into the
	 * configuration message (nss_ipv4_update_conn_count_callback reads
	 * num_conn back from the size answer); do the same, so a count the
	 * firmware adjusted is used rather than silently overwritten by the
	 * requested one.
	 */
	if (ntohl(size.size.num_conn))
		num_conn = ntohl(size.size.num_conn);
	if (!ce_size || !cme_size ||
	    ce_size > NSS_CE_MAX_TABLE_BYTES ||
	    cme_size > NSS_CE_MAX_TABLE_BYTES ||
	    !num_conn || num_conn > NSS_CE_MAX_CONN)
		return -EINVAL;

	ce_order = get_order(ce_size);
	cme_order = get_order(cme_size);
	ce_mem = (void *)__get_free_pages(GFP_KERNEL | __GFP_ZERO, ce_order);
	cme_mem = (void *)__get_free_pages(GFP_KERNEL | __GFP_ZERO, cme_order);
	if (!ce_mem || !cme_mem) {
		ret = -ENOMEM;
		goto err_pages;
	}

	/* The firmware writes the CE/CME tables (the
	 * connection entries it builds and updates); DMA_TO_DEVICE only
	 * covers the host-side init. Bidirectional is the correct
	 * ownership for a table both sides write.
	 */
	ce_dma = dma_map_single(dev, ce_mem, ce_size, DMA_BIDIRECTIONAL);
	cme_dma = dma_map_single(dev, cme_mem, cme_size, DMA_BIDIRECTIONAL);
	if (dma_mapping_error(dev, ce_dma) || dma_mapping_error(dev, cme_dma)) {
		ret = -EIO;
		goto err_unmap;
	}
	/* The firmware message carries the DMA address in 32 bits. */
	if ((u64)ce_dma > U32_MAX || (u64)cme_dma > U32_MAX) {
		ret = -ERANGE;
		goto err_unmap;
	}

	/* type 5: register the tables with the firmware. */
	cfg.cm.interface = if_num;
	cfg.cm.type = NSS_CE_CONN_CFG_RULE_MSG;
	cfg.cfg.num_conn = htonl(num_conn);
	cfg.cfg.ce_mem = (__force __be32)(unsigned int)ce_dma;
	cfg.cfg.cme_mem = (__force __be32)(unsigned int)cme_dma;
	ret = nss_msg_send(core, &cfg, sizeof(cfg));
	/* nss_msg_send() waits for the transaction and copies the reply back
	 * into the caller's buffer. A firmware EMSG response also lands in
	 * cm.error; log its own error code before unwinding.
	 */
	if (cfg.cm.error) {
		pr_info("nss-tun-ipip6: %s CE table registration refused by the firmware: error %u (its default tables keep serving)\n",
			name, cfg.cm.error);
		ret = -EIO;
		goto err_unmap;
	}
	if (ret)
		goto err_unmap;

	nss_tun_ce_registered[slot] = true;
	pr_info("nss-tun-ipip6: %s CE init: %u conn (asked %u), ce %u B, cme %u B, ce dma %pad\n",
		name, num_conn, NSS_CE_NUM_CONN_REQUEST, ce_size, cme_size,
		&ce_dma);
	return 0;

err_unmap:
	/* Unmap only what mapped: each address is tested separately, so
	 * an address that never mapped is not unmapped.
	 */
	if (!dma_mapping_error(dev, ce_dma))
		dma_unmap_single(dev, ce_dma, ce_size, DMA_BIDIRECTIONAL);
	if (!dma_mapping_error(dev, cme_dma))
		dma_unmap_single(dev, cme_dma, cme_size, DMA_BIDIRECTIONAL);
err_pages:
	if (ce_mem)
		free_pages((unsigned long)ce_mem, ce_order);
	if (cme_mem)
		free_pages((unsigned long)cme_mem, cme_order);
	return ret;
}

static void nss_tun_ce_init(void)
{
	struct nss_core *core = nss_wifi_core_get();
	int ret;

	if (!core)
		return;
	ret = nss_tun_ce_init_family(core, NSS_CE_IPV4_IF_NUM, 0, "ipv4");
	if (ret)
		pr_info("nss-tun-ipip6: ipv4 CE tables not registered (%d); the firmware's defaults serve the rules\n",
			ret);
	ret = nss_tun_ce_init_family(core, NSS_CE_IPV6_IF_NUM, 1, "ipv6");
	if (ret)
		pr_info("nss-tun-ipip6: ipv6 CE tables not registered (%d); the firmware's defaults serve the rules\n",
			ret);
}

/*
 * Inner-v4 rule: the ECM-equivalent, built here in the tunnel module.
 *
 * nss_flow_replace() refuses every tunnel flow (not-ours, no ifnum for
 * the tunnel, tunnel encap action), so the inner-v4 rule is built here
 * from the conntrack entry. The field assignments follow the vendor
 * ECM's ported-IPv4 rule and nss-wifi-drv's nss_flow_send_v4(); the
 * vendor-side derivations -- the FROM/TO interface hierarchies, the
 * hierarchy top in the nexthops, the node-address pairing -- are recorded
 * in analysis/t33-ecm-fields.md.
 *
 * Interface numbers name one end each:
 *   flow_interface_num   = the LAN port (the FROM side)
 *   return_interface_num = the tunnel's inner node (the TO side)
 * The flowtable records the tunnel-side tuple's iifidx as the underlay
 * device, never the tunnel, so the inner node comes from the tuple's
 * tunnel endpoints, not from a direction's ingress. A DNAT-inbound
 * connection (external to a redirected LAN host) enters at the tunnel
 * instead, so the two numbers swap for those (r->tun_side_orig). The
 * tuple/xlate fields need no swap: the two conntrack tuples already
 * differ by exactly the DNAT rewrite, in both directions. Each nexthop
 * repeats its own interface number: a zero nexthop names interface 0, and
 * the bridge above the LAN port has no NSS number of its own here.
 *
 * MACs follow the direction roles: flow_mac is the REPLY direction's
 * rewritten dst MAC (the LAN host), return_mac the ORIGINAL direction's
 * (the WAN next hop). No post-NAT overwrite is needed -- the ORIGINAL
 * direction's mangle already carries the post-NAT next-hop MAC -- so a
 * DNAT-inbound rule carries the same two fields with the two MACs
 * exchanged, each still the mangle of the direction that delivers it.
 *
 * One rule per connection, keyed by the conntrack entry. Each direction's
 * offer fills its own half (seen bitmask); the rule goes out only once
 * both halves are seen. A refresh that changes a direction's MAC or ifnum
 * re-sends the create without withdrawing first: if the create then fails
 * the old rule is still in the firmware and the flow keeps working, only
 * with the stale next hop. FLOW_CLS_DESTROY sends the destroy and drops
 * the entry; the first destroy takes it down and the second finds nothing.
 *
 * No flow is ever claimed twice: nss_flow_replace() keeps refusing tunnel
 * flows. The outer-v6 rule is per tunnel, in its own block below, behind
 * the tunnel_outer_rule knob (default ON).
 */

struct nss_tun_dir {
	int ifnum;
	u32 mtu;
	u8 mac[ETH_ALEN];
};

struct nss_tun_rule {
	struct list_head list;
	struct hlist_node hnode;	/* tuple hash index (nss_tun_rule_hash) */
	u32 gen;			/* creation generation (stale-FLUSH guard) */
	struct nf_conn *ct;		/* key: one entry per connection; the rule
					 * holds a conntrack reference so the key's
					 * address stays unique while it is visible
					 */
	struct flow_offload *flow;	/* identity only: compared, never
					 * dereferenced, and no reference is
					 * held (unlike ct above). A rebuilt
					 * flow for the same ct replaces it;
					 * the tuple check in the stats path
					 * covers address reuse.
					 */
	int tun_ifindex;		/* the managed tunnel carrying it */
	int inner;			/* that tunnel's inner node ifnum */
	bool tun_side_orig;		/* the tunnel record sits on the ORIGINAL
					 * tuple: the flow direction enters
					 * at the tunnel side (DNAT inbound)
					 */
	struct nss_tun_dir dir[FLOW_OFFLOAD_DIR_MAX];
	u8 seen;			/* BIT(dir) per direction seen */
	u8 protocol;
	u32 priority;
	bool installed;
	bool refresh_pending;		/* re-create failed while the old rule may still be live */
	bool withdraw_pending;		/* DESTROY failed; rule kept for retry */
	unsigned long lastused;		/* jiffies of the last connection-engine walk touch */
	u64 rx_pkts, tx_pkts;		/* packets the firmware carried for this rule
					 * (u64: a u32 wraps after a few hours
					 * at full rate, turning STATS deltas
					 * huge)
					 */
	u64 rx_bytes, tx_bytes;		/* bytes the firmware carried for this rule */
	/* Per conntrack-direction counts taken from the WAN-side tap only:
	 * every packet crosses that tap once (return_rx for traffic arriving
	 * from WAN, return_tx for traffic leaving to WAN), so ORIGINAL and
	 * REPLY each get their own packet exactly once.
	 */
	u64 ct_pkts[FLOW_OFFLOAD_DIR_MAX], ct_bytes[FLOW_OFFLOAD_DIR_MAX];
	u64 last_stats_pkts[FLOW_OFFLOAD_DIR_MAX]; /* STATS delta base */
	u64 last_stats_bytes[FLOW_OFFLOAD_DIR_MAX];
	struct nss_ipv4_5tuple tuple;	/* stored at create; destroy reuses it */
};

static LIST_HEAD(nss_tun_rules);
/* Rules are indexed by their 5-tuple so the connection-engine walk
 * finds a rule without scanning the list (one bucket per hash).
 */
#define NSS_TUN_RULE_HASH_BITS	10
static struct hlist_head nss_tun_rule_hash[1 << NSS_TUN_RULE_HASH_BITS];
static u32 nss_tun_rule_gen;
static DEFINE_MUTEX(nss_tun_rule_lock);
static u32 nss_tun_rule_pushed, nss_tun_rule_failed;
static u64 nss_tun_rule_destroyed, nss_tun_rule_destroy_failed,
	nss_tun_rule_destroy_dropped;

/*
  * Connection-engine walk: paging the firmware for its own view.
  *
  * The firmware holds one connection entry (CE) per offloaded connection
  * and drops it on the terminal event (or ages it out). The host learns
  * nothing by sitting still: it must page the CE table --
  * CONN_STATS_SYNC_MANY (type 7), index/size in, next/count/conn_sync[]
  * out -- to see which entries the firmware still holds, refresh their
  * liveness, and collect the statistics. One walk serves every
  * connection, so a single delayed work does it for all the tunnel rules.
  * Without it the host tears rules down on its own schedule and the
  * DESTROY that follows lands after the firmware already flushed the entry
  * (the error-5 misses).
  *
  * Each record is matched to a rule by its 5-tuple. A record that still
  * carries traffic refreshes the rule (the host-side counterpart of the
  * firmware's defunct-timer touch) and banks its counters; a record flagged
  * FLUSH/EVICT is the firmware saying the entry is gone: its last interval
  * is banked first, then the rule's installed flag is retired so the next
  * offer re-establishes it instead of trusting a stale rule.
  *
  * The walk is read-only against the data path: it never changes what the
  * firmware carries, it only observes. Gated by the ce_walk knob.
  */
#define NSS_TUN_WALK_BUF	1984	/* == nss-wifi-drv NSS_EMPTY_BUFFER_SIZE */
#define NSS_TUN_WALK_ROUNDS	8

static int nss_tun_ce_walk_enable = 1;

static int nss_tun_ce_walk_set(const char *val, const struct kernel_param *kp)
{
	int ret = param_set_int(val, kp);

	if (!ret && READ_ONCE(nss_tun_ce_walk_enable))
		nss_tun_walk_kick();
	return ret;
}

static const struct kernel_param_ops nss_tun_ce_walk_ops = {
	.set = nss_tun_ce_walk_set,
	.get = param_get_int,
};

module_param_cb(ce_walk, &nss_tun_ce_walk_ops, &nss_tun_ce_walk_enable, 0644);
MODULE_PARM_DESC(ce_walk, "page the firmware CE table (CONN_STATS_SYNC_MANY) to observe tunnel rules (default: 1)");

static unsigned int nss_tun_walk_period_ms = 100;

/* A negative value would become a huge unsigned delay and a zero one a
 * busy loop. Clamp on write so the parameter value always matches the
 * delay in effect.
 */
#define NSS_TUN_WALK_PERIOD_MAX_MS 60000

static int nss_tun_walk_period_set(const char *val,
				   const struct kernel_param *kp)
{
	return param_set_uint_minmax(val, kp, 1, NSS_TUN_WALK_PERIOD_MAX_MS);
}

static const struct kernel_param_ops nss_tun_walk_period_ops = {
	.set = nss_tun_walk_period_set,
	.get = param_get_uint,
};

module_param_cb(ce_walk_period_ms, &nss_tun_walk_period_ops,
		&nss_tun_walk_period_ms, 0644);
MODULE_PARM_DESC(ce_walk_period_ms, "interval between CE table walks, ms (1-60000)");

static int nss_tun_destroy_defer = 1;
module_param_named(destroy_defer, nss_tun_destroy_defer, int, 0644);
MODULE_PARM_DESC(destroy_defer, "1 (default): drop the rule on teardown without sending DESTROY_RULE and let the firmware age the CE out; 0: send the destroy on every teardown");
/* Aging alone is enough: the firmware ages the connection entry out on
 * its own, so a teardown needs no DESTROY_RULE.
 */

static u64 nss_tun_walk_req, nss_tun_walk_rec, nss_tun_walk_touch,
	nss_tun_walk_gone, nss_tun_walk_miss, nss_tun_walk_err,
	nss_tun_walk_stale;
static unsigned int nss_tun_walk_err_streak;
#define NSS_TUN_WALK_BACKOFF_MAX	16
static u16 nss_tun_walk_index;
static void nss_tun_walk_fn(struct work_struct *work);
static DECLARE_DELAYED_WORK(nss_tun_walk_work, nss_tun_walk_fn);
/* The walk gets its own workqueue (it does blocking firmware
 * round-trips; the shared power-efficient queue would couple it to unrelated
 * work) and one preallocated message buffer (no per-cycle allocation).
 */
static struct workqueue_struct *nss_tun_walk_wq;
static struct nss_ipv4_msg *nss_tun_walk_buf;
static u32 nss_tun_walk_start_gen;

/* The firmware sends the per-connection sync record that reports a
 * connection flushed or evicted unasked, on the receive path; the sweep
 * that returns records paged from the table sees only the entries that
 * are still there. This queue carries those terminal records from the
 * receive callback to the work context, where the rule lock may be taken.
 */
struct nss_tun_notify_rec {
	struct list_head list;
	u32 gen;
	struct nss_ipv4_conn_sync s;
};
static LIST_HEAD(nss_tun_notify_list);
static DEFINE_SPINLOCK(nss_tun_notify_lock);
static void nss_tun_notify_fn(struct work_struct *work);
static DECLARE_WORK(nss_tun_notify_work, nss_tun_notify_fn);
static atomic64_t nss_tun_notify_rx, nss_tun_notify_drop;
static u64 nss_tun_notify_rec, nss_tun_notify_touch, nss_tun_notify_gone,
	nss_tun_notify_miss, nss_tun_notify_stale;

/* Bucket for a rule's (or a firmware record's) 5-tuple. */
static u32 nss_tun_tuple_hash5(u32 flow_ip, u32 flow_ident, u32 return_ip,
			       u32 return_ident, u8 protocol)
{
	u32 key[5];

	key[0] = flow_ip;
	key[1] = flow_ident;
	key[2] = return_ip;
	key[3] = return_ident;
	key[4] = protocol;
	return jhash(key, sizeof(key), 0) & (ARRAY_SIZE(nss_tun_rule_hash) - 1);
}

/* Fill the rule's tuple from the conntrack entry, the same host-endian
 * words the create message uses. Caller holds rule_lock and has set
 * r->protocol.
 */
static void nss_tun_rule_set_tuple(struct nss_tun_rule *r, struct nf_conn *ct)
{
	const struct nf_conntrack_tuple *o =
		&ct->tuplehash[IP_CT_DIR_ORIGINAL].tuple;

	r->tuple.flow_ip = ntohl(o->src.u3.ip);
	r->tuple.flow_ident = ntohs(o->src.u.all);
	r->tuple.return_ip = ntohl(o->dst.u3.ip);
	r->tuple.return_ident = ntohs(o->dst.u.all);
	r->tuple.protocol = r->protocol;
}

/* Add a u64 delta to one conntrack direction in u32-sized pieces: the
 * accounting API takes u32 counts and a long flow interval can exceed it.
 */
static void nss_tun_ct_credit(struct nss_tun_rule *r, u32 dir,
			      u64 pkts, u64 bytes)
{
	while (pkts || bytes) {
		u32 ppkts = pkts > ~0U ? ~0U : (u32)pkts;
		u32 pbytes = bytes > ~0U ? ~0U : (u32)bytes;

		nf_ct_acct_add(r->ct, dir, ppkts, pbytes);
		pkts -= ppkts;
		bytes -= pbytes;
	}
}

/* Credit the rule's accumulated per-direction delta, compared with what
 * the flowtable STATS callback already sent, directly to conntrack. Used
 * on the terminal FLUSH/EVICT record: installed is cleared before a later
 * STATS can run, so this final interval would otherwise never reach the
 * ct counters.
 */
static void nss_tun_ct_flush_delta(struct nss_tun_rule *r)
{
	int dir;

	for (dir = 0; dir < FLOW_OFFLOAD_DIR_MAX; dir++) {
		u64 dp = r->ct_pkts[dir] - r->last_stats_pkts[dir];
		u64 db = r->ct_bytes[dir] - r->last_stats_bytes[dir];

		if (dp || db)
			nss_tun_ct_credit(r, dir, dp, db);
		r->last_stats_pkts[dir] = r->ct_pkts[dir];
		r->last_stats_bytes[dir] = r->ct_bytes[dir];
	}
}

/*
 * Fold one firmware sync record's firmware-carried counters into the rule
 * and the tunnel's pending device stats. Caller holds rule_lock. A
 * FLUSH/EVICT record is the last interval the firmware carried before it
 * dropped the entry; banking it keeps that interval in accounting and, on
 * retirement, credits the conntrack direction delta directly because the
 * STATS callback cannot run after installed is cleared. Only the lastused
 * stamp is skipped for it: the rule is retiring and must not be kept alive
 * by that final touch.
 */
static void nss_tun_walk_bank(struct nss_tun_rule *r,
			      const struct nss_ipv4_conn_sync *s,
			      bool retiring)
{
	struct nss_tun *t;

	r->rx_pkts += s->flow_rx_packet_count +
		      s->return_rx_packet_count;
	r->tx_pkts += s->flow_tx_packet_count +
		      s->return_tx_packet_count;
	r->rx_bytes += s->flow_rx_byte_count +
		       s->return_rx_byte_count;
	r->tx_bytes += s->flow_tx_byte_count +
		       s->return_tx_byte_count;
	if (r->tun_side_orig) {
		r->ct_pkts[FLOW_OFFLOAD_DIR_ORIGINAL] +=
			s->return_rx_packet_count;
		r->ct_bytes[FLOW_OFFLOAD_DIR_ORIGINAL] +=
			s->return_rx_byte_count;
		r->ct_pkts[FLOW_OFFLOAD_DIR_REPLY] +=
			s->return_tx_packet_count;
		r->ct_bytes[FLOW_OFFLOAD_DIR_REPLY] +=
			s->return_tx_byte_count;
	} else {
		r->ct_pkts[FLOW_OFFLOAD_DIR_ORIGINAL] +=
			s->return_tx_packet_count;
		r->ct_bytes[FLOW_OFFLOAD_DIR_ORIGINAL] +=
			s->return_tx_byte_count;
		r->ct_pkts[FLOW_OFFLOAD_DIR_REPLY] +=
			s->return_rx_packet_count;
		r->ct_bytes[FLOW_OFFLOAD_DIR_REPLY] +=
			s->return_rx_byte_count;
	}
	/* Bank the walk deltas into the tunnel device stats: RX = the
	 * downlink ingress, TX = the uplink egress. The WAN-side tap counts
	 * both (downlink on return_rx, uplink on return_tx); the LAN-side tap
	 * counts the same packets the other way round, so picking flow_tx for
	 * TX would put the downlink there too and every download would show
	 * RX == TX.
	 */
	t = nss_tun_by_ifindex(r->tun_ifindex);
	if (t) {
		t->stats_pending_rx_pkts += s->return_rx_packet_count;
		t->stats_pending_rx_bytes += s->return_rx_byte_count;
		t->stats_pending_tx_pkts += s->return_tx_packet_count;
		t->stats_pending_tx_bytes += s->return_tx_byte_count;
	}
	if (retiring)
		nss_tun_ct_flush_delta(r);
	/* Stamp lastused on activity, not mere liveness: the firmware
	 * reports per-walk deltas, so a non-zero delta means it carried
	 * something since the last walk. An idle flow (CE present, no
	 * packets) then stops refreshing lastused, and the flowtable timeout
	 * retires it instead of the walk holding it alive forever by
	 * touching the entry every period.
	 */
	if (!retiring &&
	    (s->flow_rx_packet_count + s->return_rx_packet_count +
	     s->flow_tx_packet_count + s->return_tx_packet_count ||
	     s->flow_rx_byte_count + s->return_rx_byte_count +
	     s->flow_tx_byte_count + s->return_tx_byte_count))
		r->lastused = jiffies;
}

/* Match one firmware record against the rule hash. Caller holds rule_lock.
 * @start_gen is the rule generation seen when the record reached us: at
 * sweep start for a paged record, at receive for a notified one. @async
 * marks the notified ones.
 */
static void nss_tun_sync_mark(const struct nss_ipv4_conn_sync *s,
			      u32 start_gen, bool async)
{
	struct nss_tun_rule *r;

	hlist_for_each_entry(r,
		&nss_tun_rule_hash[nss_tun_tuple_hash5(s->flow_ip,
							s->flow_ident,
							s->return_ip,
							s->return_ident,
							s->protocol)],
		hnode) {
		if (r->tuple.flow_ip != s->flow_ip ||
		    r->tuple.flow_ident != s->flow_ident ||
		    r->tuple.return_ip != s->return_ip ||
		    r->tuple.return_ident != s->return_ident ||
		    r->tuple.protocol != s->protocol)
			continue;

		/* A record for a tuple whose rule is newer than the generation
		 * this record is matched against belongs to an earlier connection
		 * that reused the tuple:
		 * neither the terminal reason nor the counters may be
		 * attributed to the new rule, and stamping lastused would
		 * lengthen its life. The firmware emitted these counters as the
		 * interval since its previous record and advances its baseline
		 * with the emission; it has no acknowledgment of whether the host
		 * used a record, so the skipped interval is not reported again.
		 * Its loss is bounded to this one interval and avoids attributing it
		 * to the new rule.
		 */
		if (r->gen > start_gen) {
			if (async)
				nss_tun_notify_stale++;
			else
				nss_tun_walk_stale++;
			return;
		}

		if (s->reason == NSS_IPV4_RULE_SYNC_REASON_FLUSH ||
		    s->reason == NSS_IPV4_RULE_SYNC_REASON_EVICT) {
			if (r->installed) {
				if (async)
					nss_tun_notify_gone++;
				else
					nss_tun_walk_gone++;
				nss_tun_walk_bank(r, s, true);
			}
			r->installed = false;
			r->refresh_pending = false;
			r->withdraw_pending = false;
		} else {
			if (async)
				nss_tun_notify_touch++;
			else
				nss_tun_walk_touch++;
			nss_tun_walk_bank(r, s, false);
		}
		return;
	}
	if (async)
		nss_tun_notify_miss++;
	else
		nss_tun_walk_miss++;
}

/* Receive side of a terminal connection sync. Runs in the NSS receive
 * path, so it copies the record and schedules the work context without
 * taking the rule lock.
 */
static void nss_tun_rx_sync_observer(const struct nss_cmn_msg *ncm, u32 len)
{
	struct nss_tun_notify_rec *rec;
	const struct nss_ipv4_msg *m4;
	struct workqueue_struct *wq;
	unsigned long flags;
	u32 iface, reason;

	iface = NSS_INTERFACE_NUM_GET(ncm->interface);
	m4 = container_of_const(ncm, struct nss_ipv4_msg, cm);
	if (iface != NSS_INTERFACE_IPV4 ||
	    ncm->type != NSS_IPV4_RX_CONN_STATS_SYNC_MSG ||
	    len < offsetofend(struct nss_ipv4_msg, msg.conn_stats))
		return;
	reason = m4->msg.conn_stats.reason;
	if (reason != NSS_IPV4_RULE_SYNC_REASON_FLUSH &&
	    reason != NSS_IPV4_RULE_SYNC_REASON_EVICT)
		return;

	rec = kzalloc(sizeof(*rec), GFP_ATOMIC);
	if (!rec) {
		atomic64_inc(&nss_tun_notify_drop);
		return;
	}
	rec->s = m4->msg.conn_stats;
	rec->gen = READ_ONCE(nss_tun_rule_gen);
	wq = READ_ONCE(nss_tun_walk_wq);
	if (!wq) {
		kfree(rec);
		atomic64_inc(&nss_tun_notify_drop);
		return;
	}
	atomic64_inc(&nss_tun_notify_rx);
	spin_lock_irqsave(&nss_tun_notify_lock, flags);
	list_add_tail(&rec->list, &nss_tun_notify_list);
	spin_unlock_irqrestore(&nss_tun_notify_lock, flags);
	queue_work(wq, &nss_tun_notify_work);
}

/* Bend the queued terminal records into the rule counters and conntrack
 * delta under the rule lock, in the same workqueue as the sweep so the
 * two readers of a rule's counters are serialized.
 */
static void nss_tun_notify_fn(struct work_struct *work)
{
	struct nss_tun_notify_rec *rec, *tmp;
	LIST_HEAD(done);
	unsigned long flags;

	spin_lock_irqsave(&nss_tun_notify_lock, flags);
	list_splice_init(&nss_tun_notify_list, &done);
	spin_unlock_irqrestore(&nss_tun_notify_lock, flags);

	mutex_lock(&nss_tun_rule_lock);
	list_for_each_entry_safe(rec, tmp, &done, list) {
		nss_tun_notify_rec++;
		nss_tun_sync_mark(&rec->s, rec->gen, true);
		list_del(&rec->list);
		kfree(rec);
	}
	mutex_unlock(&nss_tun_rule_lock);
}

/* Drop records a cancel stopped before the work ran. */
static void nss_tun_notify_free_pending(void)
{
	struct nss_tun_notify_rec *rec, *tmp;
	unsigned long flags;

	spin_lock_irqsave(&nss_tun_notify_lock, flags);
	list_for_each_entry_safe(rec, tmp, &nss_tun_notify_list, list) {
		list_del(&rec->list);
		kfree(rec);
	}
	spin_unlock_irqrestore(&nss_tun_notify_lock, flags);
}

/* Flush one tunnel's banked walk deltas into its device stats, so the
 * offload bytes show up in ip -s link instead of only in debugfs.
 * Runs from the walk under nss_tun_lock; the device stats carry their
 * own per-CPU seqcount.
 */
static void nss_tun_stats_flush(struct nss_tun *t)
{
	struct pcpu_sw_netstats *tstats;

	if (!t->dev->tstats)
		return;
	tstats = this_cpu_ptr(t->dev->tstats);
	u64_stats_update_begin(&tstats->syncp);
	u64_stats_add(&tstats->rx_packets, t->stats_pending_rx_pkts);
	u64_stats_add(&tstats->tx_packets, t->stats_pending_tx_pkts);
	u64_stats_add(&tstats->rx_bytes, t->stats_pending_rx_bytes);
	u64_stats_add(&tstats->tx_bytes, t->stats_pending_tx_bytes);
	u64_stats_update_end(&tstats->syncp);
	t->stats_pending_rx_pkts = 0;
	t->stats_pending_tx_pkts = 0;
	t->stats_pending_rx_bytes = 0;
	t->stats_pending_tx_bytes = 0;
}

/* Requeue delay: after a failed transact, wait proportionally longer
 * (capped) so a sick firmware is not hammered every period.
 */
static unsigned long nss_tun_walk_backoff_delay(void)
{
	unsigned long ms = READ_ONCE(nss_tun_walk_period_ms);
	unsigned int streak = nss_tun_walk_err_streak;

	if (streak) {
		unsigned int mult = streak + 1;

		if (mult > NSS_TUN_WALK_BACKOFF_MAX)
			mult = NSS_TUN_WALK_BACKOFF_MAX;
		ms *= mult;
	}
	return msecs_to_jiffies(ms);
}

static void nss_tun_walk_fn(struct work_struct *work)
{
	struct nss_core *core = nss_wifi_core_get();
	struct nss_ipv4_msg *m;
	struct nss_ipv4_conn_sync_many_msg *s;
	struct nss_tun *t;
	bool has_rules;
	int rounds = NSS_TUN_WALK_ROUNDS, i;

	mutex_lock(&nss_tun_rule_lock);
	has_rules = !list_empty(&nss_tun_rules);
	/* Generation at walk start, read under the lock that stamps r->gen:
	 * a FLUSH/EVICT record for a tuple whose rule is newer than this
	 * belongs to an earlier connection.
	 */
	nss_tun_walk_start_gen = nss_tun_rule_gen;
	mutex_unlock(&nss_tun_rule_lock);

	/* Nothing to observe: stop, and let the next rule kick it again. */
	if (!core || !has_rules || !READ_ONCE(nss_tun_ce_walk_enable))
		return;

	m = nss_tun_walk_buf;
	if (m) {
		u16 index = READ_ONCE(nss_tun_walk_index);

		s = &m->msg.conn_stats_many;
		do {
			memset(m, 0, sizeof(m->cm) + sizeof(*s));
			m->cm.interface = NSS_CE_IPV4_IF_NUM;
			m->cm.type = NSS_IPV4_TX_CONN_STATS_SYNC_MANY_MSG;
			s->index = index;
			s->size = NSS_TUN_WALK_BUF;
			nss_tun_walk_req++;
			if (nss_msg_transact(core, m,
					     offsetof(struct nss_ipv4_msg, msg) +
					     sizeof(*s), NSS_TUN_WALK_BUF)) {
				nss_tun_walk_err++;
				nss_tun_walk_err_streak++;
				break;
			}
			nss_tun_walk_err_streak = 0;
			mutex_lock(&nss_tun_rule_lock);
			for (i = 0;
			     i < s->count &&
			     offsetof(struct nss_ipv4_msg, msg) + sizeof(*s) +
			     (i + 1) * sizeof(s->conn_sync[0]) <= NSS_TUN_WALK_BUF;
			     i++) {
				nss_tun_walk_rec++;
				nss_tun_sync_mark(&s->conn_sync[i],
						  nss_tun_walk_start_gen, false);
			}
			mutex_unlock(&nss_tun_rule_lock);
			index = s->next;
			WRITE_ONCE(nss_tun_walk_index, index);
		} while (index && --rounds);
	}

	/* Flush the banked walk deltas into the device stats. */
	mutex_lock(&nss_tun_lock);
	list_for_each_entry(t, &nss_tun_list, list)
		nss_tun_stats_flush(t);
	mutex_unlock(&nss_tun_lock);

	if (READ_ONCE(nss_tun_ce_walk_enable))
		queue_delayed_work(nss_tun_walk_wq, &nss_tun_walk_work,
				   nss_tun_walk_backoff_delay());
}

/* Start the walk if it is not already pending. Called when a rule
 * lands: re-queueing a work that is already queued would push the
 * pending sweep back, so a burst of installs could starve the walk.
 */
static void nss_tun_walk_kick(void)
{
	struct workqueue_struct *wq = READ_ONCE(nss_tun_walk_wq);

	/* A load-time ce_walk parameter is parsed before nss_tun_init()
	 * creates the workqueue, so there may be no queue to arm yet.
	 */
	if (!wq)
		return;
	if (READ_ONCE(nss_tun_ce_walk_enable) &&
	    !delayed_work_pending(&nss_tun_walk_work))
		queue_delayed_work(wq, &nss_tun_walk_work,
			nss_tun_walk_backoff_delay());
}

/* rule_lock is held across the firmware round-trip on the paths that
 * create and destroy a connection rule, so a destroy for a connection
 * can never overtake its create. The other messages (outer rule, CE
 * registration, inquiry) need no such ordering between themselves:
 * the transport serializes one transaction at a time, so each is
 * delivered whole and in the order its caller sent it.
 */

/* The inner node number of the managed tunnel on @ifindex, or -ENODEV. */
static int nss_tun_inner_of(int ifindex)
{
	struct nss_tun *t;
	int inner = -ENODEV;

	mutex_lock(&nss_tun_lock);
	list_for_each_entry(t, &nss_tun_list, list) {
		if (t->ifindex == ifindex) {
			inner = t->inner;
			break;
		}
	}
	mutex_unlock(&nss_tun_lock);
	return inner;
}

/* Identify the managed tunnel a flow rides, from the tunnel information the
  * kernel records in the flowtuple: when the flowtable walks a flow's
  * egress path across an ip6tnl tunnel it stores the tunnel's v6 endpoints
  * and inner protocol in the tuple of the direction whose egress crossed
  * it, and counts them in tun_num. For a DS-Lite inner-v4 connection that
  * is the reply tuple. A tuple's iifidx/oifidx name the underlay device,
  * never the tunnel, so match the endpoints against the managed tunnels,
  * in both orders (the kernel stores them swapped). Returns the matched
  * tunnel's inner node ifnum, or -ENODEV.
  */
static int nss_tun_inner_by_tun(const struct flow_offload_tunnel *tun,
				int *tun_ifindex)
{
	struct nss_tun *t;
	int inner = -ENODEV;

	mutex_lock(&nss_tun_lock);
	list_for_each_entry(t, &nss_tun_list, list) {
		bool hit = ipv6_addr_equal(&tun->src_v6, &t->local) &&
			   ipv6_addr_equal(&tun->dst_v6, &t->remote);

		if (!hit)
			hit = ipv6_addr_equal(&tun->src_v6, &t->remote) &&
			      ipv6_addr_equal(&tun->dst_v6, &t->local);
		if (hit) {
			inner = t->inner;
			if (tun_ifindex)
				*tun_ifindex = t->ifindex;
			break;
		}
	}
	mutex_unlock(&nss_tun_lock);

	return inner;
}

static struct nss_tun_rule *nss_tun_rule_find(struct nf_conn *ct)
{
	struct nss_tun_rule *r;

	list_for_each_entry(r, &nss_tun_rules, list)
		if (r->ct == ct)
			return r;
	return NULL;
}

static struct nss_tun_rule *nss_tun_rule_find_flow(struct flow_offload *flow)
{
	struct nss_tun_rule *r;

	list_for_each_entry(r, &nss_tun_rules, list)
		if (r->flow == flow)
			return r;
	return NULL;
}

static int nss_tun_rule_v4(struct nss_core *core, struct nss_tun_rule *r,
			   struct nf_conn *ct)
{
	const struct nf_conntrack_tuple *o, *rp;
	struct nss_ipv4_rule_create_msg *c;
	struct nss_ipv4_msg *m;
	int ret;

	m = kzalloc(sizeof(*m), GFP_KERNEL);
	if (!m)
		return -ENOMEM;

	o = &ct->tuplehash[IP_CT_DIR_ORIGINAL].tuple;
	rp = &ct->tuplehash[IP_CT_DIR_REPLY].tuple;
	c = &m->msg.rule_create;

	/* The firmware matches on host-endian words. */
	c->tuple.protocol = r->protocol;
	c->tuple.flow_ip = ntohl(o->src.u3.ip);
	c->tuple.flow_ident = ntohs(o->src.u.all);
	c->tuple.return_ip = ntohl(o->dst.u3.ip);
	c->tuple.return_ident = ntohs(o->dst.u.all);

	/* Translation is what the connection's two tuples differ by: the
	 * reply's destination is where the flow direction is rewritten to,
	 * and the reply's source is where the return direction comes from.
	 * For MAP-E: flow_ip_xlate is the SNAT public address (G4),
	 * return_ip_xlate the address on the far side of the tunnel.
	 */
	c->conn_rule.flow_ip_xlate = ntohl(rp->dst.u3.ip);
	c->conn_rule.flow_ident_xlate = ntohs(rp->dst.u.all);
	c->conn_rule.return_ip_xlate = ntohl(rp->src.u3.ip);
	c->conn_rule.return_ident_xlate = ntohs(rp->src.u.all);

	/* flow_mac is the REPLY direction's dst MAC (the LAN host),
	 * return_mac the ORIGINAL direction's (the TO-side MAC). See the
	 * block comment above: this is also ECM's EGRESS_NAT assignment.
	 */
	memcpy(c->conn_rule.flow_mac,
	       r->dir[FLOW_OFFLOAD_DIR_REPLY].mac, ETH_ALEN);
	memcpy(c->conn_rule.return_mac,
	       r->dir[FLOW_OFFLOAD_DIR_ORIGINAL].mac, ETH_ALEN);

	/* Interface numbers: one end each -- the flow direction enters at the
	 * FROM side and leaves at the TO side. Outbound (LAN origin) the FROM
	 * side is the LAN port (the ORIGINAL direction's ingress) and the TO
	 * side the tunnel's inner node, resolved from the tuple's tunnel
	 * endpoints; r->dir[REPLY].ifnum would name the underlay port below the
	 * tunnel, not the tunnel. A DNAT-inbound connection inverts the two:
	 * it enters at the inner node and returns at the LAN port.
	 */
	if (r->tun_side_orig) {
		c->conn_rule.flow_interface_num = r->inner;
		c->conn_rule.return_interface_num =
			r->dir[FLOW_OFFLOAD_DIR_REPLY].ifnum;
	} else {
		c->conn_rule.flow_interface_num =
			r->dir[FLOW_OFFLOAD_DIR_ORIGINAL].ifnum;
		c->conn_rule.return_interface_num = r->inner;
	}
	c->conn_rule.flow_mtu = r->dir[FLOW_OFFLOAD_DIR_ORIGINAL].mtu;
	c->conn_rule.return_mtu = r->dir[FLOW_OFFLOAD_DIR_REPLY].mtu;

	c->qos_rule.flow_qos_tag = r->priority;
	c->qos_rule.return_qos_tag = r->priority;

	/* Left zero the nexthop fields name interface 0 and the frames go
	 * there, so they repeat the connection rule's interfaces.
	 */
	c->nexthop_rule.flow_nexthop = c->conn_rule.flow_interface_num;
	c->nexthop_rule.return_nexthop = c->conn_rule.return_interface_num;

	/* A tunnel flow always crosses a routed boundary (the tunnel is a
	 * routed interface); it is never a bridged flow.
	 */
	c->rule_flags = NSS_IPV4_RULE_CREATE_FLAG_ROUTED;
	c->valid_flags = NSS_IPV4_RULE_CREATE_CONN_VALID |
			 NSS_IPV4_RULE_CREATE_QOS_VALID |
			 NSS_IPV4_RULE_CREATE_NEXTHOP_VALID;

	if (r->protocol == IPPROTO_TCP) {
		spin_lock_bh(&ct->lock);
		c->tcp_rule.flow_window_scale = ct->proto.tcp.seen[IP_CT_DIR_ORIGINAL].td_scale;
		c->tcp_rule.flow_max_window = ct->proto.tcp.seen[IP_CT_DIR_ORIGINAL].td_maxwin;
		c->tcp_rule.flow_end = ct->proto.tcp.seen[IP_CT_DIR_ORIGINAL].td_end;
		c->tcp_rule.flow_max_end = ct->proto.tcp.seen[IP_CT_DIR_ORIGINAL].td_maxend;
		c->tcp_rule.return_window_scale = ct->proto.tcp.seen[IP_CT_DIR_REPLY].td_scale;
		c->tcp_rule.return_max_window = ct->proto.tcp.seen[IP_CT_DIR_REPLY].td_maxwin;
		c->tcp_rule.return_end = ct->proto.tcp.seen[IP_CT_DIR_REPLY].td_end;
		c->tcp_rule.return_max_end = ct->proto.tcp.seen[IP_CT_DIR_REPLY].td_maxend;
		spin_unlock_bh(&ct->lock);
		c->valid_flags |= NSS_IPV4_RULE_CREATE_TCP_VALID;
		/* Both directions are marked liberal when the flow is handed
		 * over, so a window snapshot from before the handoff must
		 * not be enforced against packets it never saw.
		 */
		c->rule_flags |= NSS_IPV4_RULE_CREATE_FLAG_NO_SEQ_CHECK;
	}

	/* NSS_INTERFACE_IPV4 (161) from nss_drv.h, which is not installed
	 * for external modules -- the same value NSS_CE_IPV4_IF_NUM already
	 * repeats above for the CE messages.
	 */
	m->cm.interface = NSS_CE_IPV4_IF_NUM;
	m->cm.type = NSS_IPV4_TX_CREATE_RULE_MSG;
	ret = nss_msg_send(core, m, offsetof(struct nss_ipv4_msg, msg) +
				    sizeof(*c));
	if (m->cm.error) {
		pr_warn_ratelimited("nss-tun-ipip6: v4 rule refused: error %u proto %u if %d->%d\n",
				    m->cm.error, r->protocol,
				    c->conn_rule.flow_interface_num,
				    c->conn_rule.return_interface_num);
		if (!ret)
			ret = -EIO;
	}
	if (!ret) {
		/* The destroy is built from this tuple and the walk matches
		 * rules through the hash, so commit both only after the
		 * firmware accepted the create. A failed refresh keeps the
		 * old tuple of the rule that is still live in the firmware.
		 */
		if (!hlist_unhashed(&r->hnode))
			hlist_del(&r->hnode);
		r->tuple = c->tuple;
		hlist_add_head(&r->hnode,
			       &nss_tun_rule_hash[nss_tun_tuple_hash5(
				       r->tuple.flow_ip,
				       r->tuple.flow_ident,
				       r->tuple.return_ip,
				       r->tuple.return_ident,
				       r->tuple.protocol)]);
	}
	kfree(m);
	return ret;
}

static int nss_tun_rule_v4_destroy(struct nss_core *core,
				   struct nss_tun_rule *r)
{
	struct nss_ipv4_msg *m;
	int ret;

	m = kzalloc(sizeof(*m), GFP_KERNEL);
	if (!m)
		return -ENOMEM;

	m->cm.interface = NSS_CE_IPV4_IF_NUM;
	m->cm.type = NSS_IPV4_TX_DESTROY_RULE_MSG;
	m->msg.rule_destroy.tuple = r->tuple;
	ret = nss_msg_send_quiet(core, m, offsetof(struct nss_ipv4_msg, msg) +
					 sizeof(m->msg.rule_destroy));
	/* The firmware already aged the entry out: the rule is gone. Any
	 * other firmware error is a refusal even if the transport returned 0.
	 */
	if (m->cm.error == NSS_IPV4_DR_NO_CONNECTION_ENTRY_ERROR)
		ret = 0;
	else if (m->cm.error && !ret)
		ret = -EIO;
	if (ret)
		pr_warn_ratelimited("nss-tun-ipip6: v4 rule destroy refused: error %u (%d) proto %u\n",
				    m->cm.error, ret, r->protocol);
	kfree(m);
	return ret;
}

/* teardowns that dropped the rule without a DESTROY_RULE (destroy_defer) */
static u64 nss_tun_destroy_deferred;

/* Send DESTROY for an installed rule and update its state. Caller holds
 * rule_lock. A failure keeps installed set and flags withdraw_pending, so
 * a later offer, tunnel teardown or exit can retry the DESTROY.
 */
static int nss_tun_rule_v4_destroy_installed(struct nss_tun_rule *r)
{
	struct nss_core *core = nss_wifi_core_get();
	int ret;

	if (!core)
		ret = -ENODEV;
	else
		ret = nss_tun_rule_v4_destroy(core, r);
	if (ret) {
		nss_tun_rule_destroy_failed++;
		r->withdraw_pending = true;
		return ret;
	}
	nss_tun_rule_destroyed++;
	r->installed = false;
	r->withdraw_pending = false;
	return 0;
}

/* Attempt DESTROY for an installed entry. On failure the rule is kept for
 * retry, unless @drop_on_fail is set because the firmware nodes it names
 * are about to be freed. Caller holds rule_lock.
 *
 * With destroy_defer=1 a plain flow teardown sends no DESTROY and lets the
 * firmware age the connection entry out; @force_destroy bypasses it for
 * teardowns that remove the nodes (tunnel down/unbind, module exit, and a
 * parameter rebuild) so the firmware can never hold a rule naming a freed
 * node. In that case the rule is removed from the hash and list after a
 * successful destroy (or dropped on failure as before).
 */
static int __nss_tun_rule_withdraw(struct nss_tun_rule *r, bool drop_on_fail,
				   bool force_destroy)
{
	if (r->installed) {
		if (!force_destroy && READ_ONCE(nss_tun_destroy_defer)) {
			nss_tun_destroy_deferred++;
			r->installed = false;
			r->withdraw_pending = false;
		} else {
			int ret = nss_tun_rule_v4_destroy_installed(r);

			if (ret) {
				if (!drop_on_fail) {
					pr_warn_ratelimited("nss-tun-ipip6: v4 rule kept for retry after failed destroy\n");
					return ret;
				}
				nss_tun_rule_destroy_dropped++;
				pr_warn_ratelimited("nss-tun-ipip6: v4 rule dropped after failed destroy\n");
				r->installed = false;
				r->withdraw_pending = false;
			}
		}
	}
	if (!hlist_unhashed(&r->hnode))
		hlist_del(&r->hnode);
	list_del(&r->list);
	nf_ct_put(r->ct);
	kfree(r);
	return 0;
}

static bool nss_tun_rules_withdraw_tun(int ifindex, bool drop_on_fail)
{
	struct nss_tun_rule *r, *tmp;
	bool outer_pending;

	mutex_lock(&nss_tun_rule_lock);
	list_for_each_entry_safe(r, tmp, &nss_tun_rules, list)
		if (r->tun_ifindex == ifindex)
			__nss_tun_rule_withdraw(r, drop_on_fail, true);
	/* The tunnel's outer-v6 rule names the same nodes; it goes
	 * with them, before they are freed.
	 */
	outer_pending = nss_tun_outer_withdraw_tun(ifindex);
	mutex_unlock(&nss_tun_rule_lock);
	if (!outer_pending)
		nss_tun_retiring_reap_ifindex(ifindex);
	return outer_pending;
}

static void nss_tun_rules_withdraw_all(void)
{
	struct nss_tun_rule *r, *tmp;

	mutex_lock(&nss_tun_rule_lock);
	list_for_each_entry_safe(r, tmp, &nss_tun_rules, list)
		__nss_tun_rule_withdraw(r, true, true);
	/* Every outer-v6 rule too (records dropped with them). */
	nss_tun_outer_withdraw_all();
	mutex_unlock(&nss_tun_rule_lock);
}

/*
 * Outer-v6 rule: the tunnel's outer connection, built per tunnel.
 *
 * DL needs a v6 CE entry for the tunnel's outer tuple: proto 4, flow = the
 * local address, return = its remote, idents 0, both directions in one entry
 * and no CME pair. This module builds that entry as an outer-v6 rule: without
 * it a DL packet has nothing to match and decap stays in software. The rule
 * is per tunnel, not per inner connection, and not built from a flowtable
 * offer: the outer-v6 offers stay refused. The field mapping follows
 * the vendor ECM's non-ported IPv6 path (analysis/t33-ecm-fields.md):
 *   flow_interface_num   the outer (decap) node
 *   return_interface_num the WAN egress the tunnel's route resolves to
 *   nexthops             the hierarchy top above each interface
 *   flow_mac             zero: a TUNIPIP6 node's address is never filled,
 *                        and this module never gates on a MAC
 *   return_mac           the resolved next hop's neighbour address; the
 *                        rule is built only once that is a valid unicast
 *                        address
 *   flow_mtu return_mtu  the tunnel device's and the egress device's MTU
 *                        (each direction's own)
 *   rule_flags           ROUTED; valid_flags CONN | NEXTHOP -- QOS_VALID
 *                        is the one flag the TUNIPIP6 branch clears, so
 *                        the QoS tags stay zero
 *
 * Gating, and the reason this is not built at node creation: attempted
 * only with the knob ON, an inner-v4 rule installed for the tunnel, and
 * the tunnel's dst_cache holding an entry. ip6_tunnel fills that cache
 * only on its transmit path, so a satisfied cache is this module's proof
 * that UL traffic has flowed through the tunnel -- the firmware's xnode
 * counters live in nss-wifi-drv and are not exported, so the operator
 * arms the knob after seeing them and these gates enforce the ordering
 * mechanically. Attempts happen when an inner rule is installed, on every
 * refresh of an installed rule, and when the knob is turned ON; a failed
 * precondition is counted, never sticky. The cache is per-CPU (as in
 * ip6_tunnel itself): an attempt running on a CPU whose slot is empty
 * skips with skip_nodst and a later attempt retries.
 *
 * Lifecycle mirrors the inner-v4 rule: the destroy is sent from the
 * stored tuple, and the rule is withdrawn when the tunnel's inner rules
 * are (tunnel down, block unbind, module exit) and when the knob is
 * turned OFF -- that OFF withdraw is the recovery path, so turning the
 * knob off must always be enough to get software DL back.
 */

enum nss_tun_outer_state {
	NSS_TUN_OUTER_OFF = 0,	/* knob off, or withdrawn */
	NSS_TUN_OUTER_PENDING,	/* knob on, preconditions not yet met */
	NSS_TUN_OUTER_SENT,	/* create sent and the firmware accepted it */
};

struct nss_tun_outer_rec {
	struct list_head list;
	int tun_ifindex;
	int outer;		/* outer node ifnum, as created */
	int wan_ifnum;		/* egress port ifnum, as created */
	int br_ifnum;		/* bridge node ifnum for the return nexthop, -1 */
	u8 mac[ETH_ALEN];	/* next-hop MAC the rule was built with */
	u8 state;
	bool withdraw_pending;	/* teardown DESTROY failed; record kept for retry */
	u32 fw_error;		/* cm.error of the last refused create */
	struct nss_ipv6_5tuple tuple;	/* stored at create; destroy reuses it */
	u32 creates, destroys;
	u32 skip_nodst, skip_noegress, skip_brnode, skip_notun, skip_fw, skip_nomac;
	u32 neigh_rebuilds;
};

/* One record per tunnel that has been attempted, guarded by
 * nss_tun_rule_lock like the rule table it shadows.
 */
static LIST_HEAD(nss_tun_outer_recs);

static const char *const nss_tun_outer_state_name[] = {
	[NSS_TUN_OUTER_OFF]	= "off",
	[NSS_TUN_OUTER_PENDING]	= "pending",
	[NSS_TUN_OUTER_SENT]	= "sent",
};

/* A snapshot of one managed tunnel, taken under nss_tun_lock. The
 * device reference is held so the caller can resolve routes against it
 * after the lock is dropped; the caller dev_put()s it.
 */
struct nss_tun_snap {
	struct net_device *dev;
	int inner, outer;
	struct in6_addr local, remote;
};

static int nss_tun_snapshot(int ifindex, struct nss_tun_snap *s)
{
	struct nss_tun *t;
	int ret = -ENODEV;

	mutex_lock(&nss_tun_lock);
	list_for_each_entry(t, &nss_tun_list, list) {
		if (t->ifindex != ifindex)
			continue;
		s->dev = t->dev;
		dev_hold(s->dev);
		s->inner = t->inner;
		s->outer = t->outer;
		s->local = t->local;
		s->remote = t->remote;
		ret = 0;
		break;
	}
	mutex_unlock(&nss_tun_lock);
	return ret;
}

static struct nss_tun_outer_rec *nss_tun_outer_rec_find(int ifindex)
{
	struct nss_tun_outer_rec *rec;

	list_for_each_entry(rec, &nss_tun_outer_recs, list)
		if (rec->tun_ifindex == ifindex)
			return rec;
	return NULL;
}

/* A bridge has no static NSS number, so allocate and cache a BRIDGE dynamic
 * node per bridge ifindex for the bridge's lifetime. It can outlive bridge
 * unregistration when a rule withdrawal fails; nss_tun_bridge_release()
 * then keeps the node and mapping for a retry.
 */
struct nss_tun_br_node {
	struct list_head list;
	int ifindex;
	int ifnum;
};

static LIST_HEAD(nss_tun_br_nodes);
static DEFINE_MUTEX(nss_tun_br_lock);

static int nss_tun_bridge_ifnum(struct net_device *br)
{
	struct nss_core *core;
	struct nss_tun_br_node *node, *new_node;
	int ifnum, new_ifnum;

	if (!br || !netif_is_bridge_master(br))
		return -ENODEV;

	mutex_lock(&nss_tun_br_lock);
	list_for_each_entry(node, &nss_tun_br_nodes, list)
		if (node->ifindex == br->ifindex) {
			ifnum = node->ifnum;
			mutex_unlock(&nss_tun_br_lock);
			return ifnum;
		}
	mutex_unlock(&nss_tun_br_lock);

	core = nss_wifi_core_get();
	if (!core)
		return -ENODEV;

	new_ifnum = nss_flow_dyn_alloc(core, NSS_DYNAMIC_INTERFACE_TYPE_BRIDGE);
	if (new_ifnum < 0)
		return new_ifnum;

	new_node = kzalloc(sizeof(*new_node), GFP_KERNEL);
	if (!new_node) {
		nss_flow_dyn_free(core, NSS_DYNAMIC_INTERFACE_TYPE_BRIDGE,
				  new_ifnum);
		return -ENOMEM;
	}

	mutex_lock(&nss_tun_br_lock);
	list_for_each_entry(node, &nss_tun_br_nodes, list)
		if (node->ifindex == br->ifindex) {
			/* Lost the race for this bridge; the other node wins. */
			ifnum = node->ifnum;
			mutex_unlock(&nss_tun_br_lock);
			kfree(new_node);
			pr_warn("nss-tun-ipip6: duplicate bridge node %d for ifindex %d, freeing\n",
				new_ifnum, br->ifindex);
			nss_flow_dyn_free(core, NSS_DYNAMIC_INTERFACE_TYPE_BRIDGE,
					  new_ifnum);
			return ifnum;
		}
	new_node->ifindex = br->ifindex;
	new_node->ifnum = new_ifnum;
	list_add_tail(&new_node->list, &nss_tun_br_nodes);
	mutex_unlock(&nss_tun_br_lock);
	pr_info("nss-tun-ipip6: bridge %s (ifindex %d) got dynamic node %d for the WAN nexthop\n",
		br->name, br->ifindex, new_ifnum);
	return new_ifnum;
}

/* The bridge's DSA member whose firmware number is @ifnum, or NULL.
 * The operator knob (outer_egress_ifnum) names the WAN member this
 * way; the value must be one of the bridge's actual members, so a
 * stale or wrong value resolves to nothing instead of a guessed port.
 * Caller holds RTNL.
 */
static struct net_device *
nss_tun_bridge_member_for_ifnum(struct net_device *br, int ifnum)
{
	struct net_device *lower;
	struct list_head *iter;

	netdev_for_each_lower_dev(br, lower, iter) {
		struct dsa_port *dp;

		if (!dsa_user_dev_check(lower))
			continue;
		dp = dsa_port_from_netdev(lower);
		if (!IS_ERR(dp) && (int)dp->index == ifnum)
			return lower;
	}
	return NULL;
}

/*
 * Resolve the tunnel's outer route via the tunnel's dst_cache, which its
 * transmit path populates and refreshes. No fresh lookup: an empty cache
 * is the "not yet" this gate expresses. The egress firmware number and
 * MTU come from nss_tun_dir_ifnum(), or bridge FDB fallback; next-hop MAC
 * from the destination neighbour. Returns 0, -EAGAIN (empty cache),
 * -ENODEV (egress not nameable), -EBUSY (RTNL unavailable for bridge FDB),
 * or the negative error from the bridge dynamic-node allocation (also
 * reported through *br_node_failed when given).
 */
static int nss_tun_outer_resolve(struct net_device *tun_dev,
				 const struct in6_addr *remote,
				 int *wan_ifnum, u32 *wan_mtu,
				 int *br_ifnum, u8 neigh_mac[ETH_ALEN],
				 bool *br_node_failed)
{
	struct ip6_tnl *tun = netdev_priv(tun_dev);
	struct dst_entry *dst;
	struct neighbour *neigh;
	struct net_device *egress = NULL;
	int egress_ifindex = -1;
	bool have_mac = false;
	int ret = 0;

	memset(neigh_mac, 0, ETH_ALEN);
	if (br_node_failed)
		*br_node_failed = false;

	/* dst_cache_get() returns a referenced dst (the cache holds its own
	 * reference and the lookup takes another one), so the caller owns a
	 * dst_release() on every path. The egress device is held separately
	 * so the bridge fallback below can use it after rcu_read_unlock().
	 */
	dst = NULL;
	rcu_read_lock();
	dst = dst_cache_get(&tun->dst_cache);
	if (!dst) {
		ret = -EAGAIN;
		goto out;
	}
	if (dst->dev == tun_dev) {
		ret = -ENODEV;
		goto out;
	}
	egress = dst->dev;
	dev_hold(egress);
	egress_ifindex = egress->ifindex;
	neigh = dst_neigh_lookup(dst, remote);
	if (neigh) {
		neigh_ha_snapshot(neigh_mac, neigh, dst->dev);
		have_mac = is_valid_ether_addr(neigh_mac);
		if (!have_mac)
			eth_zero_addr(neigh_mac);
		neigh_release(neigh);
	}
out:
	rcu_read_unlock();
	if (dst)
		dst_release(dst);

	if (ret)
		goto put;

	/* Direct: the egress is a DSA switch port or a managed tunnel,
	 * which nss_tun_dir_ifnum() names directly.
	 */
	if (!nss_tun_dir_ifnum(egress_ifindex, wan_ifnum, wan_mtu))
		goto put;

	/* Fallback: the egress is a bridge. The next hop's MAC identifies the
	 * member port through the bridge FDB, and that port's firmware number
	 * is the WAN egress. br_fdb_find_port() requires RTNL and returns a
	 * borrowed reference (NULL when the MAC is unknown or the device is not
	 * a bridge). When the FDB names no member, the operator knob
	 * outer_egress_ifnum picks the WAN member.
	 */
	ret = -ENODEV;
	if (netif_is_bridge_master(egress)) {
		struct net_device *port = NULL;
		bool via_knob = false;
		int forced = READ_ONCE(nss_tun_outer_egress_ifnum);
		int node_ifnum;

		/* Every caller holds rule_lock, while a
		 * netdev event holds RTNL and reaches rule_lock through
		 * the flowtable block unbind: blocking on RTNL here could
		 * close an AB-BA cycle. Try instead of waiting -- the
		 * next offer or refresh attempts the resolve again
		 * (skip_noegress counts the attempts this refuses).
		 */
		if (!rtnl_trylock()) {
			ret = -EBUSY;
			goto put;
		}
		if (have_mac)
			port = br_fdb_find_port(egress, neigh_mac, 0);
		if (!port && forced) {
			port = nss_tun_bridge_member_for_ifnum(egress, forced);
			via_knob = !!port;
		}
		if (port && !nss_tun_dir_ifnum(port->ifindex, wan_ifnum, wan_mtu))
			ret = 0;
		rtnl_unlock();
		if (via_knob)
			pr_info("nss-tun-ipip6: %s egress via operator knob outer_egress_ifnum=%d (%s)\n",
				egress->name, forced,
				ret ? "ifnum resolution failed" : "member");
		if (!ret) {
			node_ifnum = nss_tun_bridge_ifnum(egress);
			if (node_ifnum < 0) {
				ret = node_ifnum;
				if (br_node_failed)
					*br_node_failed = true;
			} else if (br_ifnum) {
				*br_ifnum = node_ifnum;
			}
		}
	}
put:
	if (egress)
		dev_put(egress);
	return ret;
}

static int nss_tun_outer_rule_v6(struct nss_core *core,
				 struct nss_tun_outer_rec *rec,
				 const struct nss_tun_snap *snap,
				 int wan_ifnum, u32 wan_mtu,
				 int br_ifnum,
				 const u8 *neigh_mac)
{
	struct nss_ipv6_rule_create_msg *c;
	struct nss_ipv6_msg *m;
	int i, ret;

	m = kzalloc(sizeof(*m), GFP_KERNEL);
	if (!m)
		return -ENOMEM;
	c = &m->msg.rule_create;

	/* The outer connection is the tunnel itself: local -> remote,
	 * protocol 4, no ports. Word order as in nss_flow_addr6() and in
	 * the node create payload above.
	 */
	c->tuple.protocol = IPPROTO_IPIP;
	for (i = 0; i < 4; i++) {
		c->tuple.flow_ip[i] = ntohl(snap->local.s6_addr32[i]);
		c->tuple.return_ip[i] = ntohl(snap->remote.s6_addr32[i]);
	}

	/* flow_mac stays zero (the outer node's address is never
	 * filled); return_mac is the next hop's, from the neighbour the
	 * route resolution found.
	 */
	memcpy(c->conn_rule.return_mac, neigh_mac, ETH_ALEN);

	c->conn_rule.flow_interface_num = snap->outer;
	/* flow_interface_num is the DECAP (outer) node;
	 * return_interface_num is the WAN egress.
	 */
	c->conn_rule.return_interface_num = wan_ifnum;
	c->conn_rule.flow_mtu = snap->dev->mtu;
	c->conn_rule.return_mtu = wan_mtu;

	/* The flow-side nexthop repeats the flow interface: the outer node names
	 * itself. The WAN-side nexthop follows the rule above -- the bridge's
	 * dynamic node when the egress resolved through a bridge, otherwise the
	 * repeat, which is the only expressible form with no bridge in the path.
	 */
	c->nexthop_rule.flow_nexthop = c->conn_rule.flow_interface_num;
	c->nexthop_rule.return_nexthop = br_ifnum >= 0 ?
					 br_ifnum :
					 c->conn_rule.return_interface_num;

	c->rule_flags = NSS_IPV6_RULE_CREATE_FLAG_ROUTED;
	c->valid_flags = NSS_IPV6_RULE_CREATE_CONN_VALID |
			 NSS_IPV6_RULE_CREATE_NEXTHOP_VALID;

	/* The destroy message is built from this tuple, so it never needs
	 * the tunnel again.
	 */
	rec->tuple = c->tuple;
	rec->fw_error = 0;

	/* NSS_INTERFACE_IPV6 (163), as with the CE messages above. */
	m->cm.interface = NSS_CE_IPV6_IF_NUM;
	m->cm.type = NSS_IPV6_TX_CREATE_RULE_MSG;
	ret = nss_msg_send(core, m, offsetof(struct nss_ipv6_msg, msg) +
				    sizeof(*c));
	if (m->cm.error) {
		rec->fw_error = m->cm.error;
		pr_warn_ratelimited("nss-tun-ipip6: outer v6 rule refused: error %u if %d->%d\n",
				    m->cm.error,
				    c->conn_rule.flow_interface_num,
				    c->conn_rule.return_interface_num);
		if (!ret)
			ret = -EIO;
	}
	kfree(m);
	return ret;
}

static int nss_tun_outer_rule_v6_destroy(struct nss_core *core,
					 struct nss_tun_outer_rec *rec)
{
	struct nss_ipv6_msg *m;
	int ret;

	m = kzalloc(sizeof(*m), GFP_KERNEL);
	if (!m)
		return -ENOMEM;

	m->cm.interface = NSS_CE_IPV6_IF_NUM;
	m->cm.type = NSS_IPV6_TX_DESTROY_RULE_MSG;
	m->msg.rule_destroy.tuple = rec->tuple;
	ret = nss_msg_send_quiet(core, m, offsetof(struct nss_ipv6_msg, msg) +
				     sizeof(m->msg.rule_destroy));
	/* The firmware already aged the entry out: the rule is gone. Any
	 * other firmware error is a refusal even if the transport returned 0.
	 */
	if (m->cm.error == NSS_IPV6_DR_NO_CONNECTION_ENTRY_ERROR)
		ret = 0;
	else if (m->cm.error && !ret)
		ret = -EIO;
	if (ret)
		pr_warn_ratelimited("nss-tun-ipip6: outer v6 rule destroy refused: error %u\n",
				    m->cm.error);
	kfree(m);
	return ret;
}

/* Send the destroy for a created outer rule. Caller holds rule_lock.
 * On failure the record keeps state SENT so the caller knows the firmware
 * rule was not confirmed gone and a later attempt can retry; only a
 * successful (or already-gone) destroy marks it OFF and counts a destroy.
 */
static int __nss_tun_outer_withdraw(struct nss_tun_outer_rec *rec)
{
	struct nss_core *core;
	int ret;

	if (rec->state != NSS_TUN_OUTER_SENT)
		return 0;
	core = nss_wifi_core_get();
	if (!core)
		return -ENODEV;
	ret = nss_tun_outer_rule_v6_destroy(core, rec);
	if (ret)
		return ret;
	rec->destroys++;
	rec->state = NSS_TUN_OUTER_OFF;
	return 0;
}

/* Send one outer-rule create from already resolved route data. Caller
 * holds rule_lock. On failure the record stays PENDING so an inner
 * refresh or neighbour event can retry it.
 */
static int nss_tun_outer_send(struct nss_tun_outer_rec *rec,
			      const struct nss_tun_snap *snap,
			      int wan_ifnum, u32 wan_mtu, int br_ifnum,
			      const u8 *neigh_mac)
{
	struct nss_core *core = nss_wifi_core_get();
	int ret;

	if (!core)
		return -ENODEV;
	ret = nss_tun_outer_rule_v6(core, rec, snap, wan_ifnum, wan_mtu,
				    br_ifnum, neigh_mac);
	if (ret) {
		rec->skip_fw++;
		rec->state = NSS_TUN_OUTER_PENDING;
		return ret;
	}
	rec->state = NSS_TUN_OUTER_SENT;
	rec->withdraw_pending = false;
	ether_addr_copy(rec->mac, neigh_mac);
	rec->outer = snap->outer;
	rec->wan_ifnum = wan_ifnum;
	rec->br_ifnum = br_ifnum;
	rec->creates++;
	return 0;
}

/* One creation attempt for a tunnel. Caller holds rule_lock. Every
 * unmet precondition is a counted skip, not an error: the next inner
 * install, refresh or neighbour event retries with fresh state.
 */
static void nss_tun_outer_maybe(int tun_ifindex)
{
	struct nss_tun_outer_rec *rec;
	struct nss_tun_snap snap;
	struct nss_tun_rule *r;
	u8 neigh_mac[ETH_ALEN];
	int wan_ifnum = -1;
	int br_ifnum = -1;
	u32 wan_mtu = 0;
	bool have_inner = false;
	bool br_node_failed = false;
	int ret;

	if (!READ_ONCE(nss_tun_outer_rule))
		return;

	list_for_each_entry(r, &nss_tun_rules, list)
		if (r->tun_ifindex == tun_ifindex && r->installed) {
			have_inner = true;
			break;
		}
	if (!have_inner)
		return;

	rec = nss_tun_outer_rec_find(tun_ifindex);
	if (!rec) {
		rec = kzalloc(sizeof(*rec), GFP_KERNEL);
		if (!rec)
			return;
		rec->tun_ifindex = tun_ifindex;
		rec->wan_ifnum = -1;
		rec->br_ifnum = -1;
		list_add(&rec->list, &nss_tun_outer_recs);
	}
	if (rec->state == NSS_TUN_OUTER_SENT) {
		if (!rec->withdraw_pending)
			return;
		/* A teardown DESTROY failed earlier; retry it before a
		 * new create can reuse the tuple. */
		if (__nss_tun_outer_withdraw(rec))
			return;
		rec->withdraw_pending = false;
	}
	rec->state = NSS_TUN_OUTER_PENDING;

	if (nss_tun_snapshot(tun_ifindex, &snap)) {
		rec->skip_notun++;
		return;
	}

	ret = nss_tun_outer_resolve(snap.dev, &snap.remote, &wan_ifnum,
				    &wan_mtu, &br_ifnum, neigh_mac,
				    &br_node_failed);
	if (ret == -EAGAIN) {
		rec->skip_nodst++;
		goto out;
	}
	if (ret) {
		if (br_node_failed)
			rec->skip_brnode++;
		else
			rec->skip_noegress++;
		goto out;
	}
	/* Wait for a resolved next hop rather than fixing a zero address
	 * into the firmware rule; the neighbour event retries this path. */
	if (!is_valid_ether_addr(neigh_mac)) {
		rec->skip_nomac++;
		goto out;
	}
	nss_tun_outer_send(rec, &snap, wan_ifnum, wan_mtu, br_ifnum,
			   neigh_mac);
out:
	dev_put(snap.dev);
}

static bool nss_tun_outer_withdraw_tun(int ifindex)
{
	struct nss_tun_outer_rec *rec = nss_tun_outer_rec_find(ifindex);

	if (!rec)
		return false;
	if (__nss_tun_outer_withdraw(rec)) {
		/* Keep the record (and its tuple): a failed DESTROY leaves
		 * the firmware rule alive, and the next create must not
		 * overwrite its tracking. */
		rec->withdraw_pending = true;
		return true;
	}
	rec->withdraw_pending = false;
	list_del(&rec->list);
	kfree(rec);
	return false;
}

static bool nss_tun_retry_retiring_outer(int ifindex)
{
	struct nss_tun_outer_rec *rec;
	bool done = false;

	mutex_lock(&nss_tun_rule_lock);
	rec = nss_tun_outer_rec_find(ifindex);
	if (!rec) {
		done = true;
	} else if (__nss_tun_outer_withdraw(rec)) {
		rec->withdraw_pending = true;
	} else {
		rec->withdraw_pending = false;
		list_del(&rec->list);
		kfree(rec);
		done = true;
	}
	mutex_unlock(&nss_tun_rule_lock);
	if (done)
		nss_tun_retiring_reap_ifindex(ifindex);
	return done;
}

/* Exit path only: a failed destroy is not retried and the record is
 * dropped anyway -- the module is going away, so nothing could track
 * a firmware rule left behind. The runtime path
 * (nss_tun_outer_withdraw_tun) keeps the record and retries instead.
 */
static void nss_tun_outer_withdraw_all(void)
{
	struct nss_tun_outer_rec *rec, *tmp;

	list_for_each_entry_safe(rec, tmp, &nss_tun_outer_recs, list) {
		__nss_tun_outer_withdraw(rec);
		list_del(&rec->list);
		kfree(rec);
	}
}

/* A bridge device is going away: outer rules that point at its dynamic
 * node must be withdrawn before the firmware node is freed, and the
 * cached ifindex->node mapping is dropped so a reused ifindex gets a
 * fresh node. Runs from the netdevice notifier under RTNL.
 */
static void nss_tun_bridge_release(struct net_device *br)
{
	struct nss_tun_outer_rec *rec;
	struct nss_tun_br_node *node, *tmp;
	struct nss_core *core;
	LIST_HEAD(reap);
	int ifnum = -1;
	bool released = true;

	mutex_lock(&nss_tun_br_lock);
	list_for_each_entry(node, &nss_tun_br_nodes, list)
		if (node->ifindex == br->ifindex) {
			ifnum = node->ifnum;
			break;
		}
	mutex_unlock(&nss_tun_br_lock);
	if (ifnum < 0)
		return;

	mutex_lock(&nss_tun_rule_lock);
	list_for_each_entry(rec, &nss_tun_outer_recs, list)
		if (rec->br_ifnum == ifnum) {
			if (__nss_tun_outer_withdraw(rec)) {
				/* A firmware rule may still point at this
				 * bridge node: keep node and record so a
				 * later retry cannot hit a freed node. */
				rec->withdraw_pending = true;
				released = false;
			} else {
				rec->withdraw_pending = false;
				rec->br_ifnum = -1;
				nss_tun_retiring_collect(rec->tun_ifindex,
							 &reap);
			}
		}
	mutex_unlock(&nss_tun_rule_lock);
	nss_tun_retiring_destroy(&reap);
	if (!released)
		return;

	mutex_lock(&nss_tun_br_lock);
	list_for_each_entry_safe(node, tmp, &nss_tun_br_nodes, list)
		if (node->ifindex == br->ifindex && node->ifnum == ifnum) {
			list_del(&node->list);
			kfree(node);
			break;
		}
	mutex_unlock(&nss_tun_br_lock);

	core = nss_wifi_core_get();
	if (core)
		nss_flow_dyn_free(core, NSS_DYNAMIC_INTERFACE_TYPE_BRIDGE,
				  ifnum);
}

/*
 * The firmware create payload carries the tunnel endpoints, flow label,
 * flags and hop limit. ip -6 tunnel change updates the device before it
 * calls netdev_state_change(), so a NETDEV_CHANGE that leaves the node
 * pair built from the previous values would keep encapsulating with them.
 * A change of proto away from ipip6 also ends this device's offload; the
 * node pair is released and not rebuilt.
 */
static bool nss_tun_params_changed(const struct nss_tun *t,
				   const struct ip6_tnl *tun)
{
	const struct flowi6 *fl6 = &tun->fl.u.ip6;

	if (tun->parms.proto != IPPROTO_IPIP)
		return true;
	return !ipv6_addr_equal(&t->local, &fl6->saddr) ||
	       !ipv6_addr_equal(&t->remote, &fl6->daddr) ||
	       t->flowlabel != fl6->flowlabel ||
	       t->flags != ntohl(tun->parms.flags) ||
	       t->hop_limit != tun->parms.hop_limit;
}

/*
 * Rebuild the node pair of a UP tunnel whose parameters changed. The
 * rules that name the old nodes are withdrawn first; if any DESTROY is
 * refused the change is not built and the old pair stays in service with
 * the pending rules kept for retry (fail closed). Once every rule is
 * gone the old pair is freed -- the entry is already out of the managed
 * list, so an offer arriving in the window stays in software -- and a new
 * pair is created from the current parameters; the next offer puts rules
 * back on it.
 */
static void nss_tun_param_changed(struct net_device *dev)
{
	struct ip6_tnl *tun = netdev_priv(dev);
	struct nss_tun *t;
	struct nss_tun_rule *r, *tmp;
	unsigned int withdrawn = 0, pending = 0;
	int ret;

	mutex_lock(&nss_tun_lock);
	t = nss_tun_find(dev);
	if (!t || !nss_tun_params_changed(t, tun)) {
		mutex_unlock(&nss_tun_lock);
		return;
	}
	list_del(&t->list);
	mutex_unlock(&nss_tun_lock);

	mutex_lock(&nss_tun_rule_lock);
	list_for_each_entry_safe(r, tmp, &nss_tun_rules, list) {
		if (r->tun_ifindex != t->ifindex)
			continue;
		if (__nss_tun_rule_withdraw(r, false, true))
			pending++;
		else
			withdrawn++;
	}
	if (nss_tun_outer_withdraw_tun(t->ifindex))
		pending++;
	mutex_unlock(&nss_tun_rule_lock);

	if (pending) {
		atomic_inc(&nss_tun_param_failed);
		mutex_lock(&nss_tun_lock);
		list_add(&t->list, &nss_tun_list);
		mutex_unlock(&nss_tun_lock);
		pr_warn_ratelimited("nss-tun-ipip6: %s parameter change: %u rule(s) kept after a refused destroy, nodes not rebuilt\n",
				    dev->name, pending);
		return;
	}

	nss_tun_destroy(t);

	/* A device that left ipip6 has no node pair left to build. */
	if (tun->parms.proto != IPPROTO_IPIP) {
		pr_info("nss-tun-ipip6: %s parameter change: proto is no longer ipip6, nodes released\n",
			dev->name);
		return;
	}

	ret = nss_tun_create(dev);
	if (ret) {
		atomic_inc(&nss_tun_param_failed);
		pr_warn_ratelimited("nss-tun-ipip6: %s parameter change: node pair rebuild failed (%d)\n",
				    dev->name, ret);
		return;
	}
	atomic_inc(&nss_tun_param_rebuilds);
	pr_info("nss-tun-ipip6: %s parameter change: rebuilt firmware nodes, %u rule(s) withdrawn\n",
		dev->name, withdrawn);
}

/*
  * ip link set mtu on a managed tunnel. The ABI has no rule-update message
  * and the installed rules carry the MTU from when they were created, so
  * every installed rule of the tunnel is withdrawn here; the next
  * flowtable refresh re-offers the flow and the rule is rebuilt with the
 * current MTU. The outer rule's rebuild hangs off the same re-offer.
  *
  * The _safe iterator is load-bearing: __nss_tun_rule_withdraw() frees the
  * rule it is handed on success; on a refused DESTROY it keeps the rule
  * with withdraw_pending set for the next offer to retry. The outer-v6
  * record is withdrawn with nss_tun_outer_withdraw_tun(), which retains it
  * if DESTROY fails.
  */
static void nss_tun_mtu_changed(struct net_device *dev)
{
	struct nss_tun_rule *r, *tmp;
	unsigned int n = 0;
	bool outer_pending;

	mutex_lock(&nss_tun_rule_lock);
	list_for_each_entry_safe(r, tmp, &nss_tun_rules, list) {
		if (r->tun_ifindex != dev->ifindex || !r->installed)
			continue;
		if (!__nss_tun_rule_withdraw(r, false, false))
			n++;
	}
	outer_pending = nss_tun_outer_withdraw_tun(dev->ifindex);
	mutex_unlock(&nss_tun_rule_lock);
	if (!outer_pending)
		nss_tun_retiring_reap_ifindex(dev->ifindex);
	if (n)
		pr_info("nss-tun-ipip6: mtu change on %s: %u rule(s) withdrawn, re-offer pending\n",
			dev->name, n);
}

/* The knob's OFF path: withdraw every outer rule, keep the records so
 * the debugfs counters survive the recovery they document.
 */
static void nss_tun_outer_disarm_all(void)
{
	struct nss_tun_outer_rec *rec;
	LIST_HEAD(reap);

	mutex_lock(&nss_tun_rule_lock);
	list_for_each_entry(rec, &nss_tun_outer_recs, list) {
		if (__nss_tun_outer_withdraw(rec)) {
			rec->withdraw_pending = true;
		} else {
			rec->withdraw_pending = false;
			nss_tun_retiring_collect(rec->tun_ifindex, &reap);
		}
	}
	mutex_unlock(&nss_tun_rule_lock);
	nss_tun_retiring_destroy(&reap);
}

/* The knob's ON path: attempt creation for every tunnel that already
 * has an installed inner rule.
 */
static void nss_tun_outer_kick_all(void)
{
	struct nss_tun_rule *r;
	int tried[16];
	unsigned int n = 0, i;

	mutex_lock(&nss_tun_rule_lock);
	list_for_each_entry(r, &nss_tun_rules, list) {
		if (!r->installed)
			continue;
		for (i = 0; i < n; i++)
			if (tried[i] == r->tun_ifindex)
				break;
		if (i < n)
			continue;
		if (n < ARRAY_SIZE(tried))
			tried[n++] = r->tun_ifindex;
		nss_tun_outer_maybe(r->tun_ifindex);
	}
	mutex_unlock(&nss_tun_rule_lock);
}

static atomic_t nss_tun_neigh_events = ATOMIC_INIT(0);

/* The outer rule bakes the next-hop MAC in, so a neighbour
 * update that moves the next hop must re-send the rule -- and so must one
 * that leaves the MAC alone but moves the member port or the bridge node
 * the rule names. A neighbour update triggers resolution of the current
 * bridge member port; not every FDB change generates this notification. Netevent
 * notifiers run in atomic context (including the neighbour timer
 * softirq), so the callback only schedules the work below; the
 * resolve, withdraw and firmware messages happen in process context.
 */
static void nss_tun_outer_neigh_work(struct work_struct *work)
{
	struct nss_tun_outer_rec *rec;
	LIST_HEAD(reap);

	mutex_lock(&nss_tun_rule_lock);
	list_for_each_entry(rec, &nss_tun_outer_recs, list) {
		struct nss_tun_snap snap;
		u8 mac[ETH_ALEN];
		int wan_ifnum = -1, br_ifnum = -1;
		u32 wan_mtu = 0;

		if (rec->withdraw_pending) {
			if (__nss_tun_outer_withdraw(rec))
				continue;
			rec->withdraw_pending = false;
			nss_tun_retiring_collect(rec->tun_ifindex, &reap);
			continue;
		}
		if (rec->state != NSS_TUN_OUTER_SENT) {
			/* A pending record may have been waiting for its
			 * next hop to resolve; a neighbour update is the
			 * event that makes the preconditions readable. */
			nss_tun_outer_maybe(rec->tun_ifindex);
			continue;
		}
		if (nss_tun_snapshot(rec->tun_ifindex, &snap))
			continue;
		/* A resolve that cannot be read yet (dst_cache empty,
		 * RTNL busy) is not evidence that the next hop moved:
		 * leave the current rule alone and let a later neighbour
		 * event retry.
		 */
		if (nss_tun_outer_resolve(snap.dev, &snap.remote, &wan_ifnum,
					  &wan_mtu, &br_ifnum, mac, NULL)) {
			dev_put(snap.dev);
			continue;
		}
		if (!is_valid_ether_addr(mac) ||
		    (ether_addr_equal(mac, rec->mac) &&
		     wan_ifnum == rec->wan_ifnum &&
		     br_ifnum == rec->br_ifnum)) {
			dev_put(snap.dev);
			continue;
		}
		rec->neigh_rebuilds++;
		/* Rebuild from the resolve already in hand: withdrawing
		 * first and re-resolving could lose the rule to an empty
		 * dst_cache, RTNL contention or a firmware refusal. */
		if (__nss_tun_outer_withdraw(rec)) {
			dev_put(snap.dev);
			continue;
		}
		nss_tun_outer_send(rec, &snap, wan_ifnum, wan_mtu, br_ifnum,
				   mac);
		dev_put(snap.dev);
	}
	mutex_unlock(&nss_tun_rule_lock);
	nss_tun_retiring_destroy(&reap);
}

static DECLARE_WORK(nss_tun_neigh_work_item, nss_tun_outer_neigh_work);

static int nss_tun_outer_neigh_event(struct notifier_block *nb,
				     unsigned long event, void *ptr)
{
	struct neighbour *neigh = ptr;

	if (event != NETEVENT_NEIGH_UPDATE || !neigh)
		return NOTIFY_DONE;
	if (neigh->tbl->family != AF_INET6)
		return NOTIFY_DONE;
	atomic_inc(&nss_tun_neigh_events);
	if (READ_ONCE(nss_tun_outer_rule))
		schedule_work(&nss_tun_neigh_work_item);
	return NOTIFY_DONE;
}

static struct notifier_block nss_tun_neigh_nb = {
	.notifier_call = nss_tun_outer_neigh_event,
};
static int nss_tun_outer_rule_set(const char *val,
				  const struct kernel_param *kp)
{
	int ret = param_set_bool(val, kp);

	if (ret)
		return ret;
	if (READ_ONCE(nss_tun_outer_rule))
		nss_tun_outer_kick_all();
	else
		nss_tun_outer_disarm_all();
	return 0;
}

static int nss_tun_outer_show(struct seq_file *s, void *v)
{
	struct nss_tun_outer_rec *rec;
	struct nss_tun *t;

	seq_printf(s, "knob %s\n", nss_tun_outer_rule ? "on" : "off");
	seq_printf(s, "outer_egress_ifnum %d\n",
		   READ_ONCE(nss_tun_outer_egress_ifnum));
	seq_printf(s, "neigh_events %u\n",
		   atomic_read(&nss_tun_neigh_events));

	/* The records carry the state; the tunnel list only names them.
	 * Both locks are taken in turn, never nested: a tunnel whose
	 * record is printed without a name line below was unbound
	 * between the two walks, which a status file can tolerate.
	 */
	mutex_lock(&nss_tun_rule_lock);
	list_for_each_entry(rec, &nss_tun_outer_recs, list) {
		__be32 flow_ip[4], return_ip[4];
		int i;

		for (i = 0; i < 4; i++) {
			flow_ip[i] = htonl(rec->tuple.flow_ip[i]);
			return_ip[i] = htonl(rec->tuple.return_ip[i]);
		}
		seq_printf(s, "tun_ifindex %d state %s pending %u outer %d wan %d br %d creates %u destroys %u skip nodst %u noegress %u brnode %u notun %u nomac %u fw %u fw_error %u neigh_rebuilds %u\n",
			   rec->tun_ifindex,
			   nss_tun_outer_state_name[rec->state],
			   rec->withdraw_pending,
			   rec->outer, rec->wan_ifnum, rec->br_ifnum, rec->creates,
			   rec->destroys, rec->skip_nodst,
			   rec->skip_noegress, rec->skip_brnode,
			   rec->skip_notun,
			   rec->skip_nomac,
			   rec->skip_fw, rec->fw_error, rec->neigh_rebuilds);
		if (rec->state == NSS_TUN_OUTER_SENT)
			seq_printf(s, "  tuple %pI6 -> %pI6 proto %u\n",
				   flow_ip, return_ip, rec->tuple.protocol);
	}
	mutex_unlock(&nss_tun_rule_lock);

	mutex_lock(&nss_tun_lock);
	list_for_each_entry(t, &nss_tun_list, list)
		seq_printf(s, "%s ifindex=%d inner=%d outer=%d\n",
			   t->dev->name, t->ifindex, t->inner, t->outer);
	list_for_each_entry(t, &nss_tun_retiring, list)
		seq_printf(s, "retiring ifindex=%d inner=%d outer=%d\n",
			   t->ifindex, t->inner, t->outer);
	mutex_unlock(&nss_tun_lock);

	return 0;
}

/* FLOW_CLS_DESTROY for one direction of a connection: the rule is one per
  * connection, so the first destroy takes it down and the second finds
  * nothing. The flowtable calls destroy before it frees the flow, so the
  * conntrack entry is still the one the rule was built from; if it is NULL
  * already, the stored flow pointer is the fallback key.
  */
static struct flow_offload *nss_tun_flow_of(unsigned long cookie);

static void nss_tun_rule_destroy(struct flow_cls_offload *f)
{
	struct flow_offload *flow = nss_tun_flow_of(f->cookie);
	struct nss_tun_rule *r;
	bool force_destroy;

	if (!flow)
		return;

	mutex_lock(&nss_tun_rule_lock);
	r = flow->ct ? nss_tun_rule_find(flow->ct) :
		       nss_tun_rule_find_flow(flow);
	if (r) {
		/* The flowtable's netdev notifier can run before this
		 * module's NETDEV_DOWN handler, so a device teardown reaches
		 * this callback just before nss_tun_free() releases the nodes
		 * the rule names. An installed rule on a flow whose host
		 * timeout has not run out therefore sends DESTROY even with
		 * destroy_defer set: a live flow can still name a firmware
		 * entry. An expired flow, or a TCP FIN/RST (NF_FLOW_CLOSING)
		 * that the firmware has already dropped, keeps the deferred
		 * teardown so it cannot send a DESTROY that only misses.
		 */
		force_destroy = r->installed &&
				!test_bit(NF_FLOW_CLOSING, &flow->flags) &&
				nf_flow_timeout_delta(flow->timeout) > 0;
		__nss_tun_rule_withdraw(r, false, force_destroy);
	}
	mutex_unlock(&nss_tun_rule_lock);
}

/*
  * Flow backend.
  *
  * The flowtable offers every connection it holds to each block callback
  * it carries, whichever device the connection arrived at. nss-wifi-drv
  * holds the callbacks on its wireless devices and takes a connection only
  * when a station is one end of it, so the DS-Lite connections that face
  * the WAN -- the inner IPv4 side riding an ip6tnl tunnel -- are offered to
  * nobody who would take them and stay in software.
  *
  * This module takes the flowtable's indirect block on the managed ip6tnl
  * devices (the ones whose firmware node pair the tunnel code built) and
  * watches the same offers. It claims an IPv4 connection with a managed
  * tunnel at one end, no foreign end and a conntrack entry: its inner-v4
  * rule is built here (nss_tun_rule_v4(), above) once both directions have
  * been seen. Everything else is refused, so the software path keeps
  * carrying it and the flowtable's bookkeeping stays untouched. IPv6 flows
  * are observed but refused: the outer-v6 rule is built per tunnel.
  */

enum nss_tun_offer_why {
	NSS_TUN_OFFER_CLAIM,	/* a managed tunnel end, no foreign end */
	NSS_TUN_OFFER_NO_TUNNEL,	/* no managed tunnel at either end */
	NSS_TUN_OFFER_FOREIGN,	/* a wireless or raw-IP end: nss-wifi-drv's */
	NSS_TUN_OFFER_NO_META,
	NSS_TUN_OFFER_NO_BASIC,
	NSS_TUN_OFFER_NO_CT,
	NSS_TUN_OFFER_V6,	/* v6 flow: outer rule per tunnel, behind the knob */
	NSS_TUN_OFFER_DNAT,	/* destination-NATed: inbound shape, directions invert */
	NSS_TUN_OFFER_ACTION,	/* an action the rule builder has no field for */
	NSS_TUN_OFFER_NO_IFNUM,	/* ingress has no NSS interface number */
	NSS_TUN_OFFER_NO_PEER_IFNUM,	/* the other end's ingress has none */
	NSS_TUN_OFFER_FW,	/* the firmware refused the rule */
	NSS_TUN_OFFER_FMR,	/* MAP-E FMR mapping: rule carries wrong endpoints */
	NSS_TUN_OFFER_NOMEM,	/* the rule entry could not be allocated */
	NSS_TUN_OFFER_MAX,
};

static LIST_HEAD(nss_tun_blocks);
static DEFINE_MUTEX(nss_tun_fb_lock);
static u32 nss_tun_fb_bound;
static u32 nss_tun_fb_replace, nss_tun_fb_destroy;
static u32 nss_tun_fb_why[NSS_TUN_OFFER_MAX];

/* The connection an offer belongs to, out of the cookie the flowtable passes
 * as the address of the direction's tuple -- the same walk nss-wifi-drv does.
 */
static struct flow_offload *nss_tun_flow_of(unsigned long cookie)
{
	const struct flow_offload_tuple *t = (const void *)cookie;
	struct flow_offload_tuple_rhash *th;

	th = container_of(t, struct flow_offload_tuple_rhash, tuple);

	return container_of(th - t->dir, struct flow_offload, tuplehash[0]);
}

/* Does a tunnel device carry a firmware node pair? */
static bool nss_tun_has_nodes(int ifindex)
{
	return nss_tun_inner_of(ifindex) >= 0;
}

/* The firmware's number for the device a direction arrived on, and its MTU.
  * A DSA switch port's number is its DSA index: nss_iface_bind() in
  * nss-wifi-drv binds core->iface[dp->index], so the number comes from the
  * DSA subsystem rather than out of the core. A managed tunnel's number is
  * its inner node number. Anything else bound through the core's interface
  * table -- a Wi-Fi VAP -- is resolved by nss_flow_ifnum(), which the Wi-Fi
  * driver exports because struct nss_core is opaque to this module. The
  * router's own address (br-lan) has no number and the flow is not claimed.
  * The offer path resolves indexes in init_net.  A foreign netns is outside
  * the supported configuration: ifindexes are unique only within a netns,
  * so the same index can name a different device here.
  * Returns 0 or -ENODEV.
  */
static int nss_tun_dir_ifnum(int ifindex, int *ifnum, u32 *mtu)
{
	struct net_device *dev;
	struct dsa_port *dp;
	struct nss_core *core;
	int inner, ret;

	dev = dev_get_by_index(&init_net, ifindex);
	if (!dev)
		return -ENODEV;

	inner = nss_tun_inner_of(ifindex);
	if (inner >= 0) {
		*ifnum = inner;
		*mtu = dev->mtu;
		dev_put(dev);
		return 0;
	}
	if (dsa_user_dev_check(dev)) {
		dp = dsa_port_from_netdev(dev);
		if (IS_ERR(dp)) {
			dev_put(dev);
			return -ENODEV;
		}
		*ifnum = dp->index;
		*mtu = dev->mtu;
		dev_put(dev);
		return 0;
	}
	/* A Wi-Fi VAP: only the Wi-Fi driver holds the core's binding for it.
	 */
	core = nss_wifi_core_get();
	if (!core) {
		dev_put(dev);
		return -ENODEV;
	}
	ret = nss_flow_ifnum(core, ifindex, mtu);
	dev_put(dev);
	if (ret < 0)
		return -ENODEV;
	*ifnum = ret;
	return 0;
}

/* MAP-E FMR guard: a flow whose remote address falls inside an FMR prefix
 * rides an FMR mapping. This driver sends no NSS_TUNIPIP6_FMR_RULE_ADD/DEL/
 * FLUSH (node create carries fmr_max only), so a tunnel-level rule would
 * name the unmapped endpoints; leave such flows to software. Only tunnels
 * configured with FMRs (ip6_tunnel fmrs) can hit this.
 */
static bool nss_tun_fmr_used(int tun_ifindex, __be32 daddr)
{
	struct nss_tun *t;
	struct net_device *dev = NULL;
	struct ip6_tnl *tun;
	struct __ip6_tnl_fmr *fmr;
	bool used = false;

	mutex_lock(&nss_tun_lock);
	list_for_each_entry(t, &nss_tun_list, list)
		if (t->ifindex == tun_ifindex) {
			dev = t->dev;
			dev_hold(dev);
			break;
		}
	mutex_unlock(&nss_tun_lock);
	if (!dev)
		return false;

	/* parms.fmrs is modified under RTNL. If RTNL is busy, refuse the
	 * flow conservatively rather than walk a list that may change.
	 * Holding the device reference keeps netdev_priv(dev) alive until
	 * the check is done.
	 */
	if (!rtnl_trylock()) {
		dev_put(dev);
		return true;
	}
	tun = netdev_priv(dev);
	for (fmr = tun->parms.fmrs; fmr; fmr = fmr->next) {
		unsigned int plen = fmr->ip4_prefix_len;

		if (plen > 32) {
			used = true;
			break;
		}
		if (!plen ||
		    (ntohl(fmr->ip4_prefix.s_addr) >> (32 - plen)) ==
		    (ntohl(daddr) >> (32 - plen))) {
			used = true;
			break;
		}
	}
	rtnl_unlock();
	dev_put(dev);
	return used;
}

/* Record one offer and judge it. A claim offer is taken: the direction's
 * half of the rule is recorded, and once both directions have been seen the
 * inner-v4 rule is sent. Every other verdict is a refusal, so the
 * connection stays on the software path and the flowtable's bookkeeping
 * stays untouched.
 */
static int nss_tun_offer(struct flow_cls_offload *f)
{
	struct flow_rule *rule = flow_cls_offload_flow_rule(f);
	struct flow_offload *flow;
	const struct flow_offload_tuple *t;
	struct flow_match_meta meta = {};
	struct flow_action_entry *act;
	u8 why = NSS_TUN_OFFER_CLAIM;
	u32 iifidx, oifidx, redir_ifidx = 0, meta_iifidx = 0;
	bool dnat = false;
	struct net_device *dev;
	struct ethhdr eth = {};
	bool tunnel = false, foreign_rawip = false, bad_action = false;
	bool tun_orig;
	u32 i, priority = 0;
	int dir_ifnum = -ENODEV, tun_ifindex = -1, inner = -ENODEV;
	int peer_ifnum = -ENODEV;
	u32 dir_mtu = 0, peer_mtu = 0;
	int ret = -EOPNOTSUPP;

	mutex_lock(&nss_tun_fb_lock);
	nss_tun_fb_replace++;
	mutex_unlock(&nss_tun_fb_lock);

	t = (const struct flow_offload_tuple *)f->cookie;
	flow = nss_tun_flow_of(f->cookie);

	iifidx = t->iifidx;
	oifidx = flow->tuplehash[!t->dir].tuple.iifidx;
	dnat = test_bit(NF_FLOW_DNAT, &flow->flags);


	/* The tunnel record's tuple side names the flow direction's
	 * ingress: on the ORIGINAL tuple the direction enters at the
	 * tunnel side (the DNAT-inbound shape), on the REPLY tuple at a
	 * LAN port (outbound).
	 */
	tun_orig = !!flow->tuplehash[FLOW_OFFLOAD_DIR_ORIGINAL].tuple.tun_num;

	if (!flow_rule_match_key(rule, FLOW_DISSECTOR_KEY_META)) {
		why = NSS_TUN_OFFER_NO_META;
		goto record;
	}
	if (!flow_rule_match_key(rule, FLOW_DISSECTOR_KEY_BASIC)) {
		why = NSS_TUN_OFFER_NO_BASIC;
		goto record;
	}

	flow_rule_match_meta(rule, &meta);
	meta_iifidx = meta.key->ingress_ifindex;

	/* The rewritten header this direction delivers with, and the actions
	 * the rule has fields for -- the same walk nss_flow_parse_dir() does.
	 * Anything else (a tunnel, VLAN/PPPoE or other encap this rule has
	 * no field for) is not claimed: leaving the flow in software is the
	 * only honest answer.
	 */
	flow_action_for_each(i, act, &rule->action) {
		switch (act->id) {
		case FLOW_ACTION_MANGLE:
			/* NAT turns into IP4/IP6 and TCP/UDP header mangles;
			 * the rule carries those translations in its
			 * conntrack-derived xlate fields, so only the Ethernet
			 * rewrite is read from the action list. */
			switch (act->mangle.htype) {
			case FLOW_ACT_MANGLE_HDR_TYPE_ETH:
				if (act->mangle.offset >
				    sizeof(eth) - sizeof(u32)) {
					bad_action = true;
					break;
				}
				*(u32 *)((u8 *)&eth + act->mangle.offset) =
					(*(u32 *)((u8 *)&eth +
						  act->mangle.offset) &
					 ~act->mangle.mask) |
					act->mangle.val;
				break;
			case FLOW_ACT_MANGLE_HDR_TYPE_IP4:
			case FLOW_ACT_MANGLE_HDR_TYPE_IP6:
			case FLOW_ACT_MANGLE_HDR_TYPE_TCP:
			case FLOW_ACT_MANGLE_HDR_TYPE_UDP:
				break;
			default:
				bad_action = true;
				break;
			}
			break;
		case FLOW_ACTION_REDIRECT:
			if (act->dev)
				redir_ifidx = act->dev->ifindex;
			break;
		case FLOW_ACTION_PRIORITY:
			priority = act->priority;
			break;
		case FLOW_ACTION_CSUM:
			/* Added by the kernel for NATed flows; the firmware
			 * recomputes checksums from the rule's xlate fields. */
			break;
		case FLOW_ACTION_VLAN_POP:
		default:
			bad_action = true;
			break;
		}
	}

	/* Flag a raw-IP end foreign. A raw-IP device carries no
	 * interface number this module can place, so a flow with one stays
	 * with nss-wifi-drv's frame path. A wireless end is not foreign:
	 * nss_tun_dir_ifnum() resolves its interface number through
	 * nss_flow_ifnum(), and the MAC is not a gate, so this driver places
	 * the ingress on the Wi-Fi VAP.
	 */
	rcu_read_lock();
	dev = dev_get_by_index_rcu(&init_net, iifidx);
	if (dev && dev->type == ARPHRD_RAWIP)
		foreign_rawip = true;
	dev = dev_get_by_index_rcu(&init_net, oifidx);
	if (dev && dev->type == ARPHRD_RAWIP)
		foreign_rawip = true;
	if (redir_ifidx) {
		dev = dev_get_by_index_rcu(&init_net, redir_ifidx);
		if (dev && dev->type == ARPHRD_RAWIP)
			foreign_rawip = true;
	}
	rcu_read_unlock();

	/* Identify the tunnel this connection rides: the tuple whose egress
	 * crossed the tunnel carries the tunnel's endpoints and inner protocol,
	 * so match them against the managed tunnels -- the iifidx/oifidx name
	 * the underlay, not the tunnel.
	 */
	{
		const struct flow_offload_tuple *tt = NULL;

		if (t->tun_num)
			tt = t;
		else if (flow->tuplehash[!t->dir].tuple.tun_num)
			tt = &flow->tuplehash[!t->dir].tuple;

		if (tt) {
			inner = nss_tun_inner_by_tun(&tt->tun, &tun_ifindex);
			tunnel = (inner >= 0);
		}
	}
	if (!tunnel) {
		/* Fallback: a managed tunnel device appearing directly at one
		 * of the ends (the shape other tunnel types / kernels use).
		 */
		tunnel = nss_tun_has_nodes(iifidx) ||
			 nss_tun_has_nodes(oifidx) ||
			 nss_tun_has_nodes(redir_ifidx);
		if (tunnel) {
			inner = nss_tun_inner_of(iifidx);
			if (inner >= 0)
				tun_ifindex = iifidx;
			else {
				inner = nss_tun_inner_of(oifidx);
				if (inner >= 0)
					tun_ifindex = oifidx;
				else {
					inner = nss_tun_inner_of(redir_ifidx);
					if (inner >= 0)
						tun_ifindex = redir_ifidx;
				}
			}
		}
	}

	if (!tunnel) {
		why = NSS_TUN_OFFER_NO_TUNNEL;
		goto record;
	}
	/* A foreign raw-IP end stays with nss-wifi-drv. A wireless
	 * end is claimed: the rule builder names the Wi-Fi VAP as the ingress
	 * and the tunnel's inner node carries the rest.
	 */
	if (foreign_rawip) {
		why = NSS_TUN_OFFER_FOREIGN;
		goto record;
	}
	if (!flow->ct) {
		why = NSS_TUN_OFFER_NO_CT;
		goto record;
	}
	/* A MAP-E flow whose inner destination falls in an FMR prefix
	 * rides an FMR mapping; this driver programs no FMR rule and the
	 * tunnel-level rule would name the wrong endpoints.
	 */
	if (nss_tun_fmr_used(tun_ifindex,
			     flow->ct->tuplehash[IP_CT_DIR_ORIGINAL].tuple.dst.u3.ip)) {
		why = NSS_TUN_OFFER_FMR;
		goto record;
	}
	/* IPv6 flows are observed but refused: the outer-v6 rule is built
	 * per tunnel, behind the tunnel_outer_rule knob (default ON).
	 */
	if (t->l3proto != NFPROTO_IPV4) {
		why = NSS_TUN_OFFER_V6;
		goto record;
	}
	/* A destination-NATed flow that originates at a LAN port (port
	 * forward, hairpin) keeps the default direction assignment: its tunnel
	 * record sits on the REPLY tuple. The inbound shape -- record on the
	 * ORIGINAL tuple, the direction entering at the tunnel side -- is
	 * claimed as well and the rule builder swaps the interface assignment
	 * for it. Without the swap the firmware misroutes the flow direction
	 * and the host never sees the packets.
	 */
	if (dnat && !tun_orig) {
		why = NSS_TUN_OFFER_DNAT;
		goto record;
	}
	if (bad_action) {
		why = NSS_TUN_OFFER_ACTION;
		goto record;
	}

	/* The offered direction's own ingress, resolved to the firmware's
	 * number and MTU.
	 */
	if (nss_tun_dir_ifnum(meta_iifidx, &dir_ifnum, &dir_mtu)) {
		why = NSS_TUN_OFFER_NO_IFNUM;
		goto record;
	}
	/* The other direction's ingress has to be nameable as well. The rule
	 * names an ingress node per direction, so a flow whose far end is a
	 * dev with no NSS interface number can never get a rule: the offers
	 * leave the entry with one direction seen, and the claim that came
	 * first had already put the tunnel record into the flow's software
	 * forwarding, where nft_flow_offload() IPIP-encapsulates the packet
	 * toward the tunnel peer instead of delivering it to that dev.
	 */
	if (nss_tun_dir_ifnum(oifidx, &peer_ifnum, &peer_mtu)) {
		why = NSS_TUN_OFFER_NO_PEER_IFNUM;
		goto record;
	}
	/* The MAC is NOT a gate. TUNIPIP6 offload holds with a zero/blank MAC:
	 * the node_addr of a TUNIPIP6 node is not filled, and carry is unchanged
	 * with a blank rule MAC. A DS-Lite egress is the tunnel, so the ORIGINAL
	 * direction's mangle carries no dst MAC -- gating on it refused every
	 * DS-Lite connection. Record whatever the mangle carried and move on.
	 */

	/* The managed tunnel and its inner node were resolved above, from the
	 * tuple's tunnel endpoints (inner / tun_ifindex).
	 */

	/* Both directions of one connection arrive as separate offers; the
	 * rule needs both (seen == 0x3).
	 * Returning 0 on the first direction claims the flow for this block,
	 * so the flowtable offers the other direction here next -- the same
	 * shape as nss_flow_replace().
	 */
	mutex_lock(&nss_tun_rule_lock);
	{
		struct nss_tun_rule *r = nss_tun_rule_find(flow->ct);
		struct nss_tun_dir old;
		struct nss_core *core;
		u32 old_priority;
		u8 old_protocol = t->l4proto;
		bool rebuild = false;

		/* A previous teardown DESTROY was refused and kept this rule.
		 * Retry it before a create can reuse the tuple.
		 */
		if (r && r->withdraw_pending) {
			ret = nss_tun_rule_v4_destroy_installed(r);
			if (ret) {
				nss_tun_rule_failed++;
				mutex_unlock(&nss_tun_rule_lock);
				why = NSS_TUN_OFFER_FW;
				goto record;
			}
		}
		if (!r) {
			r = kzalloc(sizeof(*r), GFP_KERNEL);
			if (!r) {
				nss_tun_rule_failed++;
				mutex_unlock(&nss_tun_rule_lock);
				why = NSS_TUN_OFFER_NOMEM;
				ret = -ENOMEM;
				goto record;
			}
			nf_conntrack_get(&flow->ct->ct_general);
			r->ct = flow->ct;
			r->flow = flow;
			r->tun_ifindex = tun_ifindex;
			r->inner = inner;
			r->tun_side_orig = tun_orig;
			r->protocol = t->l4proto;
			/* Index by tuple and stamp the creation generation
			 * before the rule becomes visible to the walk.
			 */
			nss_tun_rule_set_tuple(r, flow->ct);
			r->gen = ++nss_tun_rule_gen;
			list_add(&r->list, &nss_tun_rules);
			hlist_add_head(&r->hnode,
				       &nss_tun_rule_hash[nss_tun_tuple_hash5(
					       r->tuple.flow_ip,
					       r->tuple.flow_ident,
					       r->tuple.return_ip,
					       r->tuple.return_ident,
					       r->tuple.protocol)]);
		} else {
			/* The flowtable can rebuild a flow for the same
			 * conntrack entry; refresh everything that came
			 * from the offer rather than keeping the first
			 * offer's tunnel metadata. A rebuilt flow's other
			 * direction has not been offered yet, so drop the
			 * stale half and wait for its offer.
			 */
			old_protocol = r->protocol;
			if (r->tun_ifindex != tun_ifindex ||
			    r->inner != inner ||
			    r->tun_side_orig != tun_orig ||
			    r->protocol != t->l4proto)
				rebuild = true;
			r->tun_ifindex = tun_ifindex;
			r->inner = inner;
			r->tun_side_orig = tun_orig;
			if (r->protocol != t->l4proto) {
				r->protocol = t->l4proto;
				rebuild = true;
			}
			if (r->flow != flow) {
				r->flow = flow;
				memset(&r->dir[!t->dir], 0,
				       sizeof(r->dir[0]));
				r->seen &= ~BIT(!t->dir);
				rebuild = true;
			}
		}

		old = r->dir[t->dir];
		old_priority = r->priority;
		r->dir[t->dir].ifnum = dir_ifnum;
		r->dir[t->dir].mtu = dir_mtu;
		memcpy(r->dir[t->dir].mac, eth.h_dest, ETH_ALEN);
		r->seen |= BIT(t->dir);
		r->priority = priority;
		if (rebuild)
			r->refresh_pending = true;

		if (r->seen != 0x3) {
			mutex_unlock(&nss_tun_rule_lock);
			why = NSS_TUN_OFFER_CLAIM;
			ret = 0;
			goto record;
		}

		/* A refresh of an installed rule asks for nothing new unless
		 * the next hop, MTU, priority or tunnel metadata moved, or
		 * a previous re-create is still pending.
		 */
		if (r->installed && !r->refresh_pending &&
		    old_priority == priority &&
		    ether_addr_equal(old.mac, r->dir[t->dir].mac) &&
		    old.ifnum == r->dir[t->dir].ifnum &&
		    old.mtu == r->dir[t->dir].mtu) {
			/* A refresh of an installed rule is one of
			 * the outer rule's attempt points: the flow is
			 * alive, and UL may have filled the dst_cache
			 * since the last attempt.
			 */
			nss_tun_outer_maybe(r->tun_ifindex);
			mutex_unlock(&nss_tun_rule_lock);
			why = NSS_TUN_OFFER_CLAIM;
			ret = 0;
			goto record;
		}

		r->refresh_pending = true;
		core = nss_wifi_core_get();
		ret = core ? nss_tun_rule_v4(core, r, flow->ct) : -ENODEV;
		if (ret) {
			nss_tun_rule_failed++;
			r->protocol = old_protocol;
			/* Keep the entry: the next refresh re-offers and retries. If a rule was
			 * already installed, leave installed set so its teardown still
			 * sends DESTROY, and keep refresh_pending set so the next offer
			 * retries the create. Return the error so the flowtable does
			 * not mark the flow offloaded without a rule.
			 */
			mutex_unlock(&nss_tun_rule_lock);
			why = NSS_TUN_OFFER_FW;
			goto record;
		}
		r->installed = true;
		r->refresh_pending = false;
		nss_tun_rule_pushed++;
		/* A rule just landed: make sure the connection-engine
		 * walk is running so its entry gets observed.
		 */
		nss_tun_walk_kick();
		/* An inner rule just landed for this tunnel: one of
		 * the outer rule's attempt points (its gates decide).
		 */
		nss_tun_outer_maybe(r->tun_ifindex);
		mutex_unlock(&nss_tun_rule_lock);
	}
	why = NSS_TUN_OFFER_CLAIM;
	ret = 0;

record:
	mutex_lock(&nss_tun_fb_lock);
	nss_tun_fb_why[why]++;
	mutex_unlock(&nss_tun_fb_lock);

	return ret;
}

/* Per-flow statistics for the flowtable's GC. nf_flow_table expires an
  * offloaded flow NF_FLOW_TIMEOUT (30 s) after its last stats refresh and
  * refreshes it from what the backend reports (flow_offload_work_stats());
  * without this callback the flow would die at that timeout no matter the
  * traffic. The CE walk stamps lastused only for rules whose firmware
  * delta is non-zero (see nss_tun_sync_mark), at the walk period, so report
  * that, with the firmware-carried delta since the last reply:
  * nf_ct_acct_add() accumulates, so a delta keeps conntrack accounting
  * whole without double-counting the soft-path packets the ct already saw.
  */
static int nss_tun_flow_stats(struct flow_cls_offload *f)
{
	struct flow_offload *flow = nss_tun_flow_of(f->cookie);
	const struct nf_conntrack_tuple *o;
	struct nss_tun_rule *r;
	u32 key[5];
	u32 bucket;
	bool found = false;

	if (!flow || !flow->ct)
		return -ENOENT;

	o = &flow->ct->tuplehash[IP_CT_DIR_ORIGINAL].tuple;
	key[0] = ntohl(o->src.u3.ip);
	key[1] = ntohs(o->src.u.all);
	key[2] = ntohl(o->dst.u3.ip);
	key[3] = ntohs(o->dst.u.all);
	key[4] = o->dst.protonum;
	bucket = nss_tun_tuple_hash5(key[0], key[1], key[2], key[3], key[4]);

	mutex_lock(&nss_tun_rule_lock);
	hlist_for_each_entry(r, &nss_tun_rule_hash[bucket], hnode) {
		if (r->tuple.flow_ip != key[0] ||
		    r->tuple.flow_ident != key[1] ||
		    r->tuple.return_ip != key[2] ||
		    r->tuple.return_ident != key[3] ||
		    r->tuple.protocol != key[4] ||
		    r->flow != flow || !r->installed)
			continue;

		/* Report the firmware-carried delta since the last STATS reply
		 * so conntrack accounting reflects the hardware path. The
		 * kernel asks once per direction and adds each answer to that
		 * conntrack direction, so report the queried direction's own
		 * WAN-tap delta against its own base.
		 */
		{
			const struct flow_offload_tuple *qt = (const void *)f->cookie;
			enum flow_offload_tuple_dir qdir = qt->dir;
			u64 cur_pkts, cur_bytes, d_pkts, d_bytes;

			if ((unsigned int)qdir >= FLOW_OFFLOAD_DIR_MAX)
				qdir = FLOW_OFFLOAD_DIR_ORIGINAL;
			/* The kernel queries ORIGINAL first and then REPLY and
			 * adds each result to that conntrack direction. Report
			 * only the queried direction's own packet count: the
			 * per-rule rx/tx aggregates already hold both taps, so
			 * summing them would count every packet twice.
			 */
			cur_pkts = r->ct_pkts[qdir];
			cur_bytes = r->ct_bytes[qdir];
			d_pkts = cur_pkts - r->last_stats_pkts[qdir];
			d_bytes = cur_bytes - r->last_stats_bytes[qdir];
			r->last_stats_pkts[qdir] = cur_pkts;
			r->last_stats_bytes[qdir] = cur_bytes;
			/* A rule the walk never stamped (a short flow whose packets all landed
			 * before the rule installed, so the firmware never saw it) has
			 * lastused 0, which the flowtable reads as "last seen at boot"
			 * and expires at once. Stamp the current time once instead: the
			 * flow gets its full timeout from now and then expires if it
			 * never carries anything.
			 */
			if (!r->lastused)
				r->lastused = jiffies;
			flow_stats_update(&f->stats, d_bytes, d_pkts, 0,
					  r->lastused, FLOW_ACTION_HW_STATS_DELAYED);
		}
		found = true;
		break;
	}
	mutex_unlock(&nss_tun_rule_lock);

	return found ? 0 : -ENOENT;
}

static int nss_tun_flow_block_cb(enum tc_setup_type type, void *type_data,
					void *cb_priv)
{
	struct flow_cls_offload *f = type_data;

	if (type != TC_SETUP_CLSFLOWER)
		return -EOPNOTSUPP;

	switch (f->command) {
	case FLOW_CLS_REPLACE:
		return nss_tun_offer(f);
	case FLOW_CLS_DESTROY:
		mutex_lock(&nss_tun_fb_lock);
		nss_tun_fb_destroy++;
		mutex_unlock(&nss_tun_fb_lock);
		nss_tun_rule_destroy(f);
		return 0;
	case FLOW_CLS_STATS:
		return nss_tun_flow_stats(f);
	default:
		return -EOPNOTSUPP;
	}
}

/* The flowtable's offer path for a device without ndo_setup_tc: an ip6tnl is
 * one, so its block arrives through here with the flowtable as @data. Only a
 * managed tunnel (one whose firmware node pair exists) is taken; any
 * other device is refused.
 */
static int nss_tun_indr_cb(struct net_device *dev, struct Qdisc *sch,
					void *cb_priv, enum tc_setup_type type,
					void *type_data, void *data,
					void (*cleanup)(struct flow_block_cb *block_cb))
{
	struct flow_block_offload *f = type_data;
	struct flow_block_cb *block_cb;

	if (type != TC_SETUP_FT)
		return -EOPNOTSUPP;
	if (dev->type != ARPHRD_TUNNEL6)
		return -EOPNOTSUPP;
	if (f->binder_type != FLOW_BLOCK_BINDER_TYPE_CLSACT_INGRESS)
		return -EOPNOTSUPP;

	f->driver_block_list = &nss_tun_blocks;

	switch (f->command) {
	case FLOW_BLOCK_BIND:
		/* Only a tunnel with firmware nodes can take flows. UNBIND
		 * must not depend on the nodes still existing: the tunnel
		 * may have gone down first, and the block callback still
		 * has to be released.
		 */
		if (!nss_tun_has_nodes(dev->ifindex))
			return -EOPNOTSUPP;
		/* A catch-up bind (this module loading after the flowtable) carries
		 * no block pointer: nothing to look up yet.
		 */
		block_cb = NULL;
		if (f->block)
			block_cb = flow_block_cb_lookup(f->block,
					nss_tun_flow_block_cb, dev);
		if (block_cb) {
			flow_block_cb_incref(block_cb);
			return 0;
		}

		block_cb = flow_indr_block_cb_alloc(nss_tun_flow_block_cb,
					dev, dev, NULL, f, dev,
					sch, data, &nss_tun_blocks,
					cleanup);
		if (IS_ERR(block_cb))
			return PTR_ERR(block_cb);

		flow_block_cb_incref(block_cb);
		flow_block_cb_add(block_cb, f);
		list_add_tail(&block_cb->driver_list, &nss_tun_blocks);
		mutex_lock(&nss_tun_fb_lock);
		nss_tun_fb_bound++;
		mutex_unlock(&nss_tun_fb_lock);
		netdev_info(dev, "nss tunipip6: flowtable block bound\n");
		return 0;
	case FLOW_BLOCK_UNBIND:
		/* Look the callback up in the flowtable's block. A catch-up
		 * bind registered on our own list only, so fall back to that:
		 * without it its refcount, our list entry and the bound count
		 * would be left behind.
		 */
		block_cb = NULL;
		if (f->block)
			block_cb = flow_block_cb_lookup(f->block,
				nss_tun_flow_block_cb, dev);
		if (!block_cb) {
			list_for_each_entry(block_cb, &nss_tun_blocks,
					driver_list) {
				if (block_cb->cb_ident == dev &&
				    block_cb->cb == nss_tun_flow_block_cb)
					break;
			}
			if (&block_cb->driver_list == &nss_tun_blocks)
				return -ENOENT;
		}

		if (!flow_block_cb_decref(block_cb)) {
			/* Withdraw this device's rules before letting go. */
			nss_tun_rules_withdraw_tun(dev->ifindex, false);
			flow_indr_block_cb_remove(block_cb, f);
			list_del(&block_cb->driver_list);
			mutex_lock(&nss_tun_fb_lock);
			nss_tun_fb_bound--;
			mutex_unlock(&nss_tun_fb_lock);
			netdev_info(dev, "nss tunipip6: flowtable block released\n");
		}
		return 0;
	default:
		return -EOPNOTSUPP;
	}
}

/* ---- debugfs: operational views ---- */

static struct dentry *nss_tun_dbg;

static int nss_tun_stats_show(struct seq_file *s, void *v)
{
	u32 pushed, failed;
	u64 destroyed, destroy_failed, destroy_dropped;

	mutex_lock(&nss_tun_fb_lock);
	seq_printf(s, "bound %u\n", nss_tun_fb_bound);
	seq_printf(s, "param rebuilds %u failed %u\n",
		   atomic_read(&nss_tun_param_rebuilds),
		   atomic_read(&nss_tun_param_failed));
	seq_printf(s, "replace %u destroy %u\n", nss_tun_fb_replace,
			nss_tun_fb_destroy);
	seq_printf(s, "verdict claim %u no-tunnel %u foreign %u no-meta %u no-basic %u no-ct %u v6 %u dnat %u action %u no-ifnum %u no-peer-ifnum %u fw %u fmr %u enomem %u\n",
		   nss_tun_fb_why[NSS_TUN_OFFER_CLAIM],
		   nss_tun_fb_why[NSS_TUN_OFFER_NO_TUNNEL],
		   nss_tun_fb_why[NSS_TUN_OFFER_FOREIGN],
		   nss_tun_fb_why[NSS_TUN_OFFER_NO_META],
		   nss_tun_fb_why[NSS_TUN_OFFER_NO_BASIC],
		   nss_tun_fb_why[NSS_TUN_OFFER_NO_CT],
		   nss_tun_fb_why[NSS_TUN_OFFER_V6],
		   nss_tun_fb_why[NSS_TUN_OFFER_DNAT],
		   nss_tun_fb_why[NSS_TUN_OFFER_ACTION],
		   nss_tun_fb_why[NSS_TUN_OFFER_NO_IFNUM],
		   nss_tun_fb_why[NSS_TUN_OFFER_NO_PEER_IFNUM],
		   nss_tun_fb_why[NSS_TUN_OFFER_FW],
		   nss_tun_fb_why[NSS_TUN_OFFER_FMR],
		   nss_tun_fb_why[NSS_TUN_OFFER_NOMEM]);
	mutex_unlock(&nss_tun_fb_lock);
	mutex_lock(&nss_tun_rule_lock);
	pushed = nss_tun_rule_pushed;
	failed = nss_tun_rule_failed;
	destroyed = nss_tun_rule_destroyed;
	destroy_failed = nss_tun_rule_destroy_failed;
	destroy_dropped = nss_tun_rule_destroy_dropped;
	mutex_unlock(&nss_tun_rule_lock);
	seq_printf(s, "rules pushed %u failed %u\n", pushed, failed);
	seq_printf(s, "rule destroy ok %llu failed %llu dropped %llu\n",
		   destroyed, destroy_failed, destroy_dropped);
	return 0;
}

static int nss_tun_tunnels_show(struct seq_file *s, void *v)
{
	struct nss_tun *t;

	mutex_lock(&nss_tun_lock);
	list_for_each_entry(t, &nss_tun_list, list)
		seq_printf(s, "%s ifindex=%d inner=%d outer=%d\n",
					t->dev->name, t->ifindex, t->inner, t->outer);
	mutex_unlock(&nss_tun_lock);

	return 0;
}

static int nss_tun_rules_show(struct seq_file *s, void *v)
{
	struct nss_tun_rule *r;
	__be32 flow_ip, return_ip;

	mutex_lock(&nss_tun_rule_lock);
	list_for_each_entry(r, &nss_tun_rules, list) {
		/* The tuple is host-endian; %pI4 wants network order. */
		flow_ip = htonl(r->tuple.flow_ip);
		return_ip = htonl(r->tuple.return_ip);
		seq_printf(s, "%pI4:%u -> %pI4:%u proto %u tun_ifindex %d inner %d seen 0x%x installed %u pending %u prio %u\n",
					&flow_ip, r->tuple.flow_ident,
					&return_ip, r->tuple.return_ident,
					r->tuple.protocol, r->tun_ifindex, r->inner,
					r->seen, r->installed, r->withdraw_pending,
					r->priority);
	}
	mutex_unlock(&nss_tun_rule_lock);

	return 0;
}

/* The connection-engine walk's view: how much of the firmware's CE table
 * it has paged, what it matched, and the per-rule counters it banks. It
 * shows the CE/CME tables being driven.
 */
static int nss_tun_cewalk_show(struct seq_file *s, void *v)
{
	struct nss_tun_rule *r;
	__be32 flow_ip, return_ip;

	seq_printf(s, "walk enable %d period_ms %u index %u\n",
		   READ_ONCE(nss_tun_ce_walk_enable),
		   READ_ONCE(nss_tun_walk_period_ms),
		   READ_ONCE(nss_tun_walk_index));
	seq_printf(s, "req %llu err %llu\n",
		   READ_ONCE(nss_tun_walk_req), READ_ONCE(nss_tun_walk_err));
	seq_puts(s, "req/err are the sweep's own; the counters below are read under the lock that writes them\n");
	seq_puts(s, "rules (lastused jiffies; rx/tx firmware-carried pkts/bytes):\n");
	mutex_lock(&nss_tun_rule_lock);
	seq_printf(s, "rec %llu touch %llu gone %llu miss %llu stale %llu deferred %llu\n",
		   nss_tun_walk_rec, nss_tun_walk_touch, nss_tun_walk_gone,
		   nss_tun_walk_miss, nss_tun_walk_stale,
		   nss_tun_destroy_deferred);
	seq_printf(s, "notify rx %llu drop %llu rec %llu touch %llu gone %llu miss %llu stale %llu\n",
		   (unsigned long long)atomic64_read(&nss_tun_notify_rx),
		   (unsigned long long)atomic64_read(&nss_tun_notify_drop),
		   nss_tun_notify_rec, nss_tun_notify_touch,
		   nss_tun_notify_gone, nss_tun_notify_miss,
		   nss_tun_notify_stale);
	seq_puts(s, "gone: FLUSH/EVICT records that matched a rule; stale: a record for a tuple whose rule is newer than the generation it was matched against, skipped; its interval is not reported again\n");
	seq_printf(s, "destroy_defer %d\n", READ_ONCE(nss_tun_destroy_defer));
	list_for_each_entry(r, &nss_tun_rules, list) {
		flow_ip = htonl(r->tuple.flow_ip);
		return_ip = htonl(r->tuple.return_ip);
		seq_printf(s, "  %pI4:%u -> %pI4:%u proto %u installed %u pending %u lastused %lu rx %llu/%llu tx %llu/%llu\n",
			   &flow_ip, r->tuple.flow_ident,
			   &return_ip, r->tuple.return_ident,
			   r->tuple.protocol, r->installed,
			   r->withdraw_pending, r->lastused, r->rx_pkts,
			   r->rx_bytes, r->tx_pkts, r->tx_bytes);
	}
	mutex_unlock(&nss_tun_rule_lock);
	return 0;
}

#define NSS_TUN_DBG_SEQ(_name, _show)\
static int _name ## _open(struct inode *inode, struct file *file)\
{\
	return single_open(file, _show, NULL);\
} \
\
static const struct file_operations _name ## _fops = {\
	.owner		= THIS_MODULE,\
	.open		= _name ## _open,\
	.read		= seq_read,\
	.llseek	= seq_lseek,\
	.release	= single_release,\
}

NSS_TUN_DBG_SEQ(nss_tun_stats, nss_tun_stats_show);
NSS_TUN_DBG_SEQ(nss_tun_tunnels, nss_tun_tunnels_show);
NSS_TUN_DBG_SEQ(nss_tun_rules, nss_tun_rules_show);
NSS_TUN_DBG_SEQ(nss_tun_outer, nss_tun_outer_show);
NSS_TUN_DBG_SEQ(nss_tun_cewalk, nss_tun_cewalk_show);

static int nss_tun_fb_init(void)
{
	int ret;

	/* Registration catches up on flowtables already bound (the module
	 * normally loads after firewall4): the kernel replays the bind for
	 * every device an earlier indr setup touched, so the tunnels the
	 * flowtable lists get this module's block callback right away.
	 * The priv names the registration the way nss-wifi-drv names its
	 * own, so a later unregister finds this module's block callbacks.
	 */
	ret = flow_indr_dev_register(nss_tun_indr_cb, &nss_tun_blocks);
	if (ret) {
		pr_warn("nss-tun-ipip6: flowtable registration failed: %d\n",
			ret);
		return ret;
	}

	nss_tun_dbg = debugfs_create_dir("nss_tun_ipip6", NULL);
	debugfs_create_file("stats", 0444, nss_tun_dbg, NULL,
				&nss_tun_stats_fops);
	debugfs_create_file("tunnels", 0444, nss_tun_dbg, NULL,
				&nss_tun_tunnels_fops);
	debugfs_create_file("rules", 0444, nss_tun_dbg, NULL,
				&nss_tun_rules_fops);
	debugfs_create_file("outer", 0444, nss_tun_dbg, NULL,
				&nss_tun_outer_fops);
	debugfs_create_file("cewalk", 0444, nss_tun_dbg, NULL,
				&nss_tun_cewalk_fops);
	return 0;
}

static void nss_tun_fb_exit(void)
{
	debugfs_remove_recursive(nss_tun_dbg);
	flow_indr_dev_unregister(nss_tun_indr_cb, &nss_tun_blocks, NULL);
}

/* One teardown path for a failed init and for module exit. When
 * @fb_registered is false the flowtable block was never registered, so
 * only the state set up before that point is released.
 */
static void nss_tun_cleanup(bool fb_registered)
{
	struct nss_tun_br_node *node;
	struct nss_tun_rule *r, *tmp;
	struct nss_tun *t;
	struct nss_core *core = nss_wifi_core_get();

	/* Stop the neighbour work before any state it walks is torn
	 * down: unregister first so no new work can be scheduled, then
	 * drain the one that may be running.
	 */
	unregister_netevent_notifier(&nss_tun_neigh_nb);
	cancel_work_sync(&nss_tun_neigh_work_item);

	/* Unregistering the device notifier replays NETDEV_DOWN for an up
	 * device and NETDEV_UNREGISTER for every device, so tunnels and bridges
	 * still held by the module are released here as well; after this
	 * returns no further NETDEV_* event can reach the module.
	 */
	unregister_netdevice_notifier(&nss_tun_nb);

	/* Detach the receive observer first: no new terminal record may
	 * queue work, and once the callback is drained nothing still adds
	 * to the list while the workqueue is torn down below.
	 */
	nss_flow_unreg_notify_cb();
	cancel_work_sync(&nss_tun_notify_work);
	nss_tun_notify_free_pending();

	/* Unregister the flowtable block first: from here no offer, stats
	 * or destroy can arrive, so nothing can kick the walk again while it
	 * is being torn down. The block must not outlive the workqueue: an
	 * offer landing after destroy_workqueue() would queue work on the
	 * destroyed queue.
	 */
	if (fb_registered)
		nss_tun_fb_exit();

	/* Stop the connection-engine walk before the rules go away.
	 * Clear the enable flag first, so a walk that is already running
	 * cannot requeue itself past the cancel.
	 */
	WRITE_ONCE(nss_tun_ce_walk_enable, 0);
	cancel_delayed_work_sync(&nss_tun_walk_work);
	destroy_workqueue(nss_tun_walk_wq);
	kfree(nss_tun_walk_buf);
	nss_tun_walk_buf = NULL;

	/* Pull every rule first, while the firmware nodes they name still
	 * exist. The unbind callbacks already withdrew the rules bound to
	 * a device during fb_exit(); this covers the rest.
	 */
	nss_tun_rules_withdraw_all();

	/* Tunnels retired while an outer-rule DESTROY was pending: the
	 * module is going away, so free their node pairs after the last
	 * withdraw attempt above.
	 */
	nss_tun_retiring_reap();

	/* Defensive: withdrawing a rule removes it from the list, so
	 * nothing should be left here. Drop whatever is and let the
	 * firmware age its connection entry out on its own.
	 */
	mutex_lock(&nss_tun_rule_lock);
	list_for_each_entry_safe(r, tmp, &nss_tun_rules, list) {
		pr_warn_ratelimited("nss-tun-ipip6: rule still on the list at exit, dropping\n");
		if (!hlist_unhashed(&r->hnode))
			hlist_del(&r->hnode);
		list_del(&r->list);
		nf_ct_put(r->ct);
		kfree(r);
	}
	mutex_unlock(&nss_tun_rule_lock);

	/* The bridge nodes name firmware nodes the outer rules used;
	 * nothing refers to them once the rules are gone. Free the firmware
	 * nodes outside br_lock because the message round-trip can sleep.
	 */
	for (;;) {
		mutex_lock(&nss_tun_br_lock);
		if (list_empty(&nss_tun_br_nodes)) {
			mutex_unlock(&nss_tun_br_lock);
			break;
		}
		node = list_first_entry(&nss_tun_br_nodes,
					struct nss_tun_br_node, list);
		list_del(&node->list);
		mutex_unlock(&nss_tun_br_lock);
		if (core)
			nss_flow_dyn_free(core, NSS_DYNAMIC_INTERFACE_TYPE_BRIDGE,
					  node->ifnum);
		kfree(node);
	}

	/* The CE/CME DMA tables the firmware accepted are deliberately not
	 * unmapped here (also on a failed init after CE init ran): the
	 * firmware may still DMA into them, and freeing them would turn
	 * unload or a failed load into a use-after-free. A refused
	 * registration is unmapped and freed in nss_tun_ce_init_family().
	 */
	mutex_lock(&nss_tun_lock);
	while (!list_empty(&nss_tun_list)) {
		t = list_first_entry(&nss_tun_list, struct nss_tun, list);
		list_del(&t->list);
		mutex_unlock(&nss_tun_lock);
		/* Free directly: nss_tun_free() would search the list for a
		 * device that is no longer on it and free nothing.
		 */
		nss_tun_destroy(t);
		mutex_lock(&nss_tun_lock);
	}
	mutex_unlock(&nss_tun_lock);
}

static int __init nss_tun_init(void)
{
	struct net *net;
	struct net_device *dev;
	int ret;

	/* The walk work is statically initialized; nss_tun_walk_kick()
	 * is a no-op until the workqueue below exists.
	 */

	/* The walk's own workqueue and its one message buffer. */
	nss_tun_walk_wq = alloc_workqueue("nss_tun_ce", WQ_UNBOUND, 1);
	if (!nss_tun_walk_wq)
		return -ENOMEM;

	nss_tun_walk_buf = kzalloc(NSS_TUN_WALK_BUF, GFP_KERNEL);
	if (!nss_tun_walk_buf) {
		destroy_workqueue(nss_tun_walk_wq);
		return -ENOMEM;
	}

	ret = register_netdevice_notifier(&nss_tun_nb);
	if (!ret) {
		ret = register_netevent_notifier(&nss_tun_neigh_nb);
		if (ret)
			unregister_netdevice_notifier(&nss_tun_nb);
	}
	if (ret) {
		kfree(nss_tun_walk_buf);
		nss_tun_walk_buf = NULL;
		destroy_workqueue(nss_tun_walk_wq);
		return ret;
	}

	/* Tunnels already up when the module loads never see NETDEV_UP. */
	rtnl_lock();
	for_each_net(net) {
		for_each_netdev(net, dev) {
			if (dev->type == ARPHRD_TUNNEL6 &&
			    (dev->flags & IFF_UP) && !nss_tun_find(dev))
				nss_tun_create(dev);
		}
	}
	rtnl_unlock();

	/* Register the CE tables before the flowtable block is registered
	 * and its debugfs files exist: a flow offered right after
	 * flow_indr_dev_register() may create a firmware rule that expects
	 * the tables to exist.
	 */
	if (READ_ONCE(nss_tun_ce_init_enable))
		nss_tun_ce_init();

	/* The observer starts before a flow can be offered, so a connection
	 * the firmware flushes before any sweep reaches it still banks.
	 */
	nss_flow_reg_notify_cb(nss_tun_rx_sync_observer);

	ret = nss_tun_fb_init();
	if (ret) {
		nss_tun_cleanup(false);
		return ret;
	}

	return 0;
}

static void __exit nss_tun_exit(void)
{
	nss_tun_cleanup(true);
}

module_init(nss_tun_init);
module_exit(nss_tun_exit);

MODULE_LICENSE("Dual BSD/GPL");
MODULE_DESCRIPTION("NSS IPIP6 tunnel offload (IPv4-in-IPv6)");
