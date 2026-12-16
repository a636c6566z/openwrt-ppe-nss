/* SPDX-License-Identifier: GPL-2.0-only */
/*
 * Transport a separate NSS tunnel module (nss-tun-ipip6-drv) uses to reach the
 * firmware through nss-wifi-drv, the one host driver that owns the core, its
 * rings and its message transport. nss-wifi-drv keeps the Wi-Fi data plane;
 * this is the thin slice it publishes so a tunnel can build its nodes and
 * rules without reaching into the driver.
 *
 * Take the core with nss_wifi_core_get() and re-read it per use: it is cleared
 * before the core goes away, so a caller never holds a pointer across removal.
 * The message ABI (nss_cmn_msg, the tunipip6 create payload, the interface
 * types) lives in nss_fw.h, fixed by the firmware.
 */
#ifndef __NSS_TRANSPORT_H
#define __NSS_TRANSPORT_H

#include <linux/types.h>
#include "nss_fw.h"

/* Interface number the firmware labels the global IPv4 connection
 * table messages with (NSS_INTERFACE_IPV4 in the host driver).
 */
#ifndef NSS_INTERFACE_IPV4
#define NSS_INTERFACE_IPV4	161
#endif

struct nss_core;
struct sk_buff;
struct net_device;
struct napi_struct;

/* The one NSS core this driver runs, or NULL once it is gone. */
struct nss_core *nss_wifi_core_get(void);

/* The core's device, for a module that must DMA to the firmware (the
 * connection-engine tables). NULL once the core is gone.
 */
struct device *nss_wifi_dev_get(void);

/* Send a message to the firmware and wait for its answer. */
int nss_msg_send(struct nss_core *core, void *msg, size_t len);
int nss_msg_send_quiet(struct nss_core *core, void *msg, size_t len);

/* Send @len bytes of request and read @room bytes of answer back into the
 * same buffer. The two differ for a request whose reply carries an array
 * sized by the buffer, like the connection-engine statistics sweep (the
 * CONN_STATS_SYNC_MANY walk reads a page of connection records into a
 * buffer far larger than the eight-byte index/size request).
 */
int nss_msg_transact(struct nss_core *core, void *msg, size_t len, size_t room);

/* Allocate or free a dynamic firmware node of a given interface type. */
int nss_flow_dyn_alloc(struct nss_core *core, u32 type);
void nss_flow_dyn_free(struct nss_core *core, u32 type, int if_num);

/* Bind a firmware node's interface number to a host netdev so frames the
 * firmware delivers for that node reach the stack through nss_data_recv()
 * instead of being dropped for want of a device. The tunnel decapsulates a
 * packet and, finding no inner connection entry, hands the exception back on
 * the inner node's interface number; without a binding here those exceptions
 * (the downlink of every not-yet-offloaded flow) are silently discarded and
 * the flow never establishes. The vendor driver does the equivalent in
 * nss_core_register_subsys_dp(); the mesh nodes are bound the same way.
 * Unregister before freeing the node.
 */
void nss_flow_reg_iface(struct nss_core *core, u32 if_num, struct net_device *dev);
void nss_flow_unreg_iface(struct nss_core *core, u32 if_num);

/* Register a per-interface RX callback. When one is set for an interface
 * number, nss_data_recv() hands the firmware's frame to it raw (before
 * eth_type_trans()) instead of the generic Ethernet delivery. The tunnel
 * module uses this for its node interfaces: the firmware's decapsulation
 * exceptions are bare IP, which the Ethernet delivery path would misparse
 * and drop (the downlink black hole). The slot is RCU-protected: the
 * receive path loads it once under rcu_read_lock() and runs the callback
 * with that lock held, so the callback may not sleep. Use
 * nss_flow_unreg_rx_cb() to clear it and wait for a callback already in
 * flight before the module's nodes or netdev are torn down.
 */
void nss_flow_reg_rx_cb(struct nss_core *core, u32 if_num,
			void (*cb)(struct net_device *, struct sk_buff *,
				     struct napi_struct *));
void nss_flow_unreg_rx_cb(struct nss_core *core, u32 if_num);

/* Register the one observer that sees every message the firmware sends
 * unasked, including the per-connection sync records that report a
 * connection flushed or evicted. It runs in the receive path, so it runs
 * in atomic context and may not sleep; a user with a table of its own
 * copies what it needs and arranges the work. NULL waits for an
 * observer already in flight.
 */
typedef void (*nss_flow_notify_cb_t)(const struct nss_cmn_msg *ncm, u32 len);
void nss_flow_reg_notify_cb(nss_flow_notify_cb_t cb);
void nss_flow_unreg_notify_cb(void);

/* Hand a frame down to the firmware to place, on the data ring rather
 * than the command one, addressed to the firmware node in @if_num.
 * nss_data_send() owns the skb once it returns 0; on any error the
 * caller still owns it. See nss_ring.c for the buffer rules (one
 * descriptor, linearised, word-aligned, DMA-mapped both ways when
 * the virtual flag is set).
 */
int nss_data_send(struct nss_core *core, struct sk_buff *skb, u32 if_num,
		  u16 flags);

/* A frame handed to a host-side node, to be routed as if it had arrived
 * on that node's device. Same value as nss_drv.h's
 * NSS_H2N_FLAG_VIRTUAL_BUFFER.
 */
#define NSS_H2N_FLAG_VIRTUAL_BUFFER	0x2000

int nss_flow_ifnum(struct nss_core *core, int ifindex, u32 *mtu);

#endif /* __NSS_TRANSPORT_H */
