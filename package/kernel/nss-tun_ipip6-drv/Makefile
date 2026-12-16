include $(TOPDIR)/rules.mk
include $(INCLUDE_DIR)/kernel.mk

PKG_NAME:=nss-tun_ipip6-drv
PKG_RELEASE:=1
PKG_LICENSE:=GPL-2.0-only

include $(INCLUDE_DIR)/package.mk

define KernelPackage/nss-tun_ipip6-drv
  SECTION:=kernel
  CATEGORY:=Kernel modules
  SUBMENU:=Network Devices
  TITLE:=NSS IPIP6 (IPv4-in-IPv6) tunnel offload
  DEPENDS:=kmod-nss-wifi-drv
  FILES:=$(PKG_BUILD_DIR)/nss-tun-ipip6-drv.ko
endef

define KernelPackage/nss-tun_ipip6-drv/description
  Builds the firmware's IPIP6 tunnel node pair (an inner encapsulating node and
  an outer decapsulating node) for each ip6tnl device, so the NSS firmware can
  carry IPv4 inside IPv6. The tunnel lives here, separate from
  nss-wifi-drv, and reaches the firmware only through the transport that driver
  exports. nss-wifi-drv stays the one host driver that owns the
  NSS core, its rings and its message transport.
endef

define Build/Prepare
	mkdir -p $(PKG_BUILD_DIR)
	$(CP) ./src/* $(PKG_BUILD_DIR)/
endef

define Build/Compile
	+$(KERNEL_MAKE) M="$(PKG_BUILD_DIR)" modules
endef

define KernelPackage/nss-tun_ipip6-drv/install
	$(INSTALL_DIR) $(1)/etc/init.d
	$(INSTALL_BIN) ./files/nss-tun-ipip6.init $(1)/etc/init.d/nss-tun-ipip6
endef

$(eval $(call KernelPackage,nss-tun_ipip6-drv))
