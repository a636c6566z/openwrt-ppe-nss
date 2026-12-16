obj-m += nss-tun-ipip6-drv.o
nss-tun-ipip6-drv-objs := nss_tun_ipip6.o

# nss-wifi-drv publishes its transport header to the staging tree; reach it as
# <nss-wifi-drv/nss_transport.h>.
ccflags-y += -I$(STAGING_DIR)/usr/include
