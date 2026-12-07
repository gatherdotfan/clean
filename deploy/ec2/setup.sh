#!/usr/bin/env bash
# Prepares a fresh Ubuntu (22.04 or 24.04) x86-64 EC2 instance for the test runs in deploy/ec2/README.md.
#
#   sudo deploy/ec2/setup.sh
#
# Run it from a checkout of this repository, as the user who will run the tests (through sudo). It:
#   1. installs the few packages the scripts use;
#   2. puts the instance-store NVMe disks (one, or several as RAID 0) on /var/lib/leansol;
#   3. sets the kernel up as the client expects;
#   4. installs the official Lean toolchain (elan), for `make proofs`;
#   5. builds the client with `make`, and prints what the processor offers it.
#
# It also sets the kernel up so that step2-follow.sh can profile (perf) and see each process's time waiting
# on disk (delay accounting).
#
# It contacts nothing but Ubuntu's mirrors, GitHub (elan and the Lean toolchain) and nothing of Solana's:
# no node is started. Instance store is ephemeral: stopping the instance (not rebooting) empties it.
set -euo pipefail

REPO=$(cd "$(dirname "$0")/../.." && pwd)
DATA=${DATA:-/var/lib/leansol}
RUN_USER=${RUN_USER:-${SUDO_USER:-ubuntu}}
RUN_HOME=$(getent passwd "$RUN_USER" | cut -d: -f6)

[ "$(id -u)" = 0 ] || { echo "setup: run with sudo"; exit 1; }
[ "$(uname -m)" = x86_64 ] || { echo "setup: x86-64 only (the client is x86-64 machine code; Graviton will not run it)"; exit 1; }
if [ ! -f "$REPO/Makefile" ] || [ ! -d "$REPO/client" ]; then echo "setup: run from a checkout of the repository"; exit 1; fi

say() { printf '\n== %s\n' "$*"; }

case "${FS:-ext4}" in
  ext4) formatter=(mkfs.ext4 -q -F -m 0 -E nodiscard); fs_packages=() ;;
  xfs)  formatter=(mkfs.xfs -f -m reflink=1); fs_packages=(xfsprogs) ;;
  *) echo "setup: unsupported FS '$FS' (choose ext4 or xfs)" >&2; exit 1 ;;
esac

say "1. packages"
apt-get update -q
DEBIAN_FRONTEND=noninteractive apt-get install -yq git make curl jq python3 mdadm sysstat iproute2 util-linux shellcheck procps "${fs_packages[@]}"
# perf, for `step2-follow.sh profile`: /usr/bin/perf (linux-tools-common) runs the one built for the running
# kernel, which on AWS is an -aws flavour (linux-tools-6.8.0-1021-aws, say). Not needed by anything else, so a
# kernel without its tools package in the archive only loses the profile.
if ! DEBIAN_FRONTEND=noninteractive apt-get install -yq linux-tools-common "linux-tools-$(uname -r)"; then
  DEBIAN_FRONTEND=noninteractive apt-get install -yq linux-tools-common linux-tools-aws \
    || echo "setup: WARNING: no perf for kernel $(uname -r): step2-follow.sh profile will not work"
fi

say "2. instance-store NVMe on $DATA"
if mountpoint -q "$DATA"; then
  echo "$DATA is already mounted: left as it is"
else
  mapfile -t disks < <(lsblk -dnpo NAME,MODEL | awk '/Instance Storage/ {print $1}')
  if [ ${#disks[@]} -eq 0 ]; then
    echo "setup: no instance-store NVMe disk found. Use an instance type with local NVMe (i4i, i7i, c7id, m7id...);"
    echo "       EBS alone is too slow for the accounts store."
    exit 1
  fi
  for d in "${disks[@]}"; do
    if [ -n "$(lsblk -no FSTYPE,MOUNTPOINT "$d" | tr -d ' \n')" ] && [ "${FORCE:-0}" != 1 ]; then
      echo "setup: $d already holds a filesystem or is mounted; not formatting it (FORCE=1 to format anyway)"
      exit 1
    fi
  done
  if [ ${#disks[@]} -eq 1 ]; then
    dev=${disks[0]}
  else
    dev=/dev/md0
    mdadm --create "$dev" --run --level=0 --raid-devices=${#disks[@]} "${disks[@]}"
  fi
  "${formatter[@]}" "$dev"
  mkdir -p "$DATA"
  # Not in /etc/fstab: the disks are empty again after a stop, and a boot must not wait for them.
  mount -o noatime "$dev" "$DATA"
fi
install -d -o "$RUN_USER" -g "$RUN_USER" "$DATA" "$DATA/state" "$DATA/spool" "$DATA/results" "$DATA/bench"
df -h "$DATA"

say "3. kernel settings"
conf=/etc/sysctl.d/90-leansol.conf
{
  echo "# For lean-solana-client (deploy/ec2/setup.sh)."
  # io_uring is how the node moves datagrams by default (README, "How datagrams move"); with it disabled
  # the node falls back to one system call a datagram.
  if [ -e /proc/sys/kernel/io_uring_disabled ]; then echo "kernel.io_uring_disabled = 0"; fi
  # The client sets no socket buffer sizes, so every UDP port gets the default. Mainnet sends the node about
  # 12,000 datagrams a second; a larger default is a precaution, not something the client documents.
  echo "net.core.rmem_default = 8388608"
  echo "net.core.rmem_max = 134217728"
  echo "net.core.wmem_default = 8388608"
  echo "net.core.wmem_max = 134217728"
  echo "net.core.netdev_max_backlog = 30000"
  # The JIT maps one 256 GiB memory file twice, shared and not reserved (rt/Rt.lean, codeReserve). Only
  # strict accounting (2) refuses that; Ubuntu's default (0) grants it.
  echo "vm.overcommit_memory = 0"
  # For step2-follow.sh: `profile` runs perf as the test user on its own processes, kernel functions named
  # (Ubuntu's default, 4, refuses perf to all but root), and procs.log's time waiting on disk per process is
  # the kernel's delay accounting, off by default.
  echo "kernel.perf_event_paranoid = 1"
  echo "kernel.kptr_restrict = 0"
  if [ -e /proc/sys/kernel/task_delayacct ]; then echo "kernel.task_delayacct = 1"; fi
} > "$conf"
sysctl -q -p "$conf"
# Tiles, shards, spool and fetcher processes keep many files open.
cat > /etc/security/limits.d/90-leansol.conf <<EOF
$RUN_USER soft nofile 1048576
$RUN_USER hard nofile 1048576
EOF
# No huge pages are needed: the client maps its memory itself and asks for none (no MAP_HUGETLB).
echo "transparent huge pages: $(cat /sys/kernel/mm/transparent_hugepage/enabled) (left as it is)"

say "4. the official Lean toolchain (for make proofs)"
if [ ! -x "$RUN_HOME/.elan/bin/lake" ]; then
  sudo -u "$RUN_USER" -H sh -c 'curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none'
fi
# The first call fetches the toolchain named in lean-toolchain.
sudo -u "$RUN_USER" -H sh -c "cd '$REPO' && '$RUN_HOME/.elan/bin/lake' --version"

say "5. build the client"
sudo -u "$RUN_USER" -H make -C "$REPO"
sudo -u "$RUN_USER" -H sh -c "cd '$REPO' && build/leanc -I rt -I lib -o build/ec2-cpu deploy/ec2/bench/cpu.lean &&
  build/leanc -I rt -I lib -o build/ec2-crypto deploy/ec2/bench/crypto.lean"
bits=$(sudo -u "$RUN_USER" -H "$REPO/build/ec2-cpu")
echo "$bits"
case "$bits" in
  *sha=true*wide=true*) echo "SHA-NI and AVX-512 are there: the fast paths will run." ;;
  *) echo "WARNING: SHA-NI or AVX-512 is missing (sha=, wide= above). Use Intel Ice Lake or later, or AMD Zen 4." ;;
esac
case "$bits" in
  *jit=true*) ;;
  *) echo "WARNING: the JIT's code reservation was refused; programs will run in the interpreter." ;;
esac

say "done"
echo "Next: deploy/ec2/step1-offline.sh (as $RUN_USER, not as root). Log out and in once for the new file limit."
