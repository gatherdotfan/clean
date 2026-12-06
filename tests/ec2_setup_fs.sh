#!/bin/sh
# Run setup through the mount, with only read-only utilities and stubs on PATH.
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
bin="$tmp/bin"
mkdir "$bin"
export DATA="$tmp/bed data" RUN_USER=fixture LOG="$tmp/commands" PACKAGES="$tmp/packages"
for cmd in bash dirname cut awk tr; do ln -s "$(command -v "$cmd")" "$bin/$cmd"; done
cat > "$bin/stub" <<'STUB'
#!/bin/sh
set -eu
cmd=${0##*/}
case "$cmd" in
  id) echo 0 ;;
  uname) echo x86_64 ;;
  getent) echo 'fixture:x:1000:1000::/home/fixture:/bin/bash' ;;
  apt-get) echo "$*" >> "$PACKAGES" ;;
  mountpoint) exit 1 ;;
  lsblk)
    if [ "$1" = -dnpo ]; then
      printf '%s\n' '/dev/fixture0 Amazon EC2 NVMe Instance Storage' '/dev/fixture1 Amazon EC2 NVMe Instance Storage'
    fi ;;
  mdadm|mkfs.ext4|mkfs.xfs) echo "$cmd $*" >> "$LOG" ;;
  mkdir) [ "$#" = 2 ] && [ "$1" = -p ] && [ "$2" = "$DATA" ] ;;
  mount)
    [ "$#" = 4 ] && [ "$4" = "$DATA" ] || exit 1
    echo "$cmd $*" >> "$LOG"
    exit 77 ;; # End before setup writes host configuration.
  *) exit 99 ;;
esac
STUB
chmod +x "$bin/stub"
for cmd in id uname getent apt-get mountpoint lsblk mdadm mkfs.ext4 mkfs.xfs mkdir mount; do
  ln -s stub "$bin/$cmd"
done

for fs in default ext4 xfs; do
  : > "$LOG"
  : > "$PACKAGES"
  rc=0
  (if [ "$fs" = default ]; then unset FS; else export FS="$fs"; fi
   PATH="$bin" deploy/ec2/setup.sh) > "$tmp/setup.log" 2>&1 || rc=$?
  [ "$rc" = 77 ] || { cat "$tmp/setup.log"; exit 1; }
  case "$fs" in
    xfs) format='mkfs.xfs -f -m reflink=1 /dev/md0' ;;
    *) format='mkfs.ext4 -q -F -m 0 -E nodiscard /dev/md0' ;;
  esac
  cat > "$tmp/expected" <<EXPECTED
mdadm --create /dev/md0 --run --level=0 --raid-devices=2 /dev/fixture0 /dev/fixture1
$format
mount -o noatime /dev/md0 $DATA
EXPECTED
  diff -u "$tmp/expected" "$LOG"
  if [ "$fs" = xfs ]; then grep -w xfsprogs "$PACKAGES" >/dev/null; fi
done

: > "$LOG"
: > "$PACKAGES"
if FS=bogus PATH="$bin" deploy/ec2/setup.sh > "$tmp/setup.log" 2>&1; then exit 1; fi
grep -F bogus "$tmp/setup.log" >/dev/null
[ ! -s "$LOG" ]
[ ! -s "$PACKAGES" ]
echo 'EC2 setup filesystem choices passed'
