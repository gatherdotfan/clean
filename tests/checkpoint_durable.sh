#!/bin/sh
# A checkpoint (`RunReplay.checkpoint`) is the state a later run goes on from, and what lets the blocks behind it
# be deleted: it must be on the disk before it counts. Loads the slot 444 test snapshot and saves its state at
# once (`replay --live --until 444`, no blocks), and checks:
#
#   1. with every fsync failing (EIO, as when the disk loses a write it had taken; tests/fail_syscall.py), the
#      save fails: no bank.bin is published and the run does not end with success;
#   2. (where strace is installed) on a disk that works, every file the save publishes in STATE/live is
#      fsynced before it is renamed into place, and the directory is fsynced after bank.bin is.
#
#   tests/checkpoint_durable.sh     after make
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/checkpoint-durable
F=tests/snapshots/snapshot-444-CFJEVKJdfZAFvBh57ZeCE3KD8LvuWbL753ScyFwGvvio.tar.zst
mkdir -p $W
pass=0
fail=0
n=$$
store=$W/store-$n
$B snapshot --file $F --accounts $store --workers 1 --nodes 127.0.0.1:9 > $store.out 2>&1 || { echo "FAIL  cannot load $F"; exit 1; }

# 1. fsync failing
s=$W/eio-$n
cp -r $store $s
mkdir -p $s-blocks
python3 -I tests/fail_syscall.py 74 5 $B replay --state $s --blocks $s-blocks --live --until 444 --fetchers 1 > $s.out 2>&1
code=$?
if [ $code -ne 0 ] && [ ! -e $s/live/bank.bin ]; then
  echo "ok    every fsync failing: the save fails, no bank.bin (exit $code)"; pass=$((pass + 1))
else
  echo "FAIL  every fsync failing: exit $code, bank.bin $([ -e $s/live/bank.bin ] && echo published || echo absent)"
  grep "saved at" $s.out
  fail=$((fail + 1))
fi

# 2. the order of the system calls
if command -v strace > /dev/null; then
  s=$W/order-$n
  cp -r $store $s
  mkdir -p $s-blocks
  strace -f -o $s.strace -e trace=open,openat,fsync,fdatasync,rename,renameat,renameat2,close -e signal=none \
    $B replay --state $s --blocks $s-blocks --live --until 444 --fetchers 1 > $s.out 2>&1
  # each rename into live/ needs an fsync of the .tmp file's descriptor between its open and the rename;
  # after the rename of bank.bin, an fsync of a descriptor opened on the live directory itself
  why=$(awk -v live="$s/live" '
    { sub(/^[0-9]+ +/, "") }
    /^open(at)?\(/ && /= [0-9]+$/ {
      split($0, q, "\""); fd = $NF
      path[fd] = q[2]; synced[fd] = 0
    }
    /^f(data)?sync\(/ && /= 0$/ {
      fd = $0; sub(/^f(data)?sync\(/, "", fd); sub(/\).*/, "", fd)
      synced[fd] = 1
      if (path[fd] == live && banked) dirsynced = 1
    }
    /^close\(/ { fd = $0; sub(/^close\(/, "", fd); sub(/\).*/, "", fd); if (synced[fd]) wassynced[path[fd]] = 1 }
    /^rename/ && index($0, live "/") {
      split($0, q, "\""); src = q[2]
      if (!wassynced[src]) printf " %s renamed unsynced;", substr(src, length(live) + 2)
      if (src ~ /bank\.bin\.tmp$/) banked = 1
    }
    END { if (!banked) printf " no bank.bin;"; else if (!dirsynced) printf " live/ not fsynced after bank.bin;" }
  ' $s.strace)
  if [ -z "$why" ]; then
    echo "ok    every file published durably, then the directory"; pass=$((pass + 1))
  else
    echo "FAIL  publication order:$why"; fail=$((fail + 1))
  fi
else
  echo "skip  publication order (no strace)"
fi

echo "checkpoint_durable: $pass passed, $fail failed"
[ $fail -eq 0 ]
