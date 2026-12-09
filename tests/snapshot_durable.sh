#!/bin/sh
# A store is loaded once state.json says so: a replay goes on from it from then on, and the archive may be
# deleted. So everything the store is made of must be on the disk before that marker is, as a checkpoint's is
# (tests/checkpoint_durable.sh). Loads the slot 520 test snapshot, and an incremental on it, and checks:
#
#   1. with every fsync failing (EIO, as when the disk loses a write it had taken; tests/fail_syscall.py), the
#      load fails and leaves no state.json;
#   2. (where strace is installed) on a disk that works, for a fresh load, a load with --replace over a store
#      and an incremental update: every file of the store (each shard's log and index, the manifest, the status
#      cache) is fsynced, under its own name or one renamed to it, before state.json is put in place; the
#      store's directory is fsynced after the last name changed in it and before state.json; and state.json
#      itself is fsynced before it is renamed into place, and the directory after; for a fresh load, which made
#      the store's directory, the directory above it is fsynced before state.json too.
#
#   tests/snapshot_durable.sh     after make
set -u
cd "$(dirname "$0")/.."
B=build/leansol
A=tests/snapshots/incremental
FULL=$A/snapshot-520-85ZeUv724kuiJ2fWVh3fJD7a6i9W558f31EMNLXsZTX4.tar.zst
I736=$A/incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst
W=build/snapshot-durable-$$
mkdir -p $W
pass=0
fail=0

# 1. fsync failing
python3 -I tests/fail_syscall.py 74 5 $B snapshot --file $FULL --accounts $W/eio --workers 2 --nodes 127.0.0.1:9 > $W/eio.out 2>&1
code=$?
if [ $code -ne 0 ] && [ ! -e $W/eio/state.json ]; then
  echo "ok    every fsync failing: the load fails, no state.json (exit $code)"; pass=$((pass + 1))
else
  echo "FAIL  every fsync failing: exit $code, state.json $([ -e $W/eio/state.json ] && echo published || echo absent)"
  tail -3 $W/eio.out
  fail=$((fail + 1))
fi

# 2. the order of the system calls
# order NAME DIR ABOVE CMD...: runs CMD under strace and checks the order above for the store in DIR (and, if
# ABOVE is not empty, that ABOVE is fsynced before state.json)
order() {
  name=$1; dir=$2; above=$3; shift 3
  strace -f -o $W/trace -e trace=open,openat,fsync,fdatasync,rename,renameat,renameat2,close,unlink,unlinkat \
    -e signal=none "$@" > $W/out 2>&1
  code=$?
  if [ $code -ne 0 ]; then
    echo "FAIL  $name: exit $code"; tail -3 $W/out; fail=$((fail + 1)); return
  fi
  # (descriptors are each process's own: a descriptor is named by its process and number)
  why=$(ls "$dir" | awk -v dir="$dir" -v above="$above" -v trace=$W/trace '
    FNR == NR { if ($0 ~ /^(accounts|index)-[0-9]+\.bin$|^manifest\.bin$|^status_cache\.bin$/) want[dir "/" $0] = 1; next }
    {
      pid = $1; sub(/^[0-9]+ +/, "")
      # (with several processes, strace splits a call that waits: "fsync(3 <unfinished ...>", then later
      # "<... fsync resumed>) = 0"; the two are joined, at the place it finished)
      if ($0 ~ /<unfinished \.\.\.>$/) { pend[pid] = $0; sub(/ *<unfinished \.\.\.>$/, "", pend[pid]); next }
      if ($0 ~ /^<\.\.\. [a-z0-9_]+ resumed>/) { r = $0; sub(/^<\.\.\. [a-z0-9_]+ resumed> */, "", r); $0 = pend[pid] r }
      if ($0 ~ /^open(at)?\(/ && $0 ~ /= [0-9]+$/) {
        split($0, q, "\""); fd = pid ":" $NF; path[fd] = q[2]
      } else if ($0 ~ /^f(data)?sync\(/ && $0 ~ /= 0$/) {
        fd = $0; sub(/^f(data)?sync\(/, "", fd); sub(/\).*/, "", fd); fd = pid ":" fd
        synced[path[fd]] = 1
        if (path[fd] == dir) { dirSyncAt = NR; if (marked) dirAfterMarker = 1 }
        if (above != "" && path[fd] == above && !marked) aboveSynced = 1
      } else if ($0 ~ /^rename/ && $0 ~ /= 0$/) {
        split($0, q, "\""); src = q[2]; dst = q[4]
        if (synced[src]) synced[dst] = 1
        if (dst == dir "/state.json") {
          marked = 1
          if (!synced[src]) printf " state.json renamed unsynced;"
          for (f in want) if (!synced[f]) printf " %s not fsynced before state.json;", substr(f, length(dir) + 2)
          if (dirSyncAt == 0 || dirSyncAt < lastBefore) printf " the directory not fsynced after its last change, before state.json;"
          if (above != "" && !aboveSynced) printf " the directory above the store not fsynced before state.json;"
        } else if (index(dst, dir "/") == 1) lastBefore = NR
      } else if ($0 ~ /^unlink/ && $0 ~ /= 0$/) {
        split($0, q, "\""); if (index(q[2], dir "/") == 1 && !marked) lastBefore = NR
      }
    }
    END {
      if (!marked) printf " no state.json;"
      else if (!dirAfterMarker) printf " the directory not fsynced after state.json;"
    }' - $W/trace)
  if [ -z "$why" ]; then
    echo "ok    $name: every file of the store on the disk, then its directory, then state.json"; pass=$((pass + 1))
  else
    echo "FAIL  $name:$why"; fail=$((fail + 1))
  fi
}
if command -v strace > /dev/null; then
  order "a fresh load" $W/a $W $B snapshot --file $FULL --accounts $W/a --workers 2 --nodes 127.0.0.1:9
  order "a load with --replace over a store" $W/a "" $B snapshot --file $FULL --accounts $W/a --workers 3 --replace --nodes 127.0.0.1:9
  order "an incremental update" $W/a "" $B snapshot --incremental-file $I736 --accounts $W/a --nodes 127.0.0.1:9
else
  echo "skip  publication order (no strace)"
fi

rm -rf $W
echo "snapshot_durable: $pass passed, $fail failed"
[ $fail -eq 0 ]
