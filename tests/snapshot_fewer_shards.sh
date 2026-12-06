#!/bin/sh
# A full snapshot loaded with --replace over a store of more shards than it has itself: the shards beyond its
# number are the old store's, of no use to the new one, and must not be left on the disk.
#
#   tests/snapshot_fewer_shards.sh      (needs build/leansol)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/tests/fewer-shards-$$
OLD=tests/snapshots/snapshot-444-CFJEVKJdfZAFvBh57ZeCE3KD8LvuWbL753ScyFwGvvio.tar.zst
NEW=tests/snapshots/snapshot-4632-of6khBic5GiFpTy8eZbpnUncZF4CQGfYsR9B7GUFVxA.tar.zst
mkdir -p $W
pass=0
fail=0
ok() { echo "ok    $1"; pass=$((pass + 1)); }
bad() { echo "FAIL  $1"; fail=$((fail + 1)); }
shards() { (cd "$1" && ls accounts-*.bin index-*.bin | tr '\n' ' '); }

for mode in "" --one-process; do
  s=$W/store$mode
  $B snapshot --file $OLD --accounts $s --workers 4 --nodes 127.0.0.1:9 > $W/load.txt 2>&1 ||
    { bad "load slot 444 in 4 shards"; tail -3 $W/load.txt; continue; }
  $B snapshot $mode --file $NEW --accounts $s --workers 2 --replace --nodes 127.0.0.1:9 > $W/out.txt 2>&1 ||
    { bad "replace it with slot 4632 in 2 shards${mode:+ ($mode)}"; tail -3 $W/out.txt; continue; }
  [ "$(shards $s)" = "accounts-00.bin accounts-01.bin index-00.bin index-01.bin " ] &&
    ok "replaced with slot 4632 in 2 shards${mode:+ ($mode)}: only those 2 are left" ||
    bad "replaced with slot 4632 in 2 shards${mode:+ ($mode)}, the store has $(shards $s)"
done

echo "snapshot_fewer_shards: $pass passed, $fail failed"
[ $fail -eq 0 ]
