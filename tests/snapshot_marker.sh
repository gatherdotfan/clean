#!/bin/sh
# A full snapshot is loaded over a store only with --replace. A store is known by its state.json: one that
# is there but empty, or that cannot be read, is a store's all the same (its shards, manifest and status
# cache are there), and a load without --replace must not overwrite it.
#
#   tests/snapshot_marker.sh      (needs build/leansol)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/tests/marker-$$
OLD=tests/snapshots/snapshot-444-CFJEVKJdfZAFvBh57ZeCE3KD8LvuWbL753ScyFwGvvio.tar.zst
NEW=tests/snapshots/snapshot-4632-of6khBic5GiFpTy8eZbpnUncZF4CQGfYsR9B7GUFVxA.tar.zst
mkdir -p $W
pass=0
fail=0
ok() { echo "ok    $1"; pass=$((pass + 1)); }
bad() { echo "FAIL  $1"; fail=$((fail + 1)); }

for how in empty directory; do
  s=$W/store-$how
  $B snapshot --file $OLD --accounts $s --workers 2 --nodes 127.0.0.1:9 > $W/load.txt 2>&1 ||
    { bad "load slot 444"; tail -3 $W/load.txt; continue; }
  # state.json emptied, or a directory in its place (opened, but not to be read)
  mv $s/state.json $W/state-$how.json
  if [ $how = empty ]; then : > $s/state.json; else mkdir $s/state.json; fi
  cp $s/manifest.bin $W/manifest-$how.bin
  $B snapshot --file $NEW --accounts $s --workers 2 --nodes 127.0.0.1:9 > $W/out.txt 2>&1
  code=$?
  [ $code -ne 0 ] && grep -q "already holds a store (its state.json is empty or cannot be read); pass --replace" $W/out.txt &&
    ok "state.json $how: loading slot 4632 without --replace is refused" ||
    { bad "state.json $how: loading slot 4632 without --replace is not refused (exit $code)"; tail -3 $W/out.txt; }
  cmp -s $s/manifest.bin $W/manifest-$how.bin && ok "  the store's manifest as it was" || bad "  the store's manifest overwritten"
done

echo "snapshot_marker: $pass passed, $fail failed"
[ $fail -eq 0 ]
