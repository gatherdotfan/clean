#!/bin/sh
# An incremental snapshot applied to a store starts its processes first: a pipe to one of them that cannot
# be had (here, with too few file descriptors allowed) stops the update before it has changed anything, and
# the store must still be one, its state.json as it was.
#
#   tests/snapshot_no_pipe.sh      (needs build/leansol)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
A=tests/snapshots/incremental
W=build/tests/no-pipe
FULL=$A/snapshot-520-85ZeUv724kuiJ2fWVh3fJD7a6i9W558f31EMNLXsZTX4.tar.zst
I736=$A/incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst
mkdir -p $W
pass=0
fail=0
ok() { echo "ok    $1"; pass=$((pass + 1)); }
bad() { echo "FAIL  $1"; fail=$((fail + 1)); }

$B snapshot --file $FULL --accounts $W/store --workers 4 --replace --nodes 127.0.0.1:9 > $W/load.txt 2>&1 &&
  ok "full snapshot of slot 520, in 4 shards" || { bad "full snapshot of slot 520"; tail -3 $W/load.txt; }
cp $W/store/state.json $W/state.before
for mode in "" --one-process; do
  # (descriptors 0 to 7: the archive takes one, and the pipes to the 4 workers need 8)
  (ulimit -n 8; exec $B snapshot $mode --incremental-file $I736 --accounts $W/store --nodes 127.0.0.1:9) > $W/out.txt 2>&1
  code=$?
  [ $code -ne 0 ] && ok "with 8 descriptors the update fails${mode:+ ($mode)}" ||
    bad "with 8 descriptors the update does not fail${mode:+ ($mode)}"
  cmp -s $W/store/state.json $W/state.before && ok "  state.json as it was" ||
    { bad "  state.json is not as it was"; tail -3 $W/out.txt; cp $W/state.before $W/store/state.json; }
done
$B snapshot --incremental-file $I736 --accounts $W/store --nodes 127.0.0.1:9 > $W/out.txt 2>&1 &&
  grep -q "^result       applied, verified" $W/out.txt && ok "then, with descriptors enough, it applies" ||
  { bad "then, with descriptors enough, it does not apply"; tail -3 $W/out.txt; }

echo "snapshot_no_pipe: $pass passed, $fail failed"
[ $fail -eq 0 ]
