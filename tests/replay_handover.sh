#!/bin/sh
# Fast leader handover is off (as on every cluster so far): replay of tests/snapshots/snapshot-444 executes 445,
# 446 and 447, and stops at 448, which switches parents with an UpdateParent marker (from another block of 447
# to 447 itself, so that replay comes to it; Agave marks such a block dead: SpuriousUpdateParent). Blocks from
# tests/transfers/handover.lean; with the feature on, see
# tests/flh.lean and the local cluster (deploy/local/cluster.sh, FLH=1).
#
#   tests/replay_handover.sh      (needs build/leanc and build/leansol)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
mkdir -p build/tests
W=$(mktemp -d build/tests/replay-handover.XXXXXX)
fail=0
pass=0
check() {
  name=$1; shift
  if "$@"; then pass=$((pass + 1)); else echo "FAIL  $name"; fail=$((fail + 1)); fi
}
if ! build/leanc -I rt -I lib -o $W/gen tests/transfers/handover.lean 2> $W/gen.err; then
  echo "FAIL  the blocks could not be made"; cat $W/gen.err; exit 1
fi
$B snapshot --file tests/snapshots/snapshot-444-*.tar.zst --accounts $W/store --one-process --workers 1 \
  --nodes 127.0.0.1:9 > $W/load.out 2>&1 || { echo "FAIL  the snapshot does not load"; cat $W/load.out; exit 1; }
mkdir $W/blocks
$W/gen $W/store $W/blocks > $W/gen.out || { echo "FAIL  the blocks could not be made"; cat $W/gen.out; exit 1; }
timeout 300 $B replay --state $W/store --blocks $W/blocks --count 4 --signatures 0 > $W/replay.out 2>&1
hashes=$(grep -c '^  bank hash' $W/replay.out)
check "445 to 447 are executed ($hashes bank hashes)" [ "$hashes" = 3 ]
check "448 is not, for its UpdateParent marker" grep -q 'SpuriousUpdateParent' $W/replay.out
echo "replay_handover: $pass passed, $fail failed"
[ "$fail" = 0 ] && rm -rf "$W"
[ "$fail" = 0 ] || { cat $W/gen.out; tail -20 $W/replay.out; }
[ "$fail" = 0 ]
