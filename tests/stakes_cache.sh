#!/bin/sh
# `leansol replay --stakes-cache` keeps what an epoch's turn reads of the stake and vote accounts in memory
# (`StakesCache`), read at the start and changed as blocks are made final, and must replay to the same bank hashes
# and the same turn as without it, the turn then reading none of those accounts from the store.
#
# On top of tests/snapshots/snapshot-444 (epoch 3, slots 224 to 479), BLOCKS blocks made by
# tests/transfers/stakes.lean: in the first eight, a vote account made, its commission lowered and lamports withdrawn
# from it, lamports sent to the store's validator and to both its stake accounts (its store has no stake program:
# tests/stakes_cache.lean changes stake accounts every other way); then transfers, across the turn of epoch 4
# (slot 480) and its payout (481). Replayed:
#  - without the cache (the turn reads the accounts, as by default), with it, and with it in 3 processes
#    (`--reward-workers 3`): every block executed with no transaction failing, the same bank hashes, the same turn
#    (its line), and with the cache none read (`timing:` line: "0 read" for both);
#  - with the cache, saved in the middle of the epoch (block 20) and at the turn (block 36, before its payout),
#    and each restarted from its save (`--resume`, the cache made anew from the state saved): the blocks after
#    it executed to the same bank hashes as the run through all of them.
#
#   tests/stakes_cache.sh      (needs build/leanc, build/leansol and python3)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
mkdir -p build/tests
W=$(mktemp -d build/tests/stakes-cache.XXXXXX)
BLOCKS=40
fail=0
pass=0
if ! build/leanc -I rt -I lib -o $W/gen tests/transfers/stakes.lean 2> $W/gen.err; then
  echo "FAIL  the blocks could not be made"; cat $W/gen.err; exit 1
fi
$B snapshot --file tests/snapshots/snapshot-444-*.tar.zst --accounts $W/store --one-process --workers 1 \
  --nodes 127.0.0.1:9 > $W/load.out 2>&1 || { echo "FAIL  the snapshot does not load"; cat $W/load.out; exit 1; }
mkdir $W/blocks
$W/gen $W/store $W/blocks $BLOCKS > $W/gen.out || { echo "FAIL  the blocks could not be made"; cat $W/gen.out; exit 1; }

check() {
  name=$1; shift
  if "$@"; then pass=$((pass + 1)); echo "ok    $name"; else echo "FAIL  $name"; fail=$((fail + 1)); fi
}
hashes() { grep '^  bank hash' "$1"; }
executed() { grep -cE '^slot [0-9]+: [0-9]+ transactions \(0 failed\)' "$1"; }
turnLine() { grep -E '^epoch [0-9]+: [0-9]+ stake accounts' "$1"; }

for mode in off on on3; do
  case $mode in
    off) flags= ;;
    on) flags="--stakes-cache" ;;
    on3) flags="--stakes-cache --reward-workers 3" ;;
  esac
  rm -rf $W/store/replay
  timeout 600 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --signatures 0 --timing $flags > $W/$mode.out 2>&1
  check "$mode: $BLOCKS blocks executed, no transaction failing ($(executed $W/$mode.out))" [ "$(executed $W/$mode.out)" = $BLOCKS ]
done
check "off: epoch 4 turned: $(turnLine $W/off.out)" [ -n "$(turnLine $W/off.out)" ]
check "on: the cache was made: $(grep '^stakes cache' $W/on.out)" [ -n "$(grep '^stakes cache' $W/on.out)" ]
for mode in on on3; do
  check "$mode: the bank hashes are those without the cache" [ -n "$(hashes $W/off.out)" -a "$(hashes $W/$mode.out)" = "$(hashes $W/off.out)" ]
  check "$mode: the same turn" [ "$(turnLine $W/$mode.out)" = "$(turnLine $W/off.out)" ]
  line=$(grep -E '^timing: slot [0-9]+: epoch turn' $W/$mode.out | grep -o 'stakes cache: .*')
  check "$mode: the turn read none from the store ($line)" sh -c "echo '$line' | grep -qE 'stakes cache: [1-9][0-9]* stake accounts from it, [0-9]+ from blocks not yet final, 0 read; validators [1-9][0-9]*, [0-9]+, 0 read'"
done

# ---- restarts from saves made with the cache: in the middle of the epoch, and at the turn, before its payout
for saved in 20 36; do
  rm -rf $W/store/replay $W/store/live
  timeout 600 $B replay --state $W/store --blocks $W/blocks --count $saved --save-every $saved --signatures 0 --stakes-cache > $W/save-$saved.out 2>&1
  mkdir $W/store/live
  cp $W/store/replay/* $W/store/live/
  rm -rf $W/store/replay
  timeout 600 $B replay --state $W/store --blocks $W/blocks --resume --count $((BLOCKS - saved)) --signatures 0 --timing --stakes-cache > $W/resumed-$saved.out 2>&1
  after=$(hashes $W/off.out | tail -n $((BLOCKS - saved)))
  check "saved at block $saved, restarted: the next $((BLOCKS - saved)) blocks to the same bank hashes" \
    [ -n "$after" -a "$(hashes $W/resumed-$saved.out)" = "$after" ]
done
check "restarted mid-epoch: the same turn" [ "$(turnLine $W/resumed-20.out)" = "$(turnLine $W/off.out)" ]

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
