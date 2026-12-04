#!/bin/sh
# `leansol snapshot --replace` of a full snapshot over a store a `replay --live` run has saved its state in
# (STORE/live): the saved state is built on the old snapshot, so the new store must not go on from it. Either
# the replacement is refused, leaving the store as it was, or a replay afterwards starts from the new
# snapshot's slot and bank hash; never the old ones while state.json names the new slot.
#
#   tests/snapshot_replace.sh      (needs build/leansol)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/tests/replace-$$
OLD=tests/snapshots/snapshot-444-CFJEVKJdfZAFvBh57ZeCE3KD8LvuWbL753ScyFwGvvio.tar.zst
NEW=tests/snapshots/snapshot-4632-of6khBic5GiFpTy8eZbpnUncZF4CQGfYsR9B7GUFVxA.tar.zst
mkdir -p $W/blocks
pass=0
fail=0
ok() { echo "ok    $1"; pass=$((pass + 1)); }
bad() { echo "FAIL  $1"; fail=$((fail + 1)); }
field() { grep -oE "\"$2\": \"?[0-9A-Za-z]+" "$1/state.json" | sed -E 's/.*: "?//'; }
# (--until 1 is below either snapshot's slot: the run checkpoints where it starts, without a block)
checkpoint() { $B replay --state $W/store --blocks $W/blocks --live --fetchers 0 --until 1 --node 127.0.0.1:9 > $W/$1.txt 2>&1; }

$B snapshot --file $OLD --accounts $W/store --workers 1 --nodes 127.0.0.1:9 > $W/load.txt 2>&1 &&
  ok "load slot 444" || bad "load slot 444"
checkpoint first && grep -q "^state        saved at slot 444" $W/first.txt && [ -f $W/store/live/bank.bin ] &&
  ok "replay --live saves its state at slot 444" || { bad "replay --live saves its state at slot 444"; tail -3 $W/first.txt; }

$B snapshot --file $NEW --accounts $W/store --workers 1 --nodes 127.0.0.1:9 --replace > $W/replace.txt 2>&1
code=$?
if [ $code -ne 0 ]; then
  # refused: the store must be the one it was
  [ "$(field $W/store slot)" = 444 ] && [ -f $W/store/live/bank.bin ] &&
    ok "replacing it is refused, the store left at slot 444" || bad "refused, but the store was changed"
  # and with the saved state moved aside for the replacement and put back, replay refuses it
  mv $W/store/live $W/live-aside
  $B snapshot --file $NEW --accounts $W/store --workers 1 --nodes 127.0.0.1:9 --replace > $W/replace2.txt 2>&1 &&
    [ "$(field $W/store slot)" = 4632 ] && ok "with live/ moved aside it is replaced with slot 4632" ||
    { bad "with live/ moved aside it is replaced with slot 4632"; tail -3 $W/replace2.txt; }
  mv $W/live-aside $W/store/live
  if checkpoint third; then
    bad "replay goes on from the state saved on the old snapshot:"
    grep -E "^state" $W/third.txt
  elif grep -q "before the snapshot of slot 4632" $W/third.txt; then
    ok "replay refuses the state saved on the old snapshot"
  else
    bad "replay fails, but not for the state saved on the old snapshot:"
    tail -3 $W/third.txt
  fi
else
  newHash=$(field $W/store bankHash)
  [ "$(field $W/store slot)" = 4632 ] && ok "replaced with slot 4632" || bad "replaced, but state.json is not of slot 4632"
  checkpoint second
  code=$?
  if [ $code -ne 0 ]; then
    ok "replay refuses the state saved on the old snapshot (exit $code)"
  elif grep -q "^state        slot 4632, bank hash $newHash" $W/second.txt &&
       ! grep -q "slot 444" $W/second.txt; then
    ok "replay starts from slot 4632, bank hash $newHash"
  else
    bad "replay after the replacement goes on from the old snapshot's saved state:"
    grep -E "^state|processed-" $W/second.txt
  fi
fi

echo "snapshot_replace: $pass passed, $fail failed"
[ $fail -eq 0 ]
