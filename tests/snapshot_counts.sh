#!/bin/sh
# An incremental snapshot adds what it changed to the counts the store's state.json holds. The count of
# accounts holding lamports is vouched for by nothing in the snapshot: one that cannot be, more than the
# store has addresses, must not be certified and passed on to the new state.json. The update is refused,
# and the store put back.
#
#   tests/snapshot_counts.sh      (needs build/leansol)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
A=tests/snapshots/incremental
W=build/tests/counts-$$
FULL=$A/snapshot-520-85ZeUv724kuiJ2fWVh3fJD7a6i9W558f31EMNLXsZTX4.tar.zst
I736=$A/incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst
mkdir -p $W
pass=0
fail=0
ok() { echo "ok    $1"; pass=$((pass + 1)); }
bad() { echo "FAIL  $1"; fail=$((fail + 1)); }
field() { grep -oE "\"$2\": \"?[0-9A-Za-z]+" "$1/state.json" | sed -E 's/.*: "?//'; }

for mode in "" --one-process; do
  s=$W/store$mode
  $B snapshot --file $FULL --accounts $s --workers 4 --nodes 127.0.0.1:9 > $W/load.txt 2>&1 ||
    { bad "full snapshot of slot 520"; tail -3 $W/load.txt; continue; }
  # (the store holds 290 of them; it is said to hold 999,999)
  sed -E 's/"accounts": [0-9]+/"accounts": 999999/' $s/state.json > $W/state.json && cp $W/state.json $s/state.json
  $B snapshot $mode --incremental-file $I736 --accounts $s --nodes 127.0.0.1:9 > $W/out.txt 2>&1
  code=$?
  if [ $code -ne 0 ] && grep -q "INVALID: .*state.json counts more accounts holding lamports than the store has addresses" $W/out.txt; then
    ok "999,999 accounts holding lamports, in a store of fewer addresses: refused${mode:+ ($mode)}"
  else
    bad "999,999 accounts holding lamports, in a store of fewer addresses: not refused${mode:+ ($mode)} (exit $code, accounts $(field $s accounts))"
    tail -3 $W/out.txt
  fi
  cmp -s $s/state.json $W/state.json && ok "  state.json as it was" || bad "  state.json not as it was"
done

echo "snapshot_counts: $pass passed, $fail failed"
[ $fail -eq 0 ]
