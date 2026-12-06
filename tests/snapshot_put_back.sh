#!/bin/sh
# An incremental snapshot that fails puts the store back, each shard's log cut back to its old length. A log
# that cannot be cut back leaves the store other than it was: it must not be said to be back, nor its
# state.json written back as if it were. Here the log of shard 2 is a directory, which no update can write
# to and nothing can cut.
#
#   tests/snapshot_put_back.sh      (needs build/leansol)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
A=tests/snapshots/incremental
W=build/tests/put-back-$$
FULL=$A/snapshot-520-85ZeUv724kuiJ2fWVh3fJD7a6i9W558f31EMNLXsZTX4.tar.zst
I736=$A/incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst
mkdir -p $W
pass=0
fail=0
ok() { echo "ok    $1"; pass=$((pass + 1)); }
bad() { echo "FAIL  $1"; fail=$((fail + 1)); }

for mode in "" --one-process; do
  s=$W/store$mode
  $B snapshot --file $FULL --accounts $s --workers 4 --nodes 127.0.0.1:9 > $W/load.txt 2>&1 ||
    { bad "full snapshot of slot 520"; tail -3 $W/load.txt; continue; }
  # A worker cannot append to a read-only log. Its original bytes need no truncation.
  if [ "$(id -u)" -ne 0 ]; then
    r=$W/read-only$mode
    cp -R "$s" "$r" || exit 1
    chmod 444 "$r/accounts-02.bin" || exit 1
    $B snapshot $mode --incremental-file "$I736" --accounts "$r" --nodes 127.0.0.1:9 > "$W/readonly.txt" 2>&1
    code=$?
    if [ "$code" -eq 1 ] && grep -q 'is back as it was' "$W/readonly.txt" &&
       cmp -s "$s/state.json" "$r/state.json" && cmp -s "$s/accounts-02.bin" "$r/accounts-02.bin"; then
      ok "the unchanged read-only log and the original state are preserved${mode:+ ($mode)}"
    else
      bad "rollback of an unchanged read-only log: exit $code, expected 1 and the original store"
      tail -3 "$W/readonly.txt"
    fi
  else
    echo "skip  root can write the read-only log${mode:+ ($mode)}"
  fi
  mv $s/accounts-02.bin $W/accounts-02$mode.bin
  mkdir $s/accounts-02.bin
  $B snapshot $mode --incremental-file $I736 --accounts $s --nodes 127.0.0.1:9 > $W/out.txt 2>&1
  code=$?
  [ $code -ne 0 ] && ok "the update fails${mode:+ ($mode)}" || bad "the update does not fail${mode:+ ($mode)}"
  if grep -q "is back as it was" $W/out.txt; then
    bad "  the store is said to be back as it was, with the log of shard 2 not cut back"
  else
    ok "  the store is not said to be back as it was"
  fi
  grep -q "cannot cut the log of shard 2 back: load the full snapshot again" $W/out.txt &&
    ok "  it says which log it could not cut back" || { bad "  it does not say which log it could not cut back"; tail -3 $W/out.txt; }
  [ ! -f $s/state.json ] && ok "  no state.json: no store" || bad "  state.json written back"
done

echo "snapshot_put_back: $pass passed, $fail failed"
[ $fail -eq 0 ]
