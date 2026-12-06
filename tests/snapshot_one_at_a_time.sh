#!/bin/sh
# One load or update of a store at a time. Two incremental snapshots applied to one store at once would each
# go on from the store as it was when it started (its state.json, the lengths of its logs), while the other
# changes it; one that then fails puts back a store that is no longer there, over the other's. The second
# must be refused while the first is under way, and the first must go through.
#
# The first is held up while it reads the store's manifest: manifest.bin is a pipe here, which gives it the
# first 1,000 bytes, and the rest only once the second has been tried (with the manifest back in place).
#
#   tests/snapshot_one_at_a_time.sh      (needs build/leansol)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
A=tests/snapshots/incremental
W=build/tests/one-at-a-time-$$
FULL=$A/snapshot-520-85ZeUv724kuiJ2fWVh3fJD7a6i9W558f31EMNLXsZTX4.tar.zst
I736=$A/incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst
I956=$A/incremental-snapshot-520-956-suncZf88F2irzKwHEfphuJELrre4xw6qHZbyDdsJbpe.tar.zst
mkdir -p $W
pass=0
fail=0
ok() { echo "ok    $1"; pass=$((pass + 1)); }
bad() { echo "FAIL  $1"; fail=$((fail + 1)); }
field() { grep -oE "\"$2\": \"?[0-9A-Za-z]+" "$1/state.json" | sed -E 's/.*: "?//'; }
s=$W/store

# An ordinary file cannot be opened as a store directory (ENOTDIR).
: > "$W/not-a-directory"
$B snapshot --incremental-file "$I736" --accounts "$W/not-a-directory" --nodes 127.0.0.1:9 > "$W/open.txt" 2>&1
code=$?
if [ "$code" -ne 0 ] && grep -Fq "cannot open $W/not-a-directory to lock the store (errno 20)" "$W/open.txt"; then
  ok "a failed directory open is reported before reading the store"
else
  bad "continued past a failed store-directory open (exit $code)"
  tail -2 "$W/open.txt"
fi
$B snapshot --incremental-file "$I736" --accounts "$W/missing" --nodes 127.0.0.1:9 > "$W/missing.txt" 2>&1
code=$?
[ "$code" -ne 0 ] && grep -Fq "$W/missing holds no store" "$W/missing.txt" &&
  ok "a missing directory still reports the missing full store" || bad "missing-directory diagnostic changed"

$B snapshot --file $FULL --accounts $s --workers 4 --nodes 127.0.0.1:9 > $W/load.txt 2>&1 &&
  ok "full snapshot of slot 520" || { bad "full snapshot of slot 520"; tail -3 $W/load.txt; }
mv $s/manifest.bin $W/manifest-520.bin
mkfifo $s/manifest.bin
# the first update, and what it reads of the manifest: 1,000 bytes, then the rest once the second is done
$B snapshot --incremental-file $I736 --accounts $s --nodes 127.0.0.1:9 > $W/first.txt 2>&1 &
first=$!
{
  head -c 1000 $W/manifest-520.bin
  : > $W/half
  i=0
  while [ ! -f $W/second-done ] && [ $i -lt 600 ]; do sleep 0.1; i=$((i + 1)); done
  tail -c +1001 $W/manifest-520.bin
} > $s/manifest.bin &
writer=$!
i=0
while [ ! -f $W/half ] && [ $i -lt 300 ]; do sleep 0.1; i=$((i + 1)); done
if [ -f $W/half ]; then
  # the manifest back in place for the second (the first goes on reading the pipe it opened)
  cp $W/manifest-520.bin $W/manifest-copy.bin && mv $W/manifest-copy.bin $s/manifest.bin
  $B snapshot --incremental-file $I736 --accounts $s --nodes 127.0.0.1:9 > $W/second.txt 2>&1
  code=$?
  : > $W/second-done
  [ $code -ne 0 ] && grep -q "another leansol snapshot is loading or updating the store" $W/second.txt &&
    ok "a second update while the first is under way: refused" ||
    { bad "a second update while the first is under way: not refused (exit $code)"; tail -2 $W/second.txt; }
else
  bad "the first update did not start reading the manifest"
  kill $writer 2> /dev/null
fi
wait $writer
wait $first
code=$?
[ $code -eq 0 ] && grep -q "^result       applied, verified" $W/first.txt && ok "the first goes through" ||
  { bad "the first does not go through (exit $code)"; tail -2 $W/first.txt; }
[ "$(field $s slot)" = 736 ] && [ "$(field $s bankHash)" = 9gXVgcLL1egy1nHvV8zGAsQWZFV3zLAHFEeRPBZaCQtw ] &&
  ok "the store is Agave's bank of slot 736" || bad "the store is not Agave's bank of slot 736 (slot $(field $s slot))"
$B snapshot --incremental-file $I956 --accounts $s --nodes 127.0.0.1:9 > $W/third.txt 2>&1 &&
  grep -q "^result       applied, verified" $W/third.txt && ok "and the incremental of slot 956 applies to it" ||
  { bad "the incremental of slot 956 does not apply to it"; tail -2 $W/third.txt; }

echo "snapshot_one_at_a_time: $pass passed, $fail failed"
[ $fail -eq 0 ]
