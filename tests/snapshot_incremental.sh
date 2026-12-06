#!/bin/sh
# `leansol snapshot --incremental-file`, on snapshots Agave 4.3.2 wrote (deploy/local/cluster.sh with
# INCREMENTAL=50 FULL_EVERY=500): a full snapshot of slot 520, incrementals on it of slots 736 and 956, and
# one of slot 1110 built on the full snapshot of slot 1056. Between 520 and 736 an account was emptied
# (closed), one created and one changed. Agave froze slot 736 with bank hash 9gXVgcLL…aCQtw and slot 956
# with 5n5C2Rpw…6wrBqV (its log).
#
#   tests/snapshot_incremental.sh                 (needs build/leansol: make build/leansol)
#   tests/snapshot_incremental.sh --one-process   the same, with the archive unpacked in the process that
#                                                 reads the tar (make snapshot-test runs it both ways)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
A=tests/snapshots/incremental
W=build/tests/incremental${1:-}
# (every load and update below is given the option, if any)
O=${1:-}
FULL=$A/snapshot-520-85ZeUv724kuiJ2fWVh3fJD7a6i9W558f31EMNLXsZTX4.tar.zst
I736=$A/incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst
I956=$A/incremental-snapshot-520-956-suncZf88F2irzKwHEfphuJELrre4xw6qHZbyDdsJbpe.tar.zst
I1110=$A/incremental-snapshot-1056-1110-5za666tWH8jjpz3e6s8EmmdgH7N4NuPTbnDWc4fn8f2m.tar.zst
mkdir -p $W
pass=0
fail=0
# check NAME WANT_EXIT PATTERN CMD...: runs CMD, which must exit WANT_EXIT and print a line matching PATTERN
check() {
  name=$1; want=$2; pattern=$3; shift 3
  "$@" > $W/out.txt 2>&1
  code=$?
  if [ $code -eq "$want" ] && grep -qE -- "$pattern" $W/out.txt; then
    echo "ok    $name"; pass=$((pass + 1))
  else
    echo "FAIL  $name (exit $code, wanted $want and /$pattern/)"; tail -5 $W/out.txt; fail=$((fail + 1))
  fi
}
same() {  # same NAME A B: two files must be the same
  if cmp -s "$2" "$3"; then echo "ok    $1"; pass=$((pass + 1)); else echo "FAIL  $1"; fail=$((fail + 1)); fi
}
field() { grep -oE "\"$2\": \"?[0-9A-Za-z]+" "$1/state.json" | sed -E 's/.*: "?//'; }
sizes() { for f in "$1"/accounts-*.bin "$1"/index-*.bin "$1"/manifest.bin "$1"/status_cache.bin; do wc -c < "$f"; done; }

check "full snapshot of slot 520" 0 "^result       verified" $B snapshot $O --file $FULL --accounts $W/a --workers 4 --replace
check "incremental of slot 736 on it" 0 "^result       applied, verified" $B snapshot $O --incremental-file $I736 --accounts $W/a
[ "$(field $W/a bankHash)" = 9gXVgcLL1egy1nHvV8zGAsQWZFV3zLAHFEeRPBZaCQtw ] && [ "$(field $W/a slot)" = 736 ] &&
  [ "$(field $W/a fullSlot)" = 520 ] && [ "$(field $W/a accounts)" = 291 ] && { echo "ok    the store is Agave's bank of slot 736"; pass=$((pass + 1)); } ||
  { echo "FAIL  state.json after 736"; cat $W/a/state.json; fail=$((fail + 1)); }
check "the emptied account" 0 "^lamports     0 " $B account Nr6b7owR73NYLkLxSq1t5XmT6YLdj51HfG8G9R29dbx --accounts $W/a
check "the created account" 0 "^lamports     5000000000 " $B account rknLaRMqG4QVtjnrC1Zj1X8xSTPNGdC3rSeeKCLgR1p --accounts $W/a
check "then the incremental of slot 956" 0 "^result       applied, verified" $B snapshot $O --incremental-file $I956 --accounts $W/a
check "full snapshot again" 0 "^result       verified" $B snapshot $O --file $FULL --accounts $W/b --workers 3 --replace
check "and 956 straight on it" 0 "^result       applied, verified" $B snapshot $O --incremental-file $I956 --accounts $W/b
[ "$(field $W/a hash)" = "$(field $W/b hash)" ] && [ "$(field $W/a bankHash)" = 5n5C2RpwAEoStCezQkhfd5zM9bDYG5FGsbtCZx6wrBqV ] &&
  [ "$(field $W/b bankHash)" = 5n5C2RpwAEoStCezQkhfd5zM9bDYG5FGsbtCZx6wrBqV ] && { echo "ok    520+736+956 = 520+956 = Agave's bank of slot 956"; pass=$((pass + 1)); } ||
  { echo "FAIL  stacked and direct differ"; fail=$((fail + 1)); }

check "built on another full snapshot: refused" 1 "is built on the full snapshot of slot 1056" $B snapshot $O --incremental-file $I1110 --accounts $W/b
check "older than the store: refused" 1 "is at slot 956 already" $B snapshot $O --incremental-file $I736 --accounts $W/b
check "an incremental given as a full snapshot: refused" 1 "is an incremental snapshot" $B snapshot $O --file $I736 --accounts $W/c --workers 2
check "no store: refused" 1 "holds no store" $B snapshot $O --incremental-file $I736 --accounts $W/none

# what does not check out is put back: state.json, the shards, the manifest and status cache as they were
check "full snapshot for the failures" 0 "^result       verified" $B snapshot $O --file $FULL --accounts $W/c --workers 4 --replace
cp $W/c/state.json $W/state.before; sizes $W/c > $W/sizes.before
cp $W/c/manifest.bin $W/manifest.before
cp $I1110 $W/incremental-snapshot-520-1110-5za666tWH8jjpz3e6s8EmmdgH7N4NuPTbnDWc4fn8f2m.tar.zst
check "another base's accounts, named as if on 520: invalid, put back" 1 "is back as it was" \
  $B snapshot $O --incremental-file $W/incremental-snapshot-520-1110-5za666tWH8jjpz3e6s8EmmdgH7N4NuPTbnDWc4fn8f2m.tar.zst --accounts $W/c
grep -q "INVALID: the accounts are not the ones the manifest describes" $W/out.txt || { echo "FAIL  not the lattice hash"; fail=$((fail + 1)); }
same "  state.json as it was" $W/c/state.json $W/state.before
sizes $W/c > $W/sizes.after; same "  shards, manifest and status cache the sizes they were" $W/sizes.after $W/sizes.before
same "  manifest.bin as it was" $W/c/manifest.bin $W/manifest.before
head -c 20000 $I736 > $W/incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst
check "cut short: put back" 1 "is back as it was" \
  $B snapshot $O --incremental-file $W/incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst --accounts $W/c
same "  state.json as it was" $W/c/state.json $W/state.before
# Not valid Zstandard after its first block: the second block's header (at byte 16551: 65 30 02, the last block,
# compressed) made one of the reserved kind (67). Unpacked in a process of its own, it is that process which
# finds it: the update is put back all the same.
cp $I736 $W/incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst
printf 'g' | dd of=$W/incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst bs=1 seek=16551 conv=notrunc 2>/dev/null
check "damaged: put back" 1 "is back as it was" \
  $B snapshot $O --incremental-file $W/incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst --accounts $W/c
grep -q "FAILED: not a valid Zstandard stream: invalid block header" $W/out.txt || { echo "FAIL  not the Zstandard error"; tail -3 $W/out.txt; fail=$((fail + 1)); }
same "  state.json as it was" $W/c/state.json $W/state.before
sizes $W/c > $W/sizes.after; same "  shards, manifest and status cache the sizes they were" $W/sizes.after $W/sizes.before
# 64 bytes at byte 3000 overwritten. They fall in a block stored raw, so the archive still unpacks: what
# changes is the manifest's blockhash queue (its byte 2572 on). The accounts are untouched, so the lattice
# hash and the archive's name still check out; the manifest's own checks must find it.
cp $I736 $W/incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst
printf 'not Zstandard at all, not Zstandard at all, not Zstandard at all' |
  dd of=$W/incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst bs=1 seek=3000 conv=notrunc 2>/dev/null
check "manifest damaged: invalid, put back" 1 "is back as it was" \
  $B snapshot $O --incremental-file $W/incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst --accounts $W/c
grep -q "INVALID: the blockhash queue" $W/out.txt || { echo "FAIL  not the blockhash queue"; tail -3 $W/out.txt; fail=$((fail + 1)); }
same "  state.json as it was" $W/c/state.json $W/state.before
sizes $W/c > $W/sizes.after; same "  shards, manifest and status cache the sizes they were" $W/sizes.after $W/sizes.before
same "  manifest.bin as it was" $W/c/manifest.bin $W/manifest.before
check "another hash expected: put back" 1 "is back as it was" $B snapshot $O --incremental-file $I736 --accounts $W/c --expect 11111111111111111111111111111111
same "  state.json as it was" $W/c/state.json $W/state.before
mkdir -p $W/c/live && echo saved > $W/c/live/bank.bin
check "a run's saved state in live/: refused" 1 "move .*live aside" $B snapshot $O --incremental-file $I736 --accounts $W/c
mv $W/c/live $W/c-live.$$
check "the right one, after all that" 0 "^result       applied, verified" $B snapshot $O --incremental-file $I736 --accounts $W/c
check "--peek" 0 "= the hash the snapshot is named after" $B snapshot $O --incremental-file $I956 --peek

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
