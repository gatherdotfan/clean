#!/bin/sh
# `leansol snapshot --replace` of a full snapshot over a store: the new snapshot is loaded beside the store
# and takes its place only once it is verified. One that does not check out (another hash expected, an
# archive cut short) leaves the store as it was: its state.json, its shards, manifest and status cache, the
# same bytes, and nothing of the attempt beside them. One that does check out replaces it.
#
#   tests/snapshot_replace_rejected.sh      (needs build/leansol)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/tests/replace-rejected-$$
OLD=tests/snapshots/snapshot-444-CFJEVKJdfZAFvBh57ZeCE3KD8LvuWbL753ScyFwGvvio.tar.zst
NEW=tests/snapshots/snapshot-4632-of6khBic5GiFpTy8eZbpnUncZF4CQGfYsR9B7GUFVxA.tar.zst
mkdir -p $W
pass=0
fail=0
ok() { echo "ok    $1"; pass=$((pass + 1)); }
bad() { echo "FAIL  $1"; fail=$((fail + 1)); }
field() { grep -oE "\"$2\": \"?[0-9A-Za-z]+" "$1/state.json" | sed -E 's/.*: "?//'; }
# the store's files and their bytes
digest() { (cd "$1" && for f in *; do [ -f "$f" ] && echo "$f $(cksum < "$f")"; [ -d "$f" ] && echo "$f/"; done); }

$B snapshot --help > "$W/help.txt" || exit 1
sed -n '/^    --replace/,/^    --peek/p' "$W/help.txt" > "$W/replace-help.txt"
if grep -q 'beside the existing store' "$W/replace-help.txt" && grep -q 'room for both' "$W/replace-help.txt"; then
  ok "replacement help explains staging and the space it requires"
else
  bad "replacement help omits staging beside the existing store or the space needed for both"
  cat "$W/replace-help.txt"
fi

for mode in "" --one-process; do
  s=$W/store$mode
  $B snapshot --file $OLD --accounts $s --workers 2 --nodes 127.0.0.1:9 > $W/load.txt 2>&1 ||
    { bad "load slot 444"; tail -3 $W/load.txt; continue; }
  digest $s > $W/before.txt
  $B snapshot $mode --file $NEW --accounts $s --workers 2 --replace --expect 11111111111111111111111111111111 \
    --nodes 127.0.0.1:9 > $W/out.txt 2>&1
  code=$?
  [ $code -ne 0 ] && grep -q "INVALID: this is not the snapshot expected" $W/out.txt &&
    ok "slot 4632 with another hash expected: refused${mode:+ ($mode)}" ||
    { bad "slot 4632 with another hash expected: not refused${mode:+ ($mode)} (exit $code)"; tail -3 $W/out.txt; }
  digest $s > $W/after.txt
  cmp -s $W/before.txt $W/after.txt && ok "  the store of slot 444 as it was" ||
    { bad "  the store of slot 444 not as it was:"; diff $W/before.txt $W/after.txt | head -5; }
  head -c 20000 $NEW > $W/snapshot-4632-of6khBic5GiFpTy8eZbpnUncZF4CQGfYsR9B7GUFVxA.tar.zst
  $B snapshot $mode --file $W/snapshot-4632-of6khBic5GiFpTy8eZbpnUncZF4CQGfYsR9B7GUFVxA.tar.zst --accounts $s \
    --workers 2 --replace --nodes 127.0.0.1:9 > $W/out.txt 2>&1
  code=$?
  [ $code -ne 0 ] && grep -q "FAILED: the archive ends early" $W/out.txt &&
    ok "slot 4632 cut short: refused${mode:+ ($mode)}" ||
    { bad "slot 4632 cut short: not refused${mode:+ ($mode)} (exit $code)"; tail -3 $W/out.txt; }
  digest $s > $W/after.txt
  cmp -s $W/before.txt $W/after.txt && ok "  the store of slot 444 as it was" ||
    { bad "  the store of slot 444 not as it was:"; diff $W/before.txt $W/after.txt | head -5; }
  $B snapshot $mode --file $NEW --accounts $s --workers 2 --replace --nodes 127.0.0.1:9 > $W/out.txt 2>&1 &&
    [ "$(field $s slot)" = 4632 ] && ok "slot 4632 as it is: the store replaced${mode:+ ($mode)}" ||
    { bad "slot 4632 as it is: the store not replaced${mode:+ ($mode)}"; tail -3 $W/out.txt; }
  [ "$(digest $s | grep -c /)" = 0 ] && ok "  nothing left beside it" || { bad "  something left beside it:"; digest $s | grep /; }
done

echo "snapshot_replace_rejected: $pass passed, $fail failed"
[ $fail -eq 0 ]
