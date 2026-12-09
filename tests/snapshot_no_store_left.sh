#!/bin/sh
# An incremental snapshot that fails exits with status 1 when it has put the store back as it was, and with
# status 2 when it could not, and the directory holds no store: whoever runs it (deploy/ec2/step2-follow.sh
# tries one incremental after another, then goes on with the store) must be able to tell the two apart. Here
# an update fails after it has begun to rename its files into place (status_cache.bin is a directory, which a
# file cannot be renamed over), and one fails to put the store back (the log of shard 2 is a directory,
# which nothing can cut back); another fails, and is put back.
#
#   tests/snapshot_no_store_left.sh      (needs build/leansol)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
A=tests/snapshots/incremental
W=build/tests/no-store-left-$$
FULL=$A/snapshot-520-85ZeUv724kuiJ2fWVh3fJD7a6i9W558f31EMNLXsZTX4.tar.zst
I736=$A/incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst
mkdir -p $W
pass=0
fail=0
ok() { echo "ok    $1"; pass=$((pass + 1)); }
bad() { echo "FAIL  $1"; fail=$((fail + 1)); }
# apply NAME WANT_EXIT STORE ARGS...: the update must exit WANT_EXIT, with state.json there for 1, not for 2
apply() {
  name=$1; want=$2; s=$3; shift 3
  $B snapshot --incremental-file $I736 --accounts $s --nodes 127.0.0.1:9 "$@" > $W/out.txt 2>&1
  code=$?
  if [ $code -eq "$want" ]; then ok "$name: exit $want"; else bad "$name: exit $code, not $want"; tail -3 $W/out.txt; fi
  if [ "$want" = 2 ]; then
    [ ! -f $s/state.json ] && ok "  no state.json" || bad "  a state.json"
  else
    [ -f $s/state.json ] && ok "  state.json" || bad "  no state.json"
  fi
}

$B snapshot --help > "$W/help.txt" 2>&1
if sed -n '/^    --replace/,/^    --peek/p' "$W/help.txt" | grep -q 'exit status 2'; then
  ok "replacement help identifies the exit status when publication leaves no store"
else
  bad "replacement help omits exit status 2"
fi

for mode in "" --one-process; do
  s=$W/renamed$mode
  $B snapshot --file $FULL --accounts $s --workers 4 --nodes 127.0.0.1:9 > $W/load.txt 2>&1 ||
    { bad "full snapshot of slot 520"; tail -3 $W/load.txt; continue; }
  r=$W/full-marker$mode
  cp -R "$s" "$r" || exit 1
  # Occupy just the final marker's temporary path before the writer starts (either name: a durable write's,
  # state.json.tmp, or an atomic one's, state.json.PID.tmp).
  sh -c 'mkdir "$1/state.json.$$.tmp" "$1/state.json.tmp" || exit 3; shift; exec "$@"' sh "$r" \
    "$B" snapshot $mode --file "$FULL" --accounts "$r" --workers 4 --replace --nodes 127.0.0.1:9 > "$W/marker.txt" 2>&1
  code=$?
  if [ "$code" -eq 2 ] && [ ! -e "$r/state.json" ] && grep -q "FAILED: cannot write $r/state.json" "$W/marker.txt"; then
    ok "a full replacement that cannot write the final marker leaves no store and exits 2${mode:+ ($mode)}"
  else
    bad "final marker failure: exit $code, expected 2 and no store"; tail -3 "$W/marker.txt"
  fi
  r=$W/full-rename$mode
  cp -R "$s" "$r" || exit 1
  mv "$r/status_cache.bin" "$W/full-cache$mode.bin" && mkdir "$r/status_cache.bin" || exit 1
  $B snapshot $mode --file "$FULL" --accounts "$r" --workers 4 --replace --nodes 127.0.0.1:9 > "$W/full.txt" 2>&1
  code=$?
  if [ "$code" -eq 2 ] && [ ! -e "$r/state.json" ] && grep -q 'FAILED: cannot rename the files of' "$W/full.txt"; then
    ok "a full replacement that cannot finish renaming leaves no store and exits 2${mode:+ ($mode)}"
  else
    bad "failed publication of the full replacement: exit $code, expected 2 and no store"
    tail -3 "$W/full.txt"
  fi
  # Retry the full load with no marker. The previous publication left its status cache beside the store.
  [ -f "$r/replacing/status_cache.bin" ] && rmdir "$r/status_cache.bin" || exit 1
  if $B snapshot $mode --file "$FULL" --accounts "$r" --workers 4 --nodes 127.0.0.1:9 > "$W/retry.txt" 2>&1 &&
     [ -s "$r/state.json" ] && [ ! -e "$r/replacing" ]; then
    ok "the next full load removes the abandoned replacement${mode:+ ($mode)}"
  else
    bad "the retry did not publish a clean store"; tail -3 "$W/retry.txt"
  fi
  mv $s/status_cache.bin $W/status_cache$mode.bin
  mkdir $s/status_cache.bin
  apply "status_cache.bin a directory, the update stopped while renaming its files${mode:+ ($mode)}" 2 $s $mode
  grep -q "FAILED: cannot rename the new files of .* into place: load the full snapshot again" $W/out.txt ||
    { bad "  not stopped while renaming"; tail -3 $W/out.txt; }
  s=$W/cut$mode
  $B snapshot --file $FULL --accounts $s --workers 4 --nodes 127.0.0.1:9 > $W/load.txt 2>&1 ||
    { bad "full snapshot of slot 520"; tail -3 $W/load.txt; continue; }
  mv $s/accounts-02.bin $W/accounts-02$mode.bin
  mkdir $s/accounts-02.bin
  apply "the log of shard 2 a directory, the store not put back${mode:+ ($mode)}" 2 $s $mode
  s=$W/back$mode
  $B snapshot --file $FULL --accounts $s --workers 4 --nodes 127.0.0.1:9 > $W/load.txt 2>&1 ||
    { bad "full snapshot of slot 520"; tail -3 $W/load.txt; continue; }
  apply "another hash expected, the store put back${mode:+ ($mode)}" 1 $s $mode --expect 11111111111111111111111111111111
done

echo "snapshot_no_store_left: $pass passed, $fail failed"
[ $fail -eq 0 ]
