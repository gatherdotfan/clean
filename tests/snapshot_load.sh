#!/bin/sh
# `leansol snapshot` unpacks the archive in a process of its own; `--one-process` unpacks it in the
# process that walks the tar, as the load did before. Both must come to the same result: the same lines
# printed (all but the time taken), the same exit code, and the same store, byte for byte: the accounts
# logs, the manifest and the status cache. (Each load draws a random seed for its index, so the index
# files and state.json differ, and only by that.) Each load must also succeed: exit 0, print that the store
# verified, and leave its state.json and manifest.bin; two loads that fail alike are not a pass.
#
#   tests/snapshot_load.sh        after make; loads each test snapshot with 1, 4 and 16 workers both ways
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/snapshot-load
mkdir -p $W
pass=0
fail=0
n=0
for f in tests/snapshots/*.tar.zst; do
  [ -f "$f" ] || continue
  n=$((n + 1))
  for w in 1 4 16; do
    failed=""
    for mode in own one; do
      opt=""
      [ $mode = one ] && opt=--one-process
      d=$W/$n-$w-$mode
      $B snapshot --file "$f" --accounts $d --workers $w --replace --nodes 127.0.0.1:9 $opt > $d.out 2>&1
      code=$?
      echo "exit $code" >> $d.out
      [ $code -eq 0 ] || failed="$failed $mode: exit $code;"
      grep -q "^result       verified" $d.out || failed="$failed $mode: no verified result;"
      [ -f $d/state.json ] || failed="$failed $mode: no state.json;"
      [ -f $d/manifest.bin ] || failed="$failed $mode: no manifest.bin;"
      # (the time taken differs, the store's place and the disk's free space may)
      grep -v "verified and stored in" $d.out | sed -e "s|$d|STORE|g" -e 's/^disk .* free in/disk free in/' > $d.cmp
    done
    a=$W/$n-$w-own
    b=$W/$n-$w-one
    why=""
    [ -z "$failed" ] || why="$why a load failed ($failed )"
    cmp -s $a.cmp $b.cmp || why="$why printed"
    for x in $(cd $b && ls); do
      case $x in
      index-*|state.json) ;;
      *) cmp -s $a/$x $b/$x || why="$why $x" ;;
      esac
    done
    [ "$(cd $a && ls | tr '\n' ' ')" = "$(cd $b && ls | tr '\n' ' ')" ] || why="$why files"
    if [ -z "$why" ]; then
      pass=$((pass + 1))
    else
      echo "FAIL  $(basename "$f") with $w workers: differs in$why"
      fail=$((fail + 1))
    fi
  done
done
if [ $n -eq 0 ]; then
  echo "FAIL  no snapshot in tests/snapshots to load"
  fail=$((fail + 1))
fi
echo "snapshot_load: $pass loads the same both ways, $fail not"
[ $fail -eq 0 ]
