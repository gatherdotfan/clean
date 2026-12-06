#!/bin/sh
# `leansol replay --live --block-watch` watches the blocks directory (inotify, `BlockWatch`): a pass reads only the
# block files named as arrived since, and the wait between passes ends when one arrives. The blocks found must be
# those found without it, executed the same. On tests/snapshots/snapshot-444, with blocks of transfers made by the
# generator of tests/replay_workers.sh:
#   1. --live, all the blocks there from the start: each is found, with --timing saying it was "looked for", and
#      the first executed (its footer states no bank hash, so that the chain is not built on: the blocks after it
#      are held, not executed);
#   2. --live --block-watch, the first block there from the start and the others moved in one at a time while it
#      runs (written under another name, then renamed, as the follow tile and fetchers save them), the last
#      copied in place (written where it is, not renamed): every block is found, the first by looking for every
#      slot, the others named by the watch; the first executed as in 1;
#   3. --block-watch without --live does nothing different from replay without it.
# The runs stop on SIGINT.
#
#   tests/block_watch.sh      (needs build/leanc and build/leansol)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
mkdir -p build/tests
W=$(mktemp -d build/tests/block-watch.XXXXXX)
BLOCKS=5
fail=0
pass=0
sed -n '/^cat > \$W\/gen.lean/,/^EOF$/p' tests/replay_workers.sh | sed '1d;$d' > $W/gen.lean
if ! build/leanc -I rt -I lib -o $W/gen $W/gen.lean 2> $W/gen.err; then
  echo "FAIL  the blocks could not be made"; cat $W/gen.err; exit 1
fi
$B snapshot --file tests/snapshots/snapshot-444-*.tar.zst --accounts $W/store --one-process --workers 1 \
  --nodes 127.0.0.1:9 > $W/load.out 2>&1 || { echo "FAIL  the snapshot does not load"; cat $W/load.out; exit 1; }
mkdir $W/blocks
$W/gen $W/store $W/blocks $BLOCKS 50 > $W/gen.out || { echo "FAIL  the blocks could not be made"; cat $W/gen.out; exit 1; }
slots=$(ls $W/blocks | sed 's/\.block$//' | sort -n)
first=$(echo "$slots" | head -n 1)
last=$(echo "$slots" | tail -n 1)

# live NAME SECONDS OPTIONS...: replay --live on a copy of the store, its blocks in $W/blocks-NAME, stopped with SIGINT
live() {
  name=$1; secs=$2; shift 2
  cp -r $W/store $W/store-$name
  timeout --preserve-status -s INT $secs $B replay --state $W/store-$name --blocks $W/blocks-$name --live --fetchers 0 \
    --node 127.0.0.1:9 --timing "$@" > $W/$name.out 2>&1
}
# 1. every block there from the start
mkdir $W/blocks-all && cp $W/blocks/*.block $W/blocks-all/
live all 15
# 2. with --block-watch: the first there, the others arriving
mkdir $W/blocks-watch && cp $W/blocks/$first.block $W/blocks-watch/
(
  sleep 3
  for s in $slots; do
    [ $s = $first ] && continue
    if [ $s = $last ]; then
      cp $W/blocks/$s.block $W/blocks-watch/$s.block
    else
      cp $W/blocks/$s.block $W/blocks-watch/$s.block.feeder.tmp && mv $W/blocks-watch/$s.block.feeder.tmp $W/blocks-watch/$s.block
    fi
    sleep 1
  done
) &
feeder=$!
live watch 15 --block-watch
wait $feeder
# 3. --block-watch offline
timeout 120 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --signatures 0 > $W/off.out 2>&1
timeout 120 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --signatures 0 --block-watch > $W/offw.out 2>&1

check() {
  name=$1; shift
  if "$@"; then pass=$((pass + 1)); else echo "FAIL  $name"; fail=$((fail + 1)); fi
}
# the blocks executed and their bank hashes, as the run says them
executed() { grep -E '^slot [0-9]+: [0-9]+ transactions|^  bank hash' "$1" | sed 's/,.*//'; }
found() { grep -cE "^timing: slot [0-9]+: found [0-9]+ ms after its file was written, $2\$" "$1"; }
check "1: the first block is executed" [ "$(grep -cE "^slot $first: [0-9]+ transactions" $W/all.out)" = 1 ]
check "1: each found as it is looked for ($(found $W/all.out 'looked for'))" [ "$(found $W/all.out 'looked for')" = $BLOCKS ]
check "2: the first block is executed, as in 1" [ -n "$(executed $W/all.out)" -a "$(executed $W/watch.out)" = "$(executed $W/all.out)" ]
check "2: the first found looking for every slot ($(found $W/watch.out 'looked for with the others \(each second\)'))" \
  [ "$(grep -cE "^timing: slot $first: found [0-9]+ ms after its file was written, looked for with the others \\(each second\\)\$" $W/watch.out)" = 1 ]
check "2: the others named by the watch ($(found $W/watch.out 'named by the watch') of $((BLOCKS - 1)))" \
  [ "$(found $W/watch.out 'named by the watch')" -ge $((BLOCKS - 2)) -a "$(found $W/watch.out '(named by the watch|looked for with the others \(each second\))')" = $BLOCKS ]
check "2: the watch was on" [ "$(grep -c 'cannot watch' $W/watch.out)" = 0 ]
check "3: offline, --block-watch changes nothing" [ -n "$(executed $W/off.out)" -a "$(executed $W/offw.out)" = "$(executed $W/off.out)" ]

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
