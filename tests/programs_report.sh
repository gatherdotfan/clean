#!/bin/sh
# `leansol replay --live --workers N` writes where the workers' time went to STATE/replay/programs.json each
# minute (and each worker its STATE/replay/programs-K.bin), which the node serves at /programs.json. That must
# not depend on --votes: on a store no run has used yet, without --votes, the report must still be written, or
# the run must say it cannot write it.
#
# Each case loads tests/snapshots/snapshot-444 into a new store and runs replay --live with two workers for 70 s
# (no blocks come; the report is written all the same), then stops it with SIGINT.
#
#   tests/programs_report.sh        after make
set -u
cd "$(dirname "$0")/.."
B=build/leansol
mkdir -p build
pass=0
fail=0

for votes in 9 0; do
  W=$(mktemp -d build/programs-report.XXXXXX)
  mkdir $W/blocks
  $B snapshot --file tests/snapshots/snapshot-444-*.tar.zst --accounts $W/store --one-process --workers 1 \
    --nodes 127.0.0.1:9 > $W/load.out 2>&1 || { echo "FAIL  --votes $votes (the snapshot does not load)"; fail=$((fail + 1)); continue; }
  timeout -s INT 70 $B replay --state $W/store --blocks $W/blocks --live --fetchers 0 --workers 2 \
    --node 127.0.0.1:9 --votes $votes > $W/run.out 2>&1
  said=$(grep -c "programs" $W/run.out)
  if [ -s $W/store/replay/programs.json ]; then
    echo "ok    --votes $votes (STATE/replay/programs.json written)"; pass=$((pass + 1))
  elif [ "$said" != 0 ]; then
    echo "ok    --votes $votes (no report, and it says so: $(grep programs $W/run.out | head -1))"; pass=$((pass + 1))
  else
    echo "FAIL  --votes $votes (after 70 s no STATE/replay/programs.json$([ -d $W/store/replay ] || echo ', no STATE/replay at all'), and nothing said)"
    fail=$((fail + 1))
  fi
done

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
