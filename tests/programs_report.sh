#!/bin/sh
# `leansol replay --live --workers N` writes where the workers' time went to STATE/replay/programs.json each
# minute (and each worker its STATE/replay/programs-K.bin), which the node serves at /programs.json. That must
# not depend on --votes: on a store no run has used yet, without --votes, the report must still be written, or
# the run must say it cannot write it.
#
# Each case loads tests/snapshots/snapshot-444 into a new store and runs replay --live with two workers for 70 s
# (no blocks come; the report is written all the same), then stops it with SIGINT.
#
# The minute between reports is measured on the clock that only moves forward: run with the wall clock set back
# an hour at each reading (tests/clock_back.py), the report must not be there after 30 s, and must be there after
# 80. (Measured on the wall clock, the first reading in the loop was hours before the one at the start,
# `now - written` wrapped around, and the report was written again at every turn of the loop, from the first.)
#
#   tests/programs_report.sh        after make (the last case needs python3 and ptrace, as in CI)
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

# ---- with the wall clock set back an hour at each reading
if ! python3 tests/clock_back.py --check; then
  echo "FAIL  cannot set a traced process's clock back here (no ptrace?)"; fail=$((fail + 1))
else
  if [ "$(uname -m)" != x86_64 ]; then
    # (an emulator answers an x86-64 program's clock readings without a system call: nothing is set back)
    echo "programs_report: not x86-64: the executor's clock readings do not reach the tracer, so the last case proves little here"
  fi
  W=$(mktemp -d build/programs-report.XXXXXX)
  mkdir $W/blocks
  if $B snapshot --file tests/snapshots/snapshot-444-*.tar.zst --accounts $W/store --one-process --workers 1 \
      --nodes 127.0.0.1:9 > $W/load.out 2>&1; then
    # (SIGINT to the tracer ends it, and the executor with it: only the report's file is looked at)
    timeout -s INT 80 python3 tests/clock_back.py $B replay --state $W/store --blocks $W/blocks --live --fetchers 0 \
      --workers 2 --node 127.0.0.1:9 --votes 0 > $W/run.out 2>&1 &
    run=$!
    sleep 30
    early=no
    [ -e $W/store/replay/programs.json ] && early=yes
    wait $run
    if [ $early = yes ]; then
      echo "FAIL  wall clock set back: STATE/replay/programs.json was written within 30 s, before a minute had gone by"
      fail=$((fail + 1))
    elif [ ! -s $W/store/replay/programs.json ]; then
      echo "FAIL  wall clock set back: after 80 s no STATE/replay/programs.json ($(grep programs $W/run.out | head -1))"
      fail=$((fail + 1))
    else
      echo "ok    wall clock set back: STATE/replay/programs.json not written in the first 30 s, written by 80 s"; pass=$((pass + 1))
    fi
  else
    echo "FAIL  wall clock set back (the snapshot does not load)"; fail=$((fail + 1))
  fi
fi

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
