#!/bin/sh
# A load says how long it took, measured on the clock that only moves forward: with the wall clock set back
# an hour at each reading (tests/clock_back.py), the time printed is still the few seconds it took. (Measured
# on the wall clock, a virtual machine's agent setting it back ~0.1 s every 10 s made a load of less than
# that print "verified and stored in 18446744073709551.5 s".)
#
#   tests/snapshot_clock.sh      (needs build/leansol and python3; the tracer needs ptrace, as in CI)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/tests/clock
mkdir -p $W
if ! python3 tests/clock_back.py --check; then
  echo "snapshot_clock: cannot set a traced process's clock back here (no ptrace?)"
  exit 1
fi
if [ "$(uname -m)" != x86_64 ]; then
  # (an emulator answers an x86-64 program's clock readings without a system call: nothing is set back)
  echo "snapshot_clock: not x86-64: the load's clock readings do not reach the tracer, so this proves little here"
fi
pass=0
fail=0
for archive in tests/snapshots/snapshot-1200-*.tar.zst tests/snapshots/incremental/snapshot-520-*.tar.zst; do
  for mode in "" --one-process; do
    python3 tests/clock_back.py $B snapshot $mode --file "$archive" --accounts $W/store --workers 4 --replace \
      --nodes 127.0.0.1:9 > $W/out.txt 2> $W/err.txt
    code=$?
    line=$(grep '^result' $W/out.txt)
    # a few seconds at most: three digits before the point
    if [ $code -eq 0 ] && echo "$line" | grep -qE '^result       verified and stored in [0-9]{1,3}\.[0-9] s'; then
      pass=$((pass + 1))
    else
      echo "FAIL  $(basename "$archive") $mode (exit $code): $line"; tail -3 $W/err.txt
      fail=$((fail + 1))
    fi
  done
done
echo "snapshot_clock: $pass loads timed on the clock that only moves forward, $fail not"
[ $fail -eq 0 ]
