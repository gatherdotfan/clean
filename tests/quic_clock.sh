#!/bin/sh
# Timeouts run on the clock that only moves forward: with the wall clock set back an hour at each reading
# (tests/clock_back.py), `leansol quic --listen PORT --seconds 2` still listens for its two seconds, and
# `leansol quic` to a port where nothing answers still waits its five. (Measured on the wall clock, the first
# reading after the start was an hour before it, `now - started` wrapped around, and both ended at once.)
#
#   tests/quic_clock.sh      (needs build/leansol and python3; the tracer needs ptrace, as in CI)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/tests/quic_clock
mkdir -p $W
if ! python3 tests/clock_back.py --check; then
  echo "quic_clock: cannot set a traced process's clock back here (no ptrace?)"
  exit 1
fi
if [ "$(uname -m)" != x86_64 ]; then
  # (an emulator answers an x86-64 program's clock readings without a system call: nothing is set back)
  echo "quic_clock: not x86-64: the client's clock readings do not reach the tracer, so this proves little here"
fi
ms() { python3 -c 'import time; print(int(time.monotonic() * 1000))'; }
pass=0
fail=0
# (a port no one else is likely to use: from this shell's pid)
port=$((40000 + $$ % 20000))

t0=$(ms)
python3 tests/clock_back.py $B quic --listen $port --seconds 2 > $W/listen.txt 2>&1
took=$(( $(ms) - t0 ))
if [ "$took" -ge 1900 ] && [ "$took" -lt 10000 ]; then
  pass=$((pass + 1))
else
  echo "FAIL  quic --listen --seconds 2 took $took ms"; tail -3 $W/listen.txt
  fail=$((fail + 1))
fi

t0=$(ms)
python3 tests/clock_back.py $B quic 127.0.0.1:$((port + 1)) > $W/connect.txt 2>&1
took=$(( $(ms) - t0 ))
if [ "$took" -ge 4500 ] && [ "$took" -lt 15000 ]; then
  pass=$((pass + 1))
else
  echo "FAIL  quic to a port where nothing answers gave up after $took ms (5,000 expected)"; tail -3 $W/connect.txt
  fail=$((fail + 1))
fi
echo "quic_clock: $pass timeouts ran their time with the wall clock set back, $fail did not"
[ $fail -eq 0 ]
