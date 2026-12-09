#!/bin/sh
# A bank.bin of the older form (tag LSBANK01) holds neither its bank's lamports a signature nor the signatures it
# processed, and under a fee rate governor with a target of signatures a slot (mainnet's: 10,000 lamports at
# 20,000) the next bank's lamports a signature follows from both: `leansol replay --live` must refuse to go on from it, before
# it executes anything, rather than guess them. Under a governor with no target of signatures every bank's number
# is the target, so it goes on from it. A bank.bin as a checkpoint writes it today goes on either way.
#
# The state is made from tests/snapshots/snapshot-444: saved once at its slot by a first run, then its bank.bin
# rewritten in the older form (the 16 bytes of the two numbers taken out). The fixture's governor has no target
# (5,000 lamports a signature, always); for the last cases the governor in the store's manifest.bin is given one.
#
#   tests/resume_legacy_fee.sh        after make
set -u
cd "$(dirname "$0")/.."
B=build/leansol
mkdir -p build
pass=0
fail=0
W=$(mktemp -d build/resume-legacy-fee.XXXXXX)
mkdir $W/blocks
run() {
  $B replay --state $W/store --blocks $W/blocks --live --fetchers 0 --until 1 --node 127.0.0.1:9 --votes 9 > $W/$1.out 2>&1
}
$B snapshot --file tests/snapshots/snapshot-444-*.tar.zst --accounts $W/store --one-process --workers 1 \
  --nodes 127.0.0.1:9 > $W/load.out 2>&1 || { echo "FAIL  the snapshot does not load"; exit 1; }
run first || { echo "FAIL  the first run does not save"; tail -3 $W/first.out; exit 1; }
cp $W/store/live/bank.bin $W/bank-current.bin
python3 - $W/store/live/bank.bin $W/bank-legacy.bin <<'EOF'
import sys
data = open(sys.argv[1], 'rb').read()
assert data[:8] == b'LSBANK02'
open(sys.argv[2], 'wb').write(b'LSBANK01' + data[8:2152] + data[2168:])
EOF

# case NAME BANK EXPECT: going on from bank.bin BANK (current or legacy); EXPECT "goes on" or "refuses"
case_() {
  name=$1 bank=$2 expect=$3
  cp $W/bank-$bank.bin $W/store/live/bank.bin
  run "$name"
  code=$?
  if [ $code -ne 0 ] && grep -q "older form (LSBANK01)" "$W/$name.out"; then
    got=refuses
  elif [ $code -eq 0 ]; then
    got="goes on"
  else
    got="exit $code"
  fi
  if [ "$got" = "$expect" ]; then
    echo "ok    $name ($got)"; pass=$((pass + 1))
  else
    echo "FAIL  $name ($got, not $expect)"; tail -3 "$W/$name.out"; fail=$((fail + 1))
  fi
  # nothing executed past the saved slot when it refuses: bank.bin is as it was put there
  if [ "$expect" = refuses ] && ! cmp -s $W/bank-$bank.bin $W/store/live/bank.bin; then
    echo "FAIL  $name (bank.bin changed)"; fail=$((fail + 1))
  fi
}

case_ current-fixed current "goes on"
case_ legacy-fixed legacy "goes on"
# the governor given a target of signatures (10,000 lamports at 64 signatures a slot): its 33 bytes (target
# lamports, target signatures, minimum, maximum, burn percent) where Snapshot.parse reads them in manifest.bin
python3 - $W/store/manifest.bin <<'EOF' || { echo "FAIL  the governor cannot be given a target"; fail=$((fail + 1)); }
import struct, sys
path = sys.argv[1]
data = bytearray(open(path, 'rb').read())
def u64(at):
    return struct.unpack_from('<Q', data, at)[0]
# (past the blockhash queue, the ancestors, the hard forks and the bank's fields before the governor)
o = 9 + 32 * bool(data[8])
o += 8 + 56 * u64(o) + 8
o += 8 + 16 * u64(o) + 72
o += 8 + 16 * u64(o) + 40
o += 9 if data[o] else 1
assert struct.unpack_from('<QQQQB', data, o + 120) == (5000, 0, 5000, 5000, 50), "not the fixture's governor"
struct.pack_into('<QQQQB', data, o + 120, 10000, 64, 5000, 100000, 50)
open(path, 'wb').write(data)
EOF
case_ current-dynamic current "goes on"
case_ legacy-dynamic legacy refuses

echo "$pass passed, $fail failed"
[ $fail -eq 0 ] && rm -rf $W
[ $fail -eq 0 ]
