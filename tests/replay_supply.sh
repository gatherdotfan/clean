#!/bin/sh
# Replay keeps the supply (Agave's capitalization) equal to what the accounts hold: over four blocks of transfers
# on tests/snapshots/snapshot-444 (slots 445 to 448; the state saved at the last block made final), the supply the saved bank records moves by exactly the sum
# of every balance change replay reports (`--lines`), the block's own writes at its close included: the fees
# burned, the leader's share, the clock accounts. In particular the nanosecond clock account that the Alpenglow
# footer rewrites with a fixed balance: what that gives or takes joins or leaves the supply, as Agave's
# `store_account_and_update_capitalization` does. (This snapshot's account already holds the 946,560, so here the
# rewrite moves nothing; the check guards the supply for every other close-of-block write too.)
#
#   tests/replay_supply.sh      (needs build/leanc, build/leansol and python3)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
mkdir -p build/tests
W=$(mktemp -d build/tests/replay-supply.XXXXXX)
fail=0
pass=0
check() {
  name=$1; shift
  if "$@"; then pass=$((pass + 1)); else echo "FAIL  $name"; fail=$((fail + 1)); fi
}
if ! build/leanc -I rt -I lib -o $W/gen tests/transfers/gen.lean 2> $W/gen.err; then
  echo "FAIL  the blocks could not be made"; cat $W/gen.err; exit 1
fi
$B snapshot --file tests/snapshots/snapshot-444-*.tar.zst --accounts $W/store --one-process --workers 1 \
  --nodes 127.0.0.1:9 > $W/load.out 2>&1 || { echo "FAIL  the snapshot does not load"; cat $W/load.out; exit 1; }
mkdir $W/blocks
$W/gen $W/store $W/blocks 4 20 > $W/gen.out || { echo "FAIL  the blocks could not be made"; cat $W/gen.out; exit 1; }
timeout 300 $B replay --state $W/store --blocks $W/blocks --count 4 --save-every 1 --signatures 0 --lines > $W/replay.out 2>&1
hashes=$(grep -c '^  bank hash' $W/replay.out)
check "the four blocks are executed ($hashes bank hashes)" [ "$hashes" = 4 ]
python3 -I - "$W/load.out" "$W/replay.out" "$W/store/replay/bank.bin" > $W/sums 2>&1 <<'PY'
import re, struct, sys
load, replay, bank = sys.argv[1:4]
before = None
for line in open(load):
    m = re.match(r'supply\s+([\d,]+)\.(\d{9}) SOL', line)
    if m:
        before = int(m.group(1).replace(',', '')) * 10**9 + int(m.group(2))
b = open(bank, 'rb').read()
assert b[:8] == b'LSBANK02', b[:8]
saved = struct.unpack_from('<Q', b, 8)[0]
after = struct.unpack_from('<Q', b, 8 + 8 + 8 + 32 + 32 + 2048)[0]
# each block's balance changes come before its bank hash line; its slot from its "slot N: ..." line
slots, groups, cur = [], [], [0]
for line in open(replay):
    m = re.match(r'slot (\d+): \d+ transactions', line)
    if m:
        slots.append(int(m.group(1)))
    w = line.split()
    if len(w) >= 9 and w[0] == 'changed' and w[6] == 'was':
        cur[0] += int(w[2]) - int(w[7])
    if line.startswith('  bank hash'):
        groups.append(cur)
        cur = [0]
moved = sum(g[0] for s, g in zip(slots, groups) if s <= saved)
print(f"saved at slot {saved} (blocks {slots}); supply {before} -> {after}, by {after - before}; the accounts by {moved}")
sys.exit(0 if before is not None and len(slots) == len(groups) and saved in slots and after - before == moved else 1)
PY
code=$?
check "the supply moves by what the accounts gain and lose ($(cat $W/sums))" [ "$code" = 0 ]
echo "replay_supply: $pass passed, $fail failed"
[ "$fail" = 0 ] && rm -rf "$W"
[ "$fail" = 0 ]
