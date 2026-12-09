#!/bin/sh
# A hard fork registered in the store's manifest (Agave's `HardForks`, as a cluster restart registers it) is kept
# by replay as Agave keeps it: the first block above the fork's slot hashes the fork count into its bank hash
# (`HardForks::get_hash_data`), and the LastRestartSlot sysvar takes the fork's slot before the block's
# transactions run (`Bank::update_last_restart_slot`). Two blocks of transfers are made on
# tests/snapshots/snapshot-444 (slots 445 and 446) and replayed from copies of the store whose manifest registers
# one more fork: at 445, at 446, or at 900, past both blocks. Each bank hash must differ from the one without the
# fork from the fork's slot on, and only from there: a fork past the blocks changes nothing.
#
#   tests/replay_hard_fork.sh      (needs build/leanc, build/leansol and python3)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
mkdir -p build/tests
W=$(mktemp -d build/tests/replay-hard-fork.XXXXXX)
fail=0
pass=0
check() {
  name=$1; shift
  if "$@"; then pass=$((pass + 1)); else echo "FAIL  $name"; fail=$((fail + 1)); fi
}
if ! build/leanc -I rt -I lib -o $W/gen tests/transfers/gen.lean 2> $W/gen.err; then
  echo "FAIL  the blocks could not be made"; cat $W/gen.err; exit 1
fi
$B snapshot --file tests/snapshots/snapshot-444-*.tar.zst --accounts $W/plain --one-process --workers 1 \
  --nodes 127.0.0.1:9 > $W/load.out 2>&1 || { echo "FAIL  the snapshot does not load"; cat $W/load.out; exit 1; }
mkdir $W/blocks
$W/gen $W/plain $W/blocks 2 20 > $W/gen.out || { echo "FAIL  the blocks could not be made"; cat $W/gen.out; exit 1; }
# fork SLOT: a copy of the store whose manifest registers a fork at SLOT (the hard forks come after the blockhash
# queue, the ancestors and the bank's hashes and parent slot: `Snapshot.parse`)
fork() {
  cp -a $W/plain $W/f$1
  python3 -I - "$W/f$1/manifest.bin" "$1" <<'PY'
import struct, sys
path, at = sys.argv[1], int(sys.argv[2])
b = open(path, 'rb').read()
u64 = lambda p: struct.unpack_from('<Q', b, p)[0]
p = 9 + (32 if b[8] else 0)
p += 8 + 56 * u64(p) + 8
p += 8 + 16 * u64(p)
p += 72
n = u64(p)
end = p + 8 + 16 * n
forks = sorted([struct.unpack_from('<QQ', b, p + 8 + 16 * i) for i in range(n)] + [(at, 1)])
assert all(s < 445 for s, _ in forks[:-1]) or at < 445, forks
open(path, 'wb').write(b[:p] + struct.pack('<Q', n + 1) + b''.join(struct.pack('<QQ', s, c) for s, c in forks) + b[end:])
PY
}
hashes() { grep '^  bank hash' "$1" | awk '{print $3}'; }
nth() { hashes "$1" | sed -n "$2p"; }
restarts() { grep -c '^changed SysvarLastRestartS1ot1111111111111111111111 ' "$1"; }
for f in 445 446 900; do fork $f; done
for s in plain f445 f446 f900; do
  timeout 300 $B replay --state $W/$s --blocks $W/blocks --count 2 --signatures 0 --lines > $W/$s.out 2>&1
done
check "the two blocks are executed without the fork ($(hashes $W/plain.out | wc -l) bank hashes)" [ "$(hashes $W/plain.out | wc -l)" = 2 ]
check "and with each fork" [ "$(hashes $W/f445.out | wc -l)$(hashes $W/f446.out | wc -l)$(hashes $W/f900.out | wc -l)" = 222 ]
check "a fork at 445: slot 445's bank hash differs" [ -n "$(nth $W/f445.out 1)" -a "$(nth $W/f445.out 1)" != "$(nth $W/plain.out 1)" ]
check "a fork at 446: slot 445's bank hash is the same" [ "$(nth $W/f446.out 1)" = "$(nth $W/plain.out 1)" ]
check "a fork at 446: slot 446's bank hash differs" [ -n "$(nth $W/f446.out 2)" -a "$(nth $W/f446.out 2)" != "$(nth $W/plain.out 2)" ]
check "a fork at 900, past both blocks: both bank hashes are the same" [ "$(hashes $W/f900.out)" = "$(hashes $W/plain.out)" ]
check "the LastRestartSlot sysvar is written once with a fork at 445 ($(restarts $W/f445.out)) and at 446 ($(restarts $W/f446.out))" \
  [ "$(restarts $W/f445.out)$(restarts $W/f446.out)" = 11 ]
check "and never without one crossed ($(restarts $W/plain.out), $(restarts $W/f900.out))" [ "$(restarts $W/plain.out)$(restarts $W/f900.out)" = 00 ]
# (the value written: the fork's slot, 8 bytes, hashed as `--lines` prints it: the first 8 bytes of its SHA-256)
want=$(python3 -I -c 'import hashlib, struct; print(hashlib.sha256(struct.pack("<Q", 446)).hexdigest()[:16])')
check "with a fork at 446 it reads 446" sh -c "grep '^changed SysvarLastRestartS1ot1111111111111111111111 ' $W/f446.out | grep -q ' 8 $want was '"
echo "replay_hard_fork: $pass passed, $fail failed"
[ $fail = 0 ] && rm -rf $W
[ $fail = 0 ]
