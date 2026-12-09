#!/bin/sh
# With workers, a save holds the same accounts as without: `leansol replay --workers N` keeps each transaction's
# results in the order the answers come (the earliest of those that came: `RunReplay.step`), so the accounts a block
# changed are held, and written to the log of changes, in an order that can differ from run to run, and from that of
# `--workers 0` (`World.save`, `Saving`). The files saved can then differ byte for byte; what they hold must not.
#
# Blocks as tests/replay_workers.sh makes them (tests/transfers/gen.lean: 200 transfers a block among 64 accounts,
# on top of tests/snapshots/snapshot-444), every 4th of them making a new account instead (an account met for the
# first time is held, and so written, in the order its transaction is sent or its answer kept: those of accounts
# held already keep their place), are replayed three times, each saving after the 3rd and the 6th block
# (`--save-every 3`, to STATE/replay): with no workers, with two, and with two saving in slices (`--save-slices`);
# those three with no memory given back after a save (`--give-back`, `Alloc.giveBack`: off by default, and said so
# with two workers); and twice more with memory given back: with a reserve of 8 MiB a class and no workers, and with
# every free block given back (no reserve) and two workers saving in slices, which must say what it gave back in a
# `mem` line after its first save (with --timing). Of the five saves:
#  - bank.bin is the same, byte for byte: the slot, the log's length (the same records, whatever their order), the
#    bank hash, the lattice hash, the supply and the rest;
#  - the log holds the same records: for each save, the same addresses, each with the same bytes (the log is read
#    here record by record, up to the length bank.bin gives, and its records listed in order of save and address:
#    no command of leansol lists a log's accounts);
#  - stake-keys.bin holds the same addresses, and processed-SLOT.bin (the status cache) the same transactions for
#    each block, in whatever order;
#  - a restart from each (the save put where `--resume` reads it, STATE/live) executes the next two blocks to the
#    bank hashes of a run that executed all eight at once.
# Whether the logs were the same byte for byte is said, not checked: that depends on when the answers came.
#
#   tests/replay_save_order.sh      (needs build/leanc, build/leansol and python3)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
mkdir -p build/tests
W=$(mktemp -d build/tests/replay-save-order.XXXXXX)
SAVED=6
BLOCKS=8
fail=0
pass=0
if ! build/leanc -I rt -I lib -o $W/gen tests/transfers/gen.lean 2> $W/gen.err; then
  echo "FAIL  the blocks could not be made"; cat $W/gen.err; exit 1
fi
$B snapshot --file tests/snapshots/snapshot-444-*.tar.zst --accounts $W/store --one-process --workers 1 \
  --nodes 127.0.0.1:9 > $W/load.out 2>&1 || { echo "FAIL  the snapshot does not load"; cat $W/load.out; exit 1; }
mkdir $W/blocks
$W/gen $W/store $W/blocks $BLOCKS 200 4 > $W/gen.out || { echo "FAIL  the blocks could not be made"; cat $W/gen.out; exit 1; }

# check NAME CONDITION...: passes if the condition (a shell test) holds
check() {
  name=$1; shift
  if "$@"; then pass=$((pass + 1)); else echo "FAIL  $name"; fail=$((fail + 1)); fi
}
hashes() { grep '^  bank hash' "$1"; }

# The records of a log of changes up to the length its bank.bin gives, one line each: the slot it was saved at, the
# address, the SHA-256 of the whole record; in order of slot and address. Fails if the records do not end there.
records() {
  python3 - "$1/accounts-00.bin" "$1/bank.bin" <<'EOF'
import hashlib, struct, sys
log = open(sys.argv[1], 'rb').read()
bank = open(sys.argv[2], 'rb').read()
length = struct.unpack_from('<Q', bank, 16)[0]
if len(log) < length:
    sys.exit(f'the log is {len(log)} bytes, bank.bin says {length}')
lines, at = [], 0
while at < length:
    head = log[at:at + 88]
    # (88 bytes of header: address, owner, lamports, slot, data length and flags, the data's length as stored;
    # then the rent epoch if flag 2 says there is one, and the data)
    rest = (8 if head[83] & 2 else 0) + struct.unpack_from('<I', head, 84)[0]
    lines.append((struct.unpack_from('<Q', head, 72)[0], head[:32].hex(), hashlib.sha256(log[at:at + 88 + rest]).hexdigest()))
    at += 88 + rest
if at != length:
    sys.exit(f'the last record runs past the {length} bytes bank.bin gives')
for slot, key, digest in sorted(lines):
    print(slot, key, digest)
EOF
}
# stake-keys.bin's addresses, in order
stakeKeys() {
  python3 - "$1/stake-keys.bin" <<'EOF'
import sys
b = open(sys.argv[1], 'rb').read()
for k in sorted(b[i:i + 32].hex() for i in range(0, len(b), 32)):
    print(k)
print(len(b) % 32, 'bytes left over')
EOF
}
# processed-SLOT.bin: each block's transactions (two words each), in order within the block
processed() {
  python3 - "$1"/processed-*.bin <<'EOF'
import struct, sys
b = open(sys.argv[1], 'rb').read()
blocks, at = struct.unpack_from('<Q', b, 0)[0], 8
for i in range(blocks):
    n = struct.unpack_from('<Q', b, at)[0]
    words = struct.unpack_from(f'<{n}Q', b, at + 8)
    at += 8 + 8 * n
    print(i, n, ' '.join(sorted(f'{words[k]:x}:{words[k + 1]:x}' for k in range(0, n, 2))))
print(len(b) - at, 'bytes left over')
EOF
}

# ---- the three saves
for mode in w0 w2 w2s w0g8 w2sg0; do
  case $mode in
    w0) flags= ;;
    w2) flags="--workers 2 --give-back off" ;;
    w2s) flags="--workers 2 --save-slices 50" ;;
    w0g8) flags="--give-back 8" ;;
    w2sg0) flags="--workers 2 --save-slices 50 --give-back 0 --timing" ;;
  esac
  rm -rf $W/store/replay
  timeout 300 $B replay --state $W/store --blocks $W/blocks --count $SAVED --save-every 3 --signatures 0 $flags > $W/$mode.out 2>&1
  check "$mode: the blocks are executed, none failing ($(grep -c '^slot' $W/$mode.out) of $SAVED)" \
    [ "$(grep -cE '^slot [0-9]+: [0-9]+ transactions \(0 failed\)' $W/$mode.out)" = $SAVED ]
  mkdir $W/$mode
  cp $W/store/replay/accounts-00.bin $W/store/replay/bank.bin $W/store/replay/stake-keys.bin $W/store/replay/processed-*.bin $W/$mode/
  records $W/$mode > $W/$mode.records 2>&1
  rc=$?
  check "$mode: its log reads record by record to the length bank.bin gives$([ $rc = 0 ] || echo ": $(tail -n 1 $W/$mode.records)")" [ $rc = 0 ]
  stakeKeys $W/$mode > $W/$mode.stakes
  processed $W/$mode > $W/$mode.processed
done
check "the bank hashes with workers are those without" [ -n "$(hashes $W/w0.out)" -a "$(hashes $W/w2.out)" = "$(hashes $W/w0.out)" ]
check "and with workers saving in slices too" [ "$(hashes $W/w2s.out)" = "$(hashes $W/w0.out)" ]
check "and with memory given back past a reserve, or all of it" [ "$(hashes $W/w0g8.out)" = "$(hashes $W/w0.out)" -a "$(hashes $W/w2sg0.out)" = "$(hashes $W/w0.out)" ]
check "with --timing, what was given back is said after the first save, done while blocks were executed ($(grep -c '^mem          gave back' $W/w2sg0.out); the last is done as the run ends, with nothing given back)" \
  [ "$(grep -c '^mem          gave back .* MB unmapped .* · [0-9]* us$' $W/w2sg0.out)" -ge 1 ]
slot=$(python3 -c 'import struct, sys; print(struct.unpack_from("<Q", open(sys.argv[1], "rb").read(), 8)[0])' $W/w0/bank.bin)
log=$(python3 -c 'import struct, sys; print(struct.unpack_from("<Q", open(sys.argv[1], "rb").read(), 16)[0])' $W/w0/bank.bin)
saves=$(cut -d' ' -f1 $W/w0.records | uniq | wc -l)
check "the save is of the last block executed, its log of two saves ($saves), $(wc -l < $W/w0.records) records, $log bytes" \
  [ -n "$slot" -a "$(grep -cE "^slot $slot: [0-9]+ transactions" $W/w0.out)" = 1 -a "$saves" = 2 ]
for mode in w2 w2s w0g8 w2sg0; do
  check "$mode: bank.bin is the one saved without workers, byte for byte (the log's length among it)" cmp -s $W/$mode/bank.bin $W/w0/bank.bin
  check "$mode: the log holds the same records, for each save the same addresses with the same bytes" \
    [ -s $W/w0.records -a "$(cat $W/$mode.records)" = "$(cat $W/w0.records)" ]
  check "$mode: stake-keys.bin holds the same addresses" [ "$(cat $W/$mode.stakes)" = "$(cat $W/w0.stakes)" ]
  check "$mode: processed-$slot.bin holds the same transactions for each block" \
    [ -s $W/w0.processed -a "$(cat $W/$mode.processed)" = "$(cat $W/w0.processed)" ]
  if cmp -s $W/$mode/accounts-00.bin $W/w0/accounts-00.bin; then same="the same"; else same="NOT the same"; fi
  if cmp -s $W/$mode/processed-$slot.bin $W/w0/processed-$slot.bin; then psame="the same"; else psame="NOT the same"; fi
  echo "note  $mode: the log is $same as without workers byte for byte, and processed-$slot.bin $psame (either is right)"
done

# ---- a restart from each save: the next blocks, executed as one run that went through them all executes them
rm -rf $W/store/replay
timeout 300 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --signatures 0 > $W/all.out 2>&1
after=$(hashes $W/all.out | tail -n $((BLOCKS - SAVED)))
check "a run through all $BLOCKS blocks executes them, none failing" \
  [ "$(grep -cE '^slot [0-9]+: [0-9]+ transactions \(0 failed\)' $W/all.out)" = $BLOCKS ]
for mode in w0 w2 w2s w0g8 w2sg0; do
  rm -rf $W/store/live $W/store/replay
  mkdir $W/store/live
  cp $W/$mode/* $W/store/live/
  timeout 300 $B replay --state $W/store --blocks $W/blocks --resume --count $((BLOCKS - SAVED)) --signatures 0 > $W/$mode.resumed.out 2>&1
  check "$mode: a restart from its save goes on from slot $slot, and executes the next blocks to the same bank hashes" \
    [ -n "$after" -a "$(hashes $W/$mode.resumed.out)" = "$after" -a "$(grep -c "processed-$slot.bin" $W/$mode.resumed.out)" = 1 ]
done

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
