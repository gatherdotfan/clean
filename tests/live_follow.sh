#!/bin/sh
# `leansol replay --follow` is for looking into a block whose bank hash differs, offline: the chain goes on from
# the hash the block's footer states, so that later blocks can still be compared. The block is still said to
# differ, and the vote service still told it is not valid: what is checked is what was worked out here, never
# the footer's own hash. With --live, a block whose bank hash differs is never built on, so --live --follow is
# refused (before, it was taken, and every footer's hash was compared with itself: a wrong block was taken as
# valid and built on).
#
# Two blocks on tests/snapshots/snapshot-444, made here (no transactions; tests/live_follow.sh writes the
# generator): 445, whose footer states a bank hash that is wrong on purpose, and 446 on it, whose footer states
# the hash 446 has when the chain goes on from 445's footer (worked out by a first run with --follow). The vote
# service is a listener on a port of 127.0.0.1, which prints each block executed and whether it was valid.
#
#   1. --live --follow is refused: an exit that is not 0, saying why, and nothing executed;
#   2. --live: 445 is not valid (said, and told), and 446 is not executed, as it is built on 445; the run stops
#      on SIGINT with the state saved at 444;
#   2b. --live: with 445 come the parts of its bank hash (parent's bank hash, signatures, last blockhash, the
#      lattice hash's checksum), its epoch, height and parent, and a `changed` line for each account it changed;
#   3. offline, --follow: 445 differs (said, and told not valid), 446 matches, as the chain went on from 445's
#      footer;
#   4. offline, without --follow: 445 and 446 both differ (446 is built on the hash worked out for 445).
#
#   tests/live_follow.sh      (needs build/leanc and build/leansol, and python3)
#
# WORKERS and REPLAY_FLAGS (unset: none), as deploy/ec2/step2-follow.sh takes them, are added to each --live run,
# to check a live run's settings against these blocks, e.g.
#   WORKERS=7 REPLAY_FLAGS="--worker-spin-us 0 --blake3 native --store-hints" tests/live_follow.sh
set -u
cd "$(dirname "$0")/.."
B=build/leansol
mkdir -p build
W=$(mktemp -d build/live-follow.XXXXXX)
pass=0
fail=0
ok() { echo "ok    $1"; pass=$((pass + 1)); }
bad() { echo "FAIL  $1"; fail=$((fail + 1)); }
PORT=$((20000 + $$ % 20000))

cat > $W/gen.lean <<'EOF'
import Sys
import Fast
import Solana.Block
import Encoding.Base58

def zeros : ByteArray := Fast.pushZeros ByteArray.empty 32
def seed : ByteArray := Sha256.hash "a leader of the test".toUTF8
def noCertificates : ByteArray := ((ByteArray.empty.push 0).push 0).push 0

/-- The data shreds of a block of `slot` on `parent` (whose id is `parentId`), its footer stating `bankHash`. -/
def blockOf (slot parent : UInt64) (parentId bankHash : ByteArray) : Array ByteArray := Id.run do
  let key := Ed25519.publicKey seed
  let time := 1800000000000000000 + slot * 400000000
  let pieces := #[Block.header parent parentId, Block.footer bankHash time "test".toUTF8 noCertificates]
  let (shreds, _) := Block.make seed key slot parent 1 zeros (Sha256.hash s!"the entries before slot {slot}'s tick".toUTF8) pieces
  let mut data : Array ByteArray := Array.emptyWithCapacity shreds.size
  for p in shreds do
    if (Shred.parse p).isData then
      data := data.push p
  return data

/-- As `leansol block --save` saves a block: a tag, the leader's key, the parent's blockhash and root (not known). -/
def save (path : String) (shreds : Array ByteArray) : IO Unit := do
  let mut b := "LSBLOCK1".toUTF8 ++ Ed25519.publicKey seed ++ zeros ++ zeros
  for p in shreds do
    b := b ++ p
  if !(← Sys.writeFileAtomic path b) then
    IO.println s!"cannot write {path}"

def main : IO Unit := do
  let dir ← Sys.arg 1
  let given ← Sys.arg 2
  let b445 := blockOf 445 444 zeros (Sha256.hash "not the bank hash of slot 445".toUTF8)
  save s!"{dir}/445.block" b445
  let hash446 := if given == "-" then Sha256.hash "not the bank hash of slot 446 either".toUTF8 else Base58.decode given
  save s!"{dir}/446.block" (blockOf 446 445 (Block.id b445 444 zeros) hash446)
EOF
if ! build/leanc -I rt -I lib -o $W/gen $W/gen.lean 2> $W/gen.err; then
  echo "FAIL  the blocks could not be made"; cat $W/gen.err; exit 1
fi

$B snapshot --file tests/snapshots/snapshot-444-*.tar.zst --accounts $W/store --one-process --workers 1 \
  --nodes 127.0.0.1:9 > $W/load.out 2>&1 || { echo "FAIL  the snapshot does not load"; tail -3 $W/load.out; exit 1; }

# the blocks: a first run with --follow works out what 446's footer must state for it to match
mkdir $W/first $W/blocks
$W/gen $W/first - && cp -r $W/store $W/store-first
$B replay --state $W/store-first --blocks $W/first --count 2 --follow --signatures 0 > $W/first.out 2>&1
hash446=$(grep '^  bank hash' $W/first.out | sed -n 2p | awk '{print $3}')
[ -n "$hash446" ] || { echo "FAIL  the first run did not execute 446"; tail -5 $W/first.out; exit 1; }
$W/gen $W/blocks "$hash446"

# listen NAME: start a listener on PORT, writing "SLOT valid|NOT VALID" for each block executed to $W/NAME.heard
listen() {
  python3 -I - $PORT > $W/$1.heard <<'PY' &
import socket, struct, sys
s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
s.bind(('127.0.0.1', int(sys.argv[1])))
s.settimeout(60)
try:
    while True:
        d = s.recv(4096)
        if d == b'end':
            break
        if len(d) == 82 and d[0] == 1:
            print(struct.unpack('<Q', d[1:9])[0], 'valid' if d[81] == 1 else 'NOT VALID', flush=True)
except socket.timeout:
    pass
PY
  listener=$!
  sleep 1
}
# heard: stop the listener
heard() {
  python3 -I -c "import socket, sys; socket.socket(socket.AF_INET, socket.SOCK_DGRAM).sendto(b'end', ('127.0.0.1', int(sys.argv[1])))" $PORT
  wait $listener
}
# live NAME OPTIONS...: replay --live on a copy of the store, with the blocks, stopped with SIGINT after 20 s
live() {
  name=$1; shift
  cp -r $W/store $W/store-$name
  mkdir $W/blocks-$name && cp $W/blocks/*.block $W/blocks-$name/
  listen $name
  timeout --preserve-status -s INT 20 $B replay --state $W/store-$name --blocks $W/blocks-$name --live --fetchers 0 --node 127.0.0.1:9 \
    --votes $PORT ${WORKERS:+--workers $WORKERS} ${REPLAY_FLAGS:-} "$@" > $W/$name.out 2>&1
  code=$?
  heard
}
# offline NAME OPTIONS...: replay the two blocks on a copy of the store
offline() {
  name=$1; shift
  cp -r $W/store $W/store-$name
  listen $name
  timeout 120 $B replay --state $W/store-$name --blocks $W/blocks --count 2 --signatures 0 --votes $PORT "$@" > $W/$name.out 2>&1
  code=$?
  heard
}
# said NAME SLOT: what the run said of SLOT's bank hash (MATCH or (differs))
said() { grep -A2 "^slot $2:" $W/$1.out | grep "the block's" | awk '{print $4}'; }

# 1. --live --follow
live both --follow
if [ $code -ne 0 ] && grep -q -- "--follow is not for --live" $W/both.out && [ ! -s $W/both.heard ]; then
  ok "--live --follow is refused (exit $code: $(grep -- '--follow' $W/both.out | head -1))"
else
  bad "--live --follow is not refused (exit $code; heard: $(tr '\n' ',' < $W/both.heard))"
fi

# 2. --live
live alone
if [ "$(cat $W/alone.heard)" = "445 NOT VALID" ] && grep -q "^slot 445: its bank hash is not the one its footer states, so it is not built on" $W/alone.out \
    && [ $code -eq 0 ] && grep -q "^state        saved at slot 444" $W/alone.out; then
  ok "--live: 445 is not valid, 446 is not built on it, and the run stops on SIGINT at slot 444"
else
  bad "--live (exit $code; heard: $(tr '\n' ',' < $W/alone.heard))"; grep -E "^slot 44[56]|^state" $W/alone.out
fi

# 2a. --live --certs-aside: the same (its process started, the loop waiting on it between blocks; these blocks
# carry no certificate, so it is asked nothing: tests/certs_aside.lean checks its answers)
live aside --certs-aside
if [ "$(cat $W/aside.heard)" = "445 NOT VALID" ] && grep -q "^slot 445: its bank hash is not the one its footer states, so it is not built on" $W/aside.out \
    && [ $code -eq 0 ] && grep -q "^state        saved at slot 444" $W/aside.out; then
  ok "--live --certs-aside: the same"
else
  bad "--live --certs-aside (exit $code; heard: $(tr '\n' ',' < $W/aside.heard))"; grep -E "^slot 44[56]|^state|certificates" $W/aside.out
fi

# 2b. --live: the block whose bank hash differs comes with what went into the hash and every account it changed
madeOf=$(grep -A4 "^slot 445: [0-9]* transactions" $W/alone.out | grep -c "^  made of: parent bank hash .*, signatures [0-9]*, last blockhash .*, accounts lattice hash checksum ")
changedLines=$(grep -c "^changed " $W/alone.out)
if [ "$madeOf" = 1 ] && [ "$changedLines" -gt 0 ] && grep -q "^  epoch [0-9]*, block height [0-9]*, parent slot 444" $W/alone.out; then
  ok "--live: 445's bank hash parts and its $changedLines changed accounts are printed"
else
  bad "--live: 445's evidence (made of: $madeOf, changed lines: $changedLines)"; grep -A4 "^slot 445: [0-9]* transactions" $W/alone.out
fi

# 3. offline, --follow
offline follow --follow
if [ $code -eq 0 ] && [ "$(said follow 445)" = "(differs)" ] && [ "$(said follow 446)" = MATCH ] \
    && [ "$(tr '\n' ',' < $W/follow.heard)" = "445 NOT VALID,446 valid," ]; then
  ok "offline, --follow: 445 differs and is told not valid, 446 matches on 445's footer"
else
  bad "offline, --follow (exit $code; 445 $(said follow 445), 446 $(said follow 446); heard: $(tr '\n' ',' < $W/follow.heard))"
fi

# 4. offline, without --follow
offline plain
if [ $code -eq 0 ] && [ "$(said plain 445)" = "(differs)" ] && [ "$(said plain 446)" = "(differs)" ] \
    && [ "$(tr '\n' ',' < $W/plain.heard)" = "445 NOT VALID,446 NOT VALID," ]; then
  ok "offline, without --follow: 445 and 446 differ"
else
  bad "offline, without --follow (exit $code; 445 $(said plain 445), 446 $(said plain 446); heard: $(tr '\n' ',' < $W/plain.heard))"
fi

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
