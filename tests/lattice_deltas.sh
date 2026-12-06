#!/bin/sh
# `leansol replay --workers N --lattice-deltas` adds up the lattice hash from what each worker says its transaction
# moved it by, and hashes here only the accounts changed here (`RunReplay.latticeByDeltas`);
# `--lattice-deltas-check` works the sum out the default way too and stops at the first block where they differ.
# The bank hashes must be those of the same blocks with no workers, either way, on a replay of blocks made below
# on top of tests/snapshots/snapshot-444 (epoch 3, which turns at slot 480), such that:
#  - the first block funds 64 accounts, 8 more that are closed and made again below, and the blocks' leader (so
#    that the fees it is paid at each block's end, here, land on an account the transactions change too);
#  - each block after it has transfers among the 64, a quarter of them to one of four busy accounts (changed by
#    many transactions in a block, on more than one worker); some that fail (more lamports than there are),
#    still paying their fee; some to the leader; some naming the SlotHashes sysvar besides, which makes their
#    message to a worker large; and one of the 8 emptied to 0 lamports (gone) and later in the same block made
#    again;
#  - and they cross the epoch's turn (rewards, stakes, sysvars: all changed here), a few blocks past it.
# Run with and without --lattice-deltas and --lattice-deltas-check; with `--send-most 1` (every transaction run
# here, with the workers on) and `--send-most 8192` (those naming the sysvar run here, the rest on the workers).
# No signature is made (`--signatures 0`); with `--timing`, for the phases lines that say where transactions ran.
#
#   tests/lattice_deltas.sh      (needs build/leanc and build/leansol)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
mkdir -p build/tests
W=$(mktemp -d build/tests/lattice-deltas.XXXXXX)
BLOCKS=42
cat > $W/gen.lean <<'EOF'
import Solana.Snapshot
import Solana.Block
import Solana.Bank
import Sys

/-! Blocks of transfers on top of a loaded store (see tests/lattice_deltas.sh):

    gen STORE OUT BLOCKS TRANSACTIONS

writes OUT/SLOT.block for the BLOCKS slots after the store's, the first funding the accounts, each of the
others with TRANSACTIONS transfers among them, and an account emptied and made again. Nothing is signed. -/

def account (i : Nat) : ByteArray := Ed25519.publicKey (Sha256.hash s!"lattice-deltas {i}".toUTF8)

def closer (j : Nat) : ByteArray := Ed25519.publicKey (Sha256.hash s!"lattice-deltas closer {j}".toUTF8)

/-- `lamports` from `from_` to `to`, paid for by `payer`, naming `extra` (read only) besides. -/
def transferBy (payer from_ to : ByteArray) (lamports : UInt64) (extra : Array ByteArray) (blockhash : ByteArray) : ByteArray := Id.run do
  let mut metas : Array Tx.Key := #[⟨from_, true, true⟩, ⟨to, false, true⟩]
  for k in extra do
    metas := metas.push ⟨k, false, false⟩
  let ix : Tx.Instruction := ⟨Sbpf.systemProgram, metas, Wire.putU64 (Wire.putU32 ByteArray.empty 2) lamports⟩
  return (Tx.sign (Tx.compile payer #[ix] blockhash) #[]).serialize

def transfer (from_ to : ByteArray) (lamports : UInt64) (blockhash : ByteArray) : ByteArray :=
  transferBy from_ from_ to lamports #[] blockhash

/-- The next of a sequence of numbers (splitmix64). -/
def mix (x : UInt64) : UInt64 :=
  let z := (x ^^^ (x >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

def number (s : String) : Nat := Id.run do
  let mut n := 0
  for c in s.toUTF8 do
    if c >= 48 && c <= 57 then
      n := 10 * n + (c - 48).toNat
  return n

def main : IO Unit := do
  let store ← Sys.arg 1
  let out ← Sys.arg 2
  let blocks := number (← Sys.arg 3)
  let count := number (← Sys.arg 4)
  let manifest := Snapshot.parse (← Sys.readFile s!"{store}/manifest.bin" 0x10000000)
  if manifest.error != "" || manifest.blockhash.size != 32 || manifest.leader.size != 32 then
    IO.println s!"{store}/manifest.bin: {manifest.error}"
    Sys.exit 1
  let seed := Sha256.hash "lattice-deltas leader".toUTF8
  let key := Ed25519.publicKey seed
  let zeros := Sbpf.zeros ByteArray.empty 32
  let mut parent := manifest.slot
  let mut parentId := if manifest.blockId.size == 32 then manifest.blockId else zeros
  let mut hash := manifest.blockhash
  let mut root := zeros
  let mut r : UInt64 := 11
  let mut sent : UInt64 := 0
  -- (what each of the 8 closers holds)
  let mut held : Array UInt64 := Array.replicate 8 2000000
  for b in [1:blocks + 1] do
    let slot := manifest.slot + b.toUInt64
    let mut txs : Array ByteArray := Array.emptyWithCapacity (count + 2)
    if b == 1 then
      for i in [0:64] do
        txs := txs.push (transfer manifest.leader (account i) 100000000 manifest.blockhash)
      for j in [0:8] do
        txs := txs.push (transfer manifest.leader (closer j) 2000000 manifest.blockhash)
      txs := txs.push (transfer manifest.leader key 100000000 manifest.blockhash)
    else
      let j := b % 8
      for k in [0:count] do
        r := mix r
        let p := (r % 64).toNat
        r := mix r
        let kind := r % 16
        let q := if kind < 4 then ((r >>> 8) % 4).toNat else ((r >>> 8) % 63).toNat
        let to := account (if q == p then (p + 1) % 64 else q)
        sent := sent + 1
        if k == count / 4 then
          -- (closer j emptied, paid for by account p: it is gone after)
          txs := txs.push (transferBy (account p) (closer j) (account 5) (held[j]!) #[] manifest.blockhash)
        else if k == 3 * count / 4 then
          -- (and made again)
          let again := 1500000 + b.toUInt64
          txs := txs.push (transfer (account p) (closer j) again manifest.blockhash)
          held := held.set! j again
        else if kind == 4 then
          -- (more than it holds: fails, but its fee is paid)
          txs := txs.push (transfer (account p) to (1000000000000000 + sent) manifest.blockhash)
        else if kind == 5 then
          txs := txs.push (transfer (account p) key sent manifest.blockhash)
        else if kind == 6 then
          txs := txs.push (transferBy (account p) (account p) to sent #[Sbpf.slotHashesSysvar] manifest.blockhash)
        else
          txs := txs.push (transfer (account p) to sent manifest.blockhash)
    let mut groups : Array (Array ByteArray) := Array.emptyWithCapacity (txs.size / 64 + 1)
    for h : k in [0:txs.size] do
      if k % 64 == 0 then
        groups := groups.push (Array.emptyWithCapacity 64)
      if hg : 0 < groups.size then
        groups := groups.set (groups.size - 1) ((groups[groups.size - 1]'(by omega)).push txs[k]) (by omega)
    let (batch, last) := Block.entries hash groups
    let footer := Block.footer zeros (1800000000000000000 + 400000000 * slot) "lattice-deltas".toUTF8 ((ByteArray.empty.push 0 |>.push 0).push 0)
    let (shreds, blockhash) := Block.make seed key slot parent 1 root last #[Block.header parent parentId, batch, footer]
    let mut data : Array ByteArray := Array.emptyWithCapacity shreds.size
    for s in shreds do
      if (Shred.parse s).isData then
        data := data.push s
    let mut file := "LSBLOCK1".toUTF8 ++ key ++ zeros ++ zeros
    for s in data do
      file := file ++ s
    if !(← Sys.writeFileAtomic s!"{out}/{slot}.block" file) then
      IO.println s!"cannot write {out}/{slot}.block"
      Sys.exit 1
    parentId := Block.id data parent parentId
    root := if h : 0 < data.size then Block.rootOf data[data.size - 1] else zeros
    hash := blockhash
    parent := slot
  IO.println s!"{blocks} blocks after slot {manifest.slot}"
EOF
fail=0
pass=0
if ! build/leanc -I rt -I lib -o $W/gen $W/gen.lean 2> $W/gen.err; then
  echo "FAIL  the blocks could not be made"; cat $W/gen.err; exit 1
fi
$B snapshot --file tests/snapshots/snapshot-444-*.tar.zst --accounts $W/store --one-process --workers 1 \
  --nodes 127.0.0.1:9 > $W/load.out 2>&1 || { echo "FAIL  the snapshot does not load"; cat $W/load.out; exit 1; }
mkdir $W/blocks
$W/gen $W/store $W/blocks $BLOCKS 48 > $W/gen.out || { echo "FAIL  the blocks could not be made"; cat $W/gen.out; exit 1; }
# run NAME FLAGS...: a replay of the blocks, its output in $W/NAME.out and how it ended in $W/NAME.exit
run() {
  name=$1; shift
  timeout 600 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --signatures 0 --timing "$@" > $W/$name.out 2>&1
  echo $? > $W/$name.exit
}
run w0
run w3 --workers 3
run w3d --workers 3 --lattice-deltas
run w3c --workers 3 --lattice-deltas-check
run w1c --workers 1 --lattice-deltas-check
run w3c1 --workers 3 --lattice-deltas-check --send-most 1
run w3cm --workers 3 --lattice-deltas-check --send-most 8192

# check NAME CONDITION...: passes if the condition (a shell test) holds
check() {
  name=$1; shift
  if "$@"; then pass=$((pass + 1)); else echo "FAIL  $name"; fail=$((fail + 1)); fi
}
hashes() { grep '^  bank hash' "$1"; }
# here, on: the transactions run here and on the workers, added up over the phases lines
here() { sed -nE 's/.*; ([0-9]+) transactions run here, .*/\1/p' "$1" | awk '{s += $1} END {print s + 0}'; }
on() { sed -nE 's/.* ([0-9]+) on the workers, who took .*/\1/p' "$1" | awk '{s += $1} END {print s + 0}'; }
failed=$(sed -nE 's/^slot [0-9]+: [0-9]+ transactions \(([0-9]+) failed\).*/\1/p' $W/w0.out | awk '{s += $1} END {print s + 0}')
executed() { grep -oE '^slot [0-9]+: [0-9]+ transactions \([0-9]+ failed\)' "$1"; }
check "the blocks are executed without workers ($(executed $W/w0.out | grep -c .) of $BLOCKS), some transactions failing ($failed)" \
  [ "$(cat $W/w0.exit)" = 0 -a "$(executed $W/w0.out | grep -c .)" = $BLOCKS -a "$failed" -gt 0 ]
check "the blocks cross the epoch's turn, its rewards paid after" \
  [ "$(grep -c '^slot 480: epoch 4 begins' $W/w0.out)" = 1 -a "$(grep -c '^slot 4[89][0-9]: stake rewards of epoch 3' $W/w0.out)" -gt 0 ]
for t in w3 w3d w3c w1c w3c1 w3cm; do
  check "$t: ends well ($(cat $W/$t.exit)), saying nothing of the lattice hash differing" \
    [ "$(cat $W/$t.exit)" = 0 -a "$(grep -cE 'the lattice hash added up|adds to the lattice hash|says nothing of the lattice hash' $W/$t.out)" = 0 ]
  check "$t: the bank hashes are those without workers" [ -n "$(hashes $W/w0.out)" -a "$(hashes $W/$t.out)" = "$(hashes $W/w0.out)" ]
  check "$t: every block is executed, as many failing as without workers" \
    [ "$(executed $W/$t.out)" = "$(executed $W/w0.out)" ]
done
check "with --lattice-deltas, transactions ran on the workers ($(on $W/w3d.out); $(here $W/w3d.out) here)" [ "$(on $W/w3d.out)" -gt 0 ]
check "with --send-most 1, every transaction ran here ($(here $W/w3c1.out); $(on $W/w3c1.out) on the workers)" \
  [ "$(on $W/w3c1.out)" = 0 -a "$(here $W/w3c1.out)" -gt 0 ]
check "with --send-most 8192, more ran here ($(here $W/w3cm.out)) than with no bound ($(here $W/w3c.out)), and some on the workers ($(on $W/w3cm.out))" \
  [ "$(here $W/w3cm.out)" -gt "$(here $W/w3c.out)" -a "$(on $W/w3cm.out)" -gt 0 ]
# a value --send-most does not take is refused, before anything is read
check "--send-most x is refused" sh -c "! timeout 60 $B replay --state $W/no-such-store --blocks $W/blocks --send-most x > $W/refused.out 2>&1 && grep -q -- '--send-most takes' $W/refused.out"

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
