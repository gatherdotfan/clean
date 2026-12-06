#!/bin/sh
# `leansol replay --workers N` says, after each `phases` line, how the workers spent the interval: the
# `workers` line (`RunReplay.Phase.workersLine`). Here it must be there, read as it should, and agree with the
# `phases` line before it, on a replay of blocks of transfers made below on top of tests/snapshots/snapshot-444:
#  - the first block: the store's last leader (who has lamports) funds 64 accounts made up here, one after
#    another (each transfer waits for the one before);
#  - then blocks of transfers among those accounts, a quarter of them to one of four busy accounts, so that
#    some wait for others and some are sent ahead to the worker those went to.
# Run again with `--worker-spin-us 0` (workers that sleep between transactions), and with `--dispatch 7` (every
# way of picking what to send next: `Parallel.choose`): the hashes must be the same.
# No signature is made (`--signatures 0`). With three workers every transaction is answered once, and was
# sent either behind others or to an empty worker: the answers add up to what `phases` says ran on the
# workers. The bank hashes must be those of the same blocks executed with no workers.
#
#   tests/replay_workers.sh      (needs build/leanc and build/leansol)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
mkdir -p build/tests
W=$(mktemp -d build/tests/replay-workers.XXXXXX)
BLOCKS=6
cat > $W/gen.lean <<'EOF'
import Solana.Snapshot
import Solana.Block
import Solana.Bank
import Sys

/-! Blocks of transfers on top of a loaded store (see tests/replay_workers.sh):

    gen STORE OUT BLOCKS TRANSACTIONS

writes OUT/SLOT.block for the BLOCKS slots after the store's, the first funding the accounts, each of the
others with TRANSACTIONS transfers among them. Nothing is signed. -/

def account (i : Nat) : ByteArray := Ed25519.publicKey (Sha256.hash s!"replay-workers {i}".toUTF8)

def transfer (from_ to : ByteArray) (lamports : UInt64) (blockhash : ByteArray) : ByteArray :=
  let ix : Tx.Instruction := ⟨Sbpf.systemProgram, #[⟨from_, true, true⟩, ⟨to, false, true⟩],
    Wire.putU64 (Wire.putU32 ByteArray.empty 2) lamports⟩
  (Tx.sign (Tx.compile from_ #[ix] blockhash) #[]).serialize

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
  let seed := Sha256.hash "replay-workers leader".toUTF8
  let key := Ed25519.publicKey seed
  let zeros := Sbpf.zeros ByteArray.empty 32
  let mut parent := manifest.slot
  let mut parentId := if manifest.blockId.size == 32 then manifest.blockId else zeros
  let mut hash := manifest.blockhash
  let mut root := zeros
  let mut r : UInt64 := 7
  let mut sent : UInt64 := 0
  for b in [1:blocks + 1] do
    let slot := manifest.slot + b.toUInt64
    let mut txs : Array ByteArray := Array.emptyWithCapacity count
    if b == 1 then
      for i in [0:64] do
        txs := txs.push (transfer manifest.leader (account i) 100000000 manifest.blockhash)
    else
      for _ in [0:count] do
        r := mix r
        let p := (r % 64).toNat
        r := mix r
        -- (a quarter to a busy account, the rest to any other)
        let q := if r % 4 == 0 then ((r >>> 8) % 4).toNat else ((r >>> 8) % 63).toNat
        let to := if q == p then (p + 1) % 64 else q
        sent := sent + 1
        txs := txs.push (transfer (account p) (account to) sent manifest.blockhash)
    let mut groups : Array (Array ByteArray) := Array.emptyWithCapacity (txs.size / 64 + 1)
    for h : k in [0:txs.size] do
      if k % 64 == 0 then
        groups := groups.push (Array.emptyWithCapacity 64)
      if hg : 0 < groups.size then
        groups := groups.set (groups.size - 1) ((groups[groups.size - 1]'(by omega)).push txs[k]) (by omega)
    let (batch, last) := Block.entries hash groups
    let footer := Block.footer zeros (1800000000000000000 + 400000000 * slot) "replay-workers".toUTF8 ((ByteArray.empty.push 0 |>.push 0).push 0)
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
$W/gen $W/store $W/blocks $BLOCKS 200 > $W/gen.out || { echo "FAIL  the blocks could not be made"; cat $W/gen.out; exit 1; }
timeout 300 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --workers 3 --timing --signatures 0 > $W/w3.out 2>&1
timeout 300 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --timing --signatures 0 > $W/w0.out 2>&1
# (and with workers that sleep as soon as they have nothing to do: each transaction wakes its worker)
timeout 300 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --workers 3 --worker-spin-us 0 --signatures 0 > $W/w3s.out 2>&1
# (and with every way of picking what to send next turned on: `--dispatch 7`)
timeout 300 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --workers 3 --dispatch 7 --timing --signatures 0 > $W/w3d.out 2>&1

# check NAME CONDITION...: passes if the condition (a shell test) holds
check() {
  name=$1; shift
  if "$@"; then pass=$((pass + 1)); else echo "FAIL  $name"; fail=$((fail + 1)); fi
}
hashes() { grep '^  bank hash' "$1"; }
check "the blocks are executed, none failing (with workers: $(grep -c '^slot' $W/w3.out), without: $(grep -c '^slot' $W/w0.out))" \
  [ "$(grep -cE '^slot [0-9]+: [0-9]+ transactions \(0 failed\)' $W/w3.out)" = $BLOCKS ]
check "the bank hashes with workers are those without" [ -n "$(hashes $W/w0.out)" -a "$(hashes $W/w3.out)" = "$(hashes $W/w0.out)" ]
check "and so are those with workers that sleep at once (--worker-spin-us 0)" [ "$(hashes $W/w3s.out)" = "$(hashes $W/w0.out)" ]
check "and those with --dispatch 7" [ "$(hashes $W/w3d.out)" = "$(hashes $W/w0.out)" ]
check "with --timing, each block says its longest run of transactions waiting one on another" \
  [ "$(grep -cE '^timing: slot [0-9]+: dispatch 7: the longest run of transactions that wait one on another is [0-9]+ of [0-9]+$' $W/w3d.out)" = $BLOCKS ]
phases=$(grep '^phases ' $W/w3.out | tail -n 1)
workers=$(grep '^workers ' $W/w3.out | tail -n 1)
F='[0-9]+\.[0-9]'
N='[0-9]+'
LINE="^workers      at ($N) waits for an answer, on average: ($F) empty, ($F) ready, ($F) blocked \(by the time waited: ($F), ($F), ($F)\); sent behind others ($N), waited ($N) us \(most ($N)\); sent to an empty worker ($N), waited ($N) us \(most ($N)\); by worker, answers: after answering us/most, next already there: count, answer to start us/most:(( w$N $N: $N/$N, $N: $N/$N)+)$"
check "the workers line reads as it should: $workers" sh -c 'printf "%s\n" "$1" | grep -qE "$2"' _ "$workers" "$LINE"
onWorkers=$(printf '%s\n' "$phases" | sed -nE 's/.* ([0-9]+) on the workers, who took .*/\1/p')
field() { printf '%s\n' "$workers" | sed -nE "s/$1/\\1/p"; }
waits=$(field "^workers +at ($N) waits.*")
behind=$(field ".*; sent behind others ($N), .*")
empty=$(field ".*; sent to an empty worker ($N), .*")
answers=$(printf '%s\n' "$workers" | sed -E 's/.*start us\/most://' | grep -oE "w$N $N:" | awk '{s += $2} END {print s + 0}')
check "transactions ran on the workers ($onWorkers), with waits for them ($waits)" [ "${onWorkers:-0}" -gt 0 -a "${waits:-0}" -gt 0 ]
check "every transaction run on a worker was answered once ($answers answers, $onWorkers run)" [ "$answers" = "$onWorkers" ]
check "and sent behind others ($behind) or to an empty worker ($empty), some each way" \
  [ "$((behind + empty))" = "$onWorkers" -a "${behind:-0}" -gt 0 -a "${empty:-0}" -gt 0 ]
# with workers, each block says where its "accounts read" went (`RunReplay.Reads.line`), after the line that gives it
K='([1-9A-HJ-NP-Za-km-z]{32,44}|-)'
READS="^timing: slot $N: accounts read: plan $F ms, sending $F ms \(accounts looked up $F ms; $N programs loaded here in $F ms, the slowest $F ms: $K, $N bytes\), waiting $F ms \(of it the footer worked out ahead $F ms, the next block $F ms\), read here $F ms; on the workers: $N programs loaded in $F ms \(the largest $K, $N bytes\), machine code grew in $N transactions taking $F ms \(most $K, $N bytes\), the longest transaction $F ms \(#$N\); every program forgotten $N times \(last by $K\), $N forgotten for the bound$"
reads=$(grep -cE "$READS" $W/w3.out)
check "every block executed with workers says where its accounts read went ($reads of $(grep -c '^slot' $W/w3.out))" \
  [ "$reads" -gt 0 -a "$reads" = "$(grep -c '^slot' $W/w3.out)" -a "$(grep -c ': accounts read: ' $W/w3.out)" = "$reads" ]
check "and not without workers" [ "$(grep -c ': accounts read: ' $W/w0.out)" = 0 ]
# and whether its footer was worked out ahead, and if not, why (`RunReplay.Footer.whyNot`)
WHY="(not tried: [^()]+(\\([^()]*\\))?|not begun: the block's loop never waited for an answer|not begun: of the block's $N waits for an answer, $N found one there at once, $N had a transaction to run here first|(a vote account|the vote reward account|the genesis certificate) it read changed in the block \\([^()]*(\\([^()]*\\)[^()]*)*\\), $K)"
AHEAD="^timing: slot $N: footer worked out ahead (yes|no: $WHY) \($N of its $N accounts sent to be hashed then\), $N hashed at the end$"
ahead=$(grep -cE "$AHEAD" $W/w3.out)
check "every block says whether its footer was worked out ahead, and if not why ($ahead of $(grep -c ': footer worked out ahead ' $W/w3.out); $(grep -c 'worked out ahead no' $W/w3.out) not)" \
  [ "$ahead" -gt 0 -a "$ahead" = "$(grep -c ': footer worked out ahead ' $W/w3.out)" -a "$ahead" = "$(grep -c '^slot' $W/w3.out)" ]
# without workers there is no such line
check "no workers line without workers" [ "$(grep -c '^workers ' $W/w0.out)" = 0 ]
# a value these options do not take is refused, before anything is read
refused() { ! timeout 60 $B replay --state $W/no-such-store --blocks $W/blocks "$@" > $W/refused.out 2>&1 && grep -q -- "$1 takes" $W/refused.out; }
check "--dispatch 8 is refused" refused --dispatch 8
check "--dispatch x is refused" refused --dispatch x
check "--worker-spin-us abc is refused" refused --worker-spin-us abc

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
