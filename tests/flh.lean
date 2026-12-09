import Solana.Block
import Solana.Features
import Encoding.Base58

/-! Fast leader handover (SIMD-0337; Agave's `alpenglow_fast_leader_handover`): the first block of a window
may switch parents with an `UpdateParent` marker. The block is then what follows the marker, on the parent it
names: the prefix stays in the shreds and in the block's id (whose last leaf names the new parent), but is
neither executed nor checked, and a prefix that fails is forgiven. The marker must start a set of shreds, be
the only one, be in the first slot of a window, and name an earlier parent than the shreds, or another block
of the same slot (Agave 4.4.2: `runtime/src/block_component_processor.rs`, `ledger/src/blockstore.rs`
`ParentInfo`, `core/src/replay_stage/update_parent.rs`, `turbine/src/broadcast_stage/standard_broadcast_run.rs`).

Blocks are made here as a leader makes them (`Block.make`), with the marker as a piece of its own, as Agave's
broadcast cuts each block component into sets of its own. -/

def seed (s : String) : ByteArray := Sha256.hash s.toUTF8
def key (s : String) : ByteArray := Ed25519.publicKey (seed s)
def u32le (v : UInt64) : ByteArray := Wire.putU32 ByteArray.empty v
def u64le (v : UInt64) : ByteArray := Wire.putU64 ByteArray.empty v
def two (a b : UInt8) : ByteArray := (ByteArray.empty.push a).push b

/-- `p` sends `n` lamports to `to`, naming `hash`, signed by `p` (or, with `bad`, by someone else). -/
def transfer (p to : String) (n : UInt64) (hash : ByteArray) (bad : Bool) : ByteArray :=
  let m : Tx.Message := ⟨false, 1, 0, 1, #[key p, key to, Sbpf.systemProgram], hash, #[⟨2, two 0 1, u32le 2 ++ u64le n⟩],
    #[], false, ByteArray.empty⟩
  let msg := m.serialize
  let signer := if bad then "someone else" else p
  (ByteArray.empty.push 1) ++ Ed25519.sign (seed signer) (key signer) msg ++ msg

def leaderSeed : ByteArray := seed "the leader"
def leader : ByteArray := key "the leader"

/-- The parent the shreds name (its blockhash, id and last root), and the parent the marker names. -/
def shredParent : UInt64 := 1003
def hashA : ByteArray := seed "block 1003's blockhash"
def idA : ByteArray := seed "block 1003's id"
def rootA : ByteArray := seed "block 1003's last root"
def newParent : UInt64 := 1001
def hashB : ByteArray := seed "block 1001's blockhash"
def idB : ByteArray := seed "block 1001's id"
def bankHash : ByteArray := seed "the bank hash"

/-- The data shreds of `shreds`. -/
def dataOf (shreds : Array ByteArray) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity shreds.size
  for p in shreds do
    if (Shred.parse p).isData then
      out := out.push p
  return out

/-- A block of `slot` on 1003 (as its shreds and header say), with `prefix` (entries) and then, if `marker` is
not empty, that piece and `post` entries after; the footer, and the tick. Each entry batch is chained from the
hash given with it. -/
def blockOf (slot : UInt64) (prefixFrom : ByteArray) (prefixGroups : Array (Array ByteArray)) (markers : Array ByteArray)
    (postFrom : ByteArray) (postGroups : Array (Array ByteArray)) : Array ByteArray := Id.run do
  let (head, h1) := Block.entries prefixFrom prefixGroups
  let mut pieces : Array ByteArray := #[Block.header shredParent idA, head]
  let mut last := h1
  for m in markers do
    pieces := pieces.push m
  if markers.size != 0 then
    let (post, h2) := Block.entries postFrom postGroups
    pieces := pieces.push post
    last := h2
  pieces := pieces.push (Block.footer bankHash 1700000000000000000 "a test".toUTF8 ((ByteArray.empty.push 0 |>.push 0).push 0))
  let (shreds, _) := Block.make leaderSeed leader slot shredParent 7 rootA last pieces
  return dataOf shreds

def say (r : Block.Report) : String :=
  if r.error != "" then s!"INVALID: {r.error}"
  else s!"valid: on slot {r.parentSlot} ({if r.parentId == idB then "1001's id" else if r.parentId == idA then "1003's id" else "another id"}), {r.transactions} transactions checked, marker at shred {r.update}, linked {r.linked}"

def tx1 : ByteArray := transfer "alice" "bob" 1 hashA false
def tx2 : ByteArray := transfer "alice" "carol" 2 hashA false
def tx3 : ByteArray := transfer "dave" "erin" 3 hashB false

def main : IO Unit := do
  IO.println "-- a block that switches from 1003 to 1001"
  let up := Block.updateParent newParent idB
  let flh := blockOf 1004 hashA #[#[tx1], #[tx2]] #[up] hashB #[#[tx3], #[]]
  let r := Block.verify flh leader 0 hashA rootA
  IO.println s!"checked with 1003's blockhash and root: {say r}"
  IO.println s!"its first entry after the marker follows 1001's blockhash: {Block.followsUpdated hashB r.firstCount r.firstMixin r.firstHash}; 1003's: {Block.followsUpdated hashA r.firstCount r.firstMixin r.firstHash}"
  IO.println s!"its first set still names 1003's last root: {r.firstChained == rootA}"
  let c := Block.contents flh
  IO.println s!"to execute: {c.transactions.size} transaction(s) ({if c.transactions.size == 1 && c.transactions[0]!.message.blockhash == hashB then "the one after the marker" else "NOT the one after the marker"}), on slot {Block.parentOf flh c} ({if c.parentId == idB then "1001's id" else "another id"}), footer's bank hash {c.bankHash == bankHash}, blockhash {c.blockhash == r.blockhash}{if c.error == "" then "" else s!", ERROR {c.error}"}"
  let id := Block.id flh newParent idB
  IO.println s!"its id names 1001 in its last leaf: {Base58.encode id}; with 1003 instead it would be another: {Block.id flh shredParent idA != id}"
  -- checked as its shreds come (`entriesFrom` a stretch at a time, as `Follow.finish` does), then the rest
  let first := Shred.parse flh[0]!
  let mut pre := Block.Progress.none
  let mut stretches := 0
  let mut done := 0
  for h : i in [0:flh.size] do
    if (Shred.parse flh[i]).flags &&& Shred.flagDataComplete != 0 && i + 1 < flh.size then
      pre := Block.entriesFrom flh (i + 1) pre first
      done := i + 1
      stretches := stretches + 1
  let streamed := Block.verifyFrom flh leader 0 hashA rootA true pre
  IO.println s!"checked a batch at a time ({stretches} batches before the last): {say streamed}; the same report: {streamed.error == r.error && streamed.parentSlot == r.parentSlot && streamed.firstHash == r.firstHash && streamed.blockhash == r.blockhash && streamed.update == r.update}"

  IO.println "-- what comes before the marker is not checked"
  let badSig := transfer "alice" "bob" 1 hashA true
  let wrongChain := blockOf 1004 (seed "not 1003's blockhash") #[#[tx1]] #[up] hashB #[#[tx3]]
  IO.println s!"a prefix that does not follow 1003: {say (Block.verify wrongChain leader 0 hashA rootA)}"
  let badPrefix := blockOf 1004 hashA #[#[badSig]] #[up] hashB #[#[tx3]]
  IO.println s!"a prefix with a bad signature: {say (Block.verify badPrefix leader 0 hashA rootA)}"
  IO.println s!"  (to execute: {(Block.contents badPrefix).transactions.size} transaction(s){if (Block.contents badPrefix).error == "" then "" else s!", ERROR {(Block.contents badPrefix).error}"})"
  -- an unparsable prefix: a batch that says it has more entries than it holds
  let junk := Block.make leaderSeed leader 1004 shredParent 7 rootA (Block.entries hashB #[#[tx3]]).2
    #[Block.header shredParent idA, u64le 5 ++ seed "junk", up, (Block.entries hashB #[#[tx3]]).1,
      Block.footer bankHash 1700000000000000000 "a test".toUTF8 ((ByteArray.empty.push 0 |>.push 0).push 0)]
  let junkData := dataOf junk.1
  IO.println s!"a prefix that does not parse: {say (Block.verify junkData leader 0 hashA rootA)}"
  IO.println s!"  (to execute: {(Block.contents junkData).transactions.size} transaction(s){if (Block.contents junkData).error == "" then "" else s!", ERROR {(Block.contents junkData).error}"})"
  IO.println "-- without a marker, the same failures fail the block"
  let plainBad := blockOf 1004 hashA #[#[badSig]] #[] hashB #[]
  IO.println s!"a bad signature: {say (Block.verify plainBad leader 0 hashA rootA)}"
  let plainWrong := blockOf 1004 (seed "not 1003's blockhash") #[#[tx1]] #[] hashB #[]
  IO.println s!"not following 1003: {say (Block.verify plainWrong leader 0 hashA rootA)}"
  IO.println s!"  (in slot 1005, not the first of a window, the same: {say (Block.verify (blockOf 1005 (seed "not 1003's blockhash") #[#[tx1]] #[] hashB #[]) leader 0 hashA rootA)})"
  let plain := blockOf 1004 hashA #[#[tx1], #[tx2]] #[] hashB #[]
  IO.println s!"and a good one: {say (Block.verify plain leader 0 hashA rootA)}; to execute {(Block.contents plain).transactions.size} transactions on slot {Block.parentOf plain (Block.contents plain)}"

  IO.println "-- where the marker may not be"
  IO.println s!"slot 1005 (the second of its window): {say (Block.verify (blockOf 1005 hashA #[#[tx1]] #[up] hashB #[#[tx3]]) leader 0 hashA rootA)}"
  IO.println s!"  (to execute: {(Block.contents (blockOf 1005 hashA #[#[tx1]] #[up] hashB #[#[tx3]])).error})"
  IO.println s!"two markers: {say (Block.verify (blockOf 1004 hashA #[#[tx1]] #[up, Block.updateParent 1000 (seed "block 1000's id")] hashB #[#[tx3]]) leader 0 hashA rootA)}"
  IO.println s!"the header's own parent: {say (Block.verify (blockOf 1004 hashA #[#[tx1]] #[Block.updateParent shredParent idA] hashB #[#[tx3]]) leader 0 hashA rootA)}"
  IO.println s!"another block of the header's slot: {say (Block.verify (blockOf 1004 hashA #[#[tx1]] #[Block.updateParent shredParent idB] hashB #[#[tx3]]) leader 0 hashA rootA)}"
  IO.println s!"a later slot than the shreds name (slot 1008 on 1003, switching to 1005): {say (Block.verify (blockOf 1008 hashA #[#[tx1]] #[Block.updateParent 1005 idB] hashB #[#[tx3]]) leader 0 hashA rootA)}"
  IO.println s!"the block's own slot: {say (Block.verify (blockOf 1004 hashA #[#[tx1]] #[Block.updateParent 1004 idB] hashB #[#[tx3]]) leader 0 hashA rootA)}"
  let header := Shred.parse flh[0]!
  IO.println s!"not at the start of a set (shred 33): {Block.updateWhy header 33 up 41 0 idA}"
  IO.println s!"at shred 0, where the header goes: {Block.updateWhy header 0 up 41 0 ByteArray.empty}"
  IO.println s!"too short: {Block.updateWhy header 64 (up.extract 0 40) 27 0 idA}"

  IO.println "-- the feature, by either key"
  IO.println s!"keys: {Features.ids[Features.fastLeaderHandover]!} (Agave 4.5), {Features.ids[Features.fastLeaderHandover44]!} (Agave 4.4)"
  IO.println s!"on by the first: {Features.handover (Features.bit Features.fastLeaderHandover)}; by the second: {Features.handover (Features.bit Features.fastLeaderHandover44)}; by neither: {Features.handover (Features.bit Features.sha512)}"
  IO.println s!"among the features the executor stops at: {Features.has Features.missing Features.fastLeaderHandover || Features.has Features.missing Features.fastLeaderHandover44}"
