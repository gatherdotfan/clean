import Solana.Turbine
import Encoding.Base58

/-! The turbine tree of a slot in an epoch the snapshot records, built from the manifest's stakes
(`LeaderSchedule.treeStakes`), as Agave's retransmit builds it from the bank's `epoch_stakes` of the slot's epoch.
It must be the very tree the executor's file of the same epoch gives: the same nodes in the same order, and so
the same root and the same nodes each sends to, for every shred. The manifest lists vote accounts in its own
order (Agave's are a HashMap's), so here they come in the opposite order to the file's; the tree must not care.

`tests/blocks/stakes-1100.bin` holds mainnet's epoch 1100 as the executor left it. -/

def reversed (e : Snapshot.EpochStakes) : Snapshot.EpochStakes := Id.run do
  let mut out : Array Snapshot.Voter := Array.emptyWithCapacity e.voters.size
  for k in [0:e.voters.size] do
    out := out.push e.voters[e.voters.size - 1 - k]!
  return { e with voters := out }

def small (epoch : UInt64) (stake : UInt64) : Snapshot.EpochStakes := Id.run do
  let mut key := ByteArray.emptyWithCapacity 32
  for _ in [0:32] do
    key := key.push epoch.toUInt8
  return ⟨epoch, stake, #[⟨key, key, stake, ByteArray.empty, ByteArray.empty, 0⟩]⟩

def same (a b : Array Snapshot.Voter) : Bool := Id.run do
  if a.size != b.size then
    return false
  for h : k in [0:a.size] do
    if a[k].vote != b[k]!.vote || a[k].stake != b[k]!.stake then
      return false
  return true

def sameNat (a b : Array Nat) : Bool := Id.run do
  if a.size != b.size then
    return false
  for h : k in [0:a.size] do
    if a[k] != b[k]! then
      return false
  return true

def list (xs : Array Nat) : String := Id.run do
  let mut out := ""
  for x in xs do
    out := out ++ (if out == "" then "" else " ") ++ toString x
  return out

def votersOf (r : String × Option Snapshot.EpochStakes) : Array Snapshot.Voter :=
  match r.2 with
  | some e => e.voters
  | none => Array.emptyWithCapacity 0

def say (what : String) (r : String × Option Snapshot.EpochStakes) : IO Unit :=
  match r.2 with
  | some e => IO.println s!"{what}: epoch {e.epoch}, {e.voters.size} vote accounts, total {e.total}"
  | none => IO.println s!"{what}: none ({if r.1 == "" then "nothing wrong" else r.1})"

def main : IO Unit := do
  let file ← IO.FS.readBinFile "tests/blocks/stakes-1100.bin"
  let manifest := #[small 1099 5, reversed (Snapshot.EpochStakes.ofBytes file), small 1101 7]
  -- the manifest's stakes of epoch 1100, with no file of it (as for a snapshot's own epochs: ENOENT, 2)
  let fromManifest := LeaderSchedule.treeStakes manifest 1100 2 ByteArray.empty
  -- and the executor's file of it, with no manifest
  let fromFile := LeaderSchedule.treeStakes #[] 1100 0 file
  say "from the manifest" fromManifest
  say "from the file" fromFile
  let a := Turbine.nodes (votersOf fromManifest)
  let b := Turbine.nodes (votersOf fromFile)
  IO.println s!"staked nodes in turbine order: {a.size} and {b.size}, the same nodes in the same order: {same a b}"
  if h : 2 < a.size then
    IO.println s!"the first three: {Base58.encode a[0].vote} {Base58.encode a[1].vote} {Base58.encode a[2].vote}"
  -- every shred's tree: the root and the nodes it sends to, for shreds of a few leaders and indexes
  let mut agree := 0
  let mut shown := false
  for li in [0:4] do
    let leaderAt := li * 37 % a.size
    let leader := a[leaderAt]!.vote
    for index in [0:16] do
      let r := Turbine.rng leader (365000000 + li.toUInt64) (index % 2 == 0) index.toUInt64 true
      let ta := Turbine.tree a leaderAt r 201
      let tb := Turbine.tree b leaderAt r 201
      if sameNat ta tb then
        agree := agree + 1
      if !shown then
        shown := true
        let mut first : Array Nat := Array.emptyWithCapacity 6
        for h : i in [0:min 6 ta.size] do
          first := first.push ta[i]!
        IO.println s!"a shred's root and the first nodes it sends to: {list first}"
  IO.println s!"trees of 64 shreds, the same from either: {agree} of 64"
  -- which source: the manifest's for an epoch it records, whatever the file says
  let cut := file.extract 0 (file.size - 100)
  say "epoch 1100, in the manifest, its file cut short" (LeaderSchedule.treeStakes manifest 1100 0 cut)
  say "epoch 1101, in the manifest" (LeaderSchedule.treeStakes manifest 1101 2 ByteArray.empty)
  -- else only the file's, whole and of that epoch
  say "epoch 1100, not in the manifest, no file" (LeaderSchedule.treeStakes #[small 1099 5] 1100 2 ByteArray.empty)
  say "epoch 1100, not in the manifest, its file cut short" (LeaderSchedule.treeStakes #[small 1099 5] 1100 0 cut)
  say "epoch 1100, not in the manifest, a file that cannot be read" (LeaderSchedule.treeStakes #[small 1099 5] 1100 21 ByteArray.empty)
  say "epoch 1102, not in the manifest, epoch 1100's file" (LeaderSchedule.treeStakes manifest 1102 0 file)
