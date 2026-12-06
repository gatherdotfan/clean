import GossipTile

/-! The `SnapshotHashes` gossip record (Agave's `crds_data.rs`): the full snapshot a node announces and the
incremental snapshots on it, of which Agave puts in only its newest (`SnapshotGossipManager`). The client
keeps the newest incremental above the full snapshot's slot (`Crds.incrementalSnapshot`). -/

def putU64 (b : ByteArray) (v : UInt64) : ByteArray := Wire.putU64 b v

def hashOf (n : Nat) : ByteArray := Id.run do
  let mut h := ByteArray.emptyWithCapacity 32
  for k in [0:32] do
    h := h.push (n * 7 + k).toUInt8
  return h

/-- The record's data: kind, origin, full (slot, hash), the incrementals, wallclock. -/
def recordWithHash (full : UInt64) (incrementals : Array UInt64) (fullHash : Nat) : ByteArray := Id.run do
  let mut b := Wire.putU32 ByteArray.empty 10
  for _ in [0:32] do
    b := b.push 9
  b := putU64 b full ++ hashOf fullHash
  b := putU64 b incrementals.size.toUInt64
  let mut k := 0
  for slot in incrementals do
    b := putU64 b slot ++ hashOf (k + 2)
    k := k + 1
  return putU64 b 1234567

def record (full : UInt64) (incrementals : Array UInt64) : ByteArray :=
  recordWithHash full incrementals 1

def describe (name : String) (b : ByteArray) : IO Unit := do
  let info := Crds.scan b 0
  let (incr, at_) := Crds.incrementalSnapshot b info.body
  let hashIs := if incr == 0 then "-" else toString (b.extract at_ (at_ + 32) == hashOf ((at_ - info.body - 88) / 40 + 2))
  IO.println s!"{name}: kind {info.kind}, ends at the record's end {info.stop == b.size}, full {Crds.fullSnapshotSlot b info.body}, newest slot {Crds.snapshotSlot b info.body}, incremental {incr} (its hash found: {hashIs})"

def allZeroIncrHash (nodes : Nodes) : Bool := Id.run do
  for i in [0:4] do
    if nodes.get 0 (Nodes.fIncrHash + i) != 0 then return false
  return true

def main : IO Unit := do
  describe "none" (record 1000 #[])
  describe "one" (record 1000 #[1100])
  describe "two" (record 1000 #[1100, 1300])
  describe "two, newest first" (record 1000 #[1300, 1100])
  describe "not above the full snapshot" (record 1000 #[1000])
  describe "below it" (record 1000 #[900])
  let r := record 1000 #[1100]
  describe "cut short" (r.extract 0 (r.size - 20))
  -- a count of incrementals larger than the bytes there are
  let mut big := record 1000 #[1100]
  big := big.extract 0 76 ++ putU64 ByteArray.empty 1000 ++ big.extract 84 big.size
  let info := Crds.scan big 0
  IO.println s!"a count of 1000: incremental {(Crds.incrementalSnapshot big info.body).1}"
  -- The gossip store receives these records after the verify tile. The same full snapshot can
  -- be announced again without its incremental, or replaced by another full hash at the same slot.
  let signatureBytes := Fast.zeroed 64 64
  let initial := (State.create 8 (Nodes.create 8)).ingest (signatureBytes ++ record 1000 #[1100])
  let repeated := initial.ingest (signatureBytes ++ record 1000 #[])
  let replaced := repeated.ingest (signatureBytes ++ recordWithHash 1000 #[] 4)
  IO.println s!"incremental on repeated full: {repeated.nodes.get 0 Nodes.fIncrSlot}"
  IO.println s!"incremental on replacement full: {replaced.nodes.get 0 Nodes.fIncrSlot}, hash cleared: {allZeroIncrHash replaced.nodes}"
