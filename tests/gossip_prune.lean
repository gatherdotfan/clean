import Solana.Table
import Crypto.Sha256

/-! The gossip tile's node table lets go of nodes not heard from lately (`Nodes.prune`). The tile takes
no new node into a full table, and before this nothing ever left it. -/

def key (k : Nat) : ByteArray := Sha256.hash s!"node {k}".toUTF8

/-- A table of `cap` rows holding nodes `0 .. n`, node `k` last heard from at 1000 + k if `k < recent`
and at 900000 (a time far ahead) otherwise; its address is 1000 + k. -/
def table (cap n recent : Nat) : Nodes := Id.run do
  let mut t := Nodes.create cap
  for k in [0:n] do
    let row := t.count
    t := t.append (key k) 0
    t := t.set row Nodes.fWallclock (if k < recent then (1000 + k).toUInt64 else 900000)
    t := t.set row Nodes.fAddr (k.toUInt64 + 1000)
  return t

/-- Whether node `k` is in `t` with its own address. -/
def holds (t : Nodes) (k : Nat) : Bool :=
  let row := t.find (key k) 0
  row != Nodes.notFound && t.get row Nodes.fAddr == k.toUInt64 + 1000

/-- How many of nodes `0 .. n` are in `t`, and whether they are just those from `lo` to below `hi`. -/
def found (t : Nodes) (n lo hi : Nat) : Nat × Bool := Id.run do
  let mut kept := 0
  let mut right := true
  for k in [0:n] do
    let there := holds t k
    if there then
      kept := kept + 1
    right := right && there == (k >= lo && k < hi)
  return (kept, right)

def main : IO Unit := do
  let full := table 64 64 64
  -- (the tile adds a node only while `count < capacity`)
  IO.println s!"{full.count} of {full.capacity} rows taken: full {full.count == full.capacity}"
  -- 60 nodes: 40 heard from at 1000 + k, 20 that claim a time far ahead
  let t := table 64 60 40
  -- those heard from at 1010 or later, and not after 2000, stay, with what was known of them
  let p := t.prune 1010 2000
  let (kept, right) := found p 60 10 40
  IO.println s!"after letting go of the stale and those ahead: {p.count} rows, {kept} found with their own address, just those heard from in time: {right}"
  let q := p.append (key 999) 0
  IO.println s!"then a new node: {q.count} of {q.capacity} rows, and it is found: {q.find (key 999) 0 != Nodes.notFound}"
  let none_ := t.prune 5000 6000
  let all := t.prune 0 1000000
  let (allKept, allRight) := found all 60 0 60
  IO.println s!"none in time: {none_.count} rows; all in time: {all.count} rows, {allKept} found: {allRight}"
