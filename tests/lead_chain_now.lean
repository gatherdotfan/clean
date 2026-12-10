import RunReplay

open RunReplay

/-! A leader's chain kept aside while a block is made final (`Chain.asNow`).

Block 1 is built on the final block 0, the leader makes block 2 on 1 and keeps its chain aside for its next
slot; then block 1 is made final (its layer settled, `descendants` taking it from the chains in the tree),
and the leader makes block 3 on the chain it kept. Blocks 2 and 3 are then made final in turn. Built on the
chain as it was kept, block 3's chain holds block 1's layer still: when 3 is final, the final world takes
block 2's layer a second time and never block 3's, so a block built on the final one reads what 3 wrote as
it was before. Built on the chain as the tree holds it now, the final world holds what 3 wrote. -/

def key (n : UInt64) : ByteArray := Sha256.hash (Wire.putU64 ByteArray.empty n)

def account (k : UInt64) (lamports : UInt64) : Sbpf.Account :=
  ⟨key k, Sbpf.systemProgram, lamports, ByteArray.empty, false⟩

/-- What a block wrote: its layer. -/
def layerOf (writes : Array Sbpf.Account) : Held := Id.run do
  let mut l := Held.empty 16
  for a in writes do
    l := l.keep a true ByteArray.empty
  return l.seal

def base : Chain :=
  ⟨0, key 1000, 0, ByteArray.empty, ByteArray.empty, #[], ByteArray.empty, ByteArray.empty, 0, 0, Sbpf.Machine.create ⟨0, 0, 0, 0, 0⟩ 200000, Snapshot.Manifest.failed "",
    ByteArray.empty, ByteArray.empty, #[], 0, ByteArray.empty, #[], #[], #[], 0, 0, #[], #[]⟩

/-- Block `slot` built on chain `c`, writing `writes`: its chain, as `step` makes it. -/
def built (c : Chain) (slot : UInt64) (writes : Array Sbpf.Account) : Chain :=
  { c with slot := slot, id := key (1000 + slot), parent := c.slot, parentId := c.id, layers := c.layers.push (layerOf writes) }

/-- The lamports at `k` as seen through chain `c` over the final world `w`. -/
def seen (w : World) (c : Chain) (k : UInt64) : UInt64 :=
  match ({ w with below := c.layers, top := Held.empty 16 } : World).recent (key k) with
  | some a => a.lamports
  | none => 0

/-- Block `c` made final, as the run loop does: its oldest layer settled, the tree's chains built on it kept
without that layer, and the final chain with no layers. -/
def makeFinal (w : World) (tree : Array Chain) (c : Chain) : World × Array Chain × Chain :=
  let w2 := if h : 0 < c.layers.size then w.settle c.layers[0] else w
  (w2, descendants tree c, { c with layers := #[] })

/-- The leader's three steps, with its chain taken as it is now (`now`) or as it was kept. -/
def run (now : Bool) : String := Id.run do
  let mut w := World.over #[] #[] ((Held.empty 16).keep (account 7 100) true ByteArray.empty)
  let mut final := base
  -- block 1 on the final block 0, then the leader's block 2 on 1, its chain kept aside
  let c1 := built final 1 #[account 7 101]
  let c2 := built c1 2 #[account 7 102]
  let mut tree : Array Chain := #[c1, c2]
  let mut leadChain := c2
  -- block 1 is made final before the leader's next slot
  let f1 := makeFinal w tree c1
  w := f1.1
  tree := f1.2.1
  final := f1.2.2
  if now then
    leadChain := leadChain.asNow tree final
  let c3 := built leadChain 3 #[account 8 300]
  tree := tree.push c3
  let through3 := seen w c3 8
  -- blocks 2 and 3 are made final
  let at2 := chainAt tree 2 (key 1002)
  let c2now := if h : at2 < tree.size then tree[at2] else c2
  let f2 := makeFinal w tree c2now
  let at3 := chainAt f2.2.1 3 (key 1003)
  let c3now := if h : at3 < f2.2.1.size then f2.2.1[at3] else c3
  let f3 := makeFinal f2.1 f2.2.1 c3now
  w := f3.1
  final := f3.2.2
  return s!"block 3's chain holds {c3.layers.size} layers; through it account 8 has {through3}; once 3 is final, the final world has account 7 at {seen w final 7} and account 8 at {seen w final 8}"

def main : IO Unit := do
  IO.println s!"as kept:  {run false}"
  IO.println s!"as now:   {run true}"
