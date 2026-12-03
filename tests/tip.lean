import Solana.Tip

/-! The chain's tip (`Tip`). It used to be only the third-highest snapshot slot announced in gossip. On a
cluster of an Agave validator and this node, fewer than three nodes announce snapshots, so the tip stayed
0 there, and replay said "0 slots behind" while it was hundreds behind. Now the newest slot whose shreds
its scheduled leader signed counts as well. A node announcing a snapshot far ahead, or a shred signed by
anyone but the slot's scheduled leader, does not move it. -/

def vouched (snaps : Array UInt64) : Tip.Top3 := Id.run do
  let mut t := Tip.Top3.none
  for x in snaps do
    t := t.add x
  return t

/-- The shreds taken, in order: those whose root the slot's scheduled leader signed, then those whose
signer was only found among the nodes known. -/
def shredTip (signed others : Array UInt64) : UInt64 := Id.run do
  let mut t : UInt64 := 0
  for x in signed do
    t := Tip.raise t x true
  for x in others do
    t := Tip.raise t x false
  return t

def show_ (name : String) (snaps signed others : Array UInt64) : IO Unit := do
  let t := vouched snaps
  let s := shredTip signed others
  IO.println s!"{name}: vouched {t.vouched} by {t.reporters} reporters, shreds {s}, tip {Tip.chain t.vouched s}"

def main : IO Unit := do
  -- a large cluster: many snapshots, the shreds a little ahead of them
  show_ "large cluster" #[1000, 1200, 1100, 900, 0, 1150] #[1301, 1302, 1299] #[]
  -- one Agave validator announcing snapshots, and this node: the shreds say where the chain is
  show_ "two nodes" #[400] #[100, 612, 611] #[]
  -- no snapshot announced at all
  show_ "no snapshots" #[] #[57] #[]
  -- a node announcing a snapshot far ahead: one voice, not three
  show_ "one far snapshot" #[5000000, 610] #[612] #[]
  -- a shred whose root no scheduled leader signed (its signer found among the nodes known): not counted
  show_ "unscheduled signer" #[] #[612] #[9000000]
  -- slots that come out of order: the newest is kept
  show_ "out of order" #[] #[700, 650, 701, 699] #[]
  -- three nodes vouch for a slot ahead of the shreds (this node just started): the snapshots say
  show_ "snapshots ahead" #[2000, 2100, 2050] #[10] #[]
