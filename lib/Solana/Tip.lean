/-!
# Where the chain is

The node says how far the chain has got (its tip) from two things:

* **Snapshots announced in gossip.** A slot counts once three different nodes announce snapshots at it or
  later, so that one node cannot make the tip whatever it likes. On a large cluster this is always there.
  On a small one (an Agave validator and this node, say), fewer than three nodes announce snapshots, and
  it stays at 0.
* **Shreds signed by the leader the schedule names for their slot.** A slot counts once a shred of it comes
  with a Merkle root signed by that slot's leader (the follow tiles check every shred they take that way).
  A node that is not the slot's leader cannot sign for it, so it cannot push the tip. A leader can sign for
  its own slots only, and only for slots the schedule covers: the epochs whose stakes are known, about
  the two epochs ahead that Agave takes shreds for (`shred_fetch_stage`). A shred signed by a key that
  was merely found among the nodes gossip knows (there is no schedule without a snapshot) does not count.

The tip is the higher of the two.
-/

namespace Tip

/-- The three highest snapshot slots announced so far, one per node. -/
structure Top3 where
  t0 : UInt64
  t1 : UInt64
  t2 : UInt64
  /-- the nodes that announced a snapshot at all -/
  reporters : UInt64

def Top3.none : Top3 := ⟨0, 0, 0, 0⟩

/-- One node's newest snapshot slot (0: none). -/
def Top3.add (t : Top3) (snap : UInt64) : Top3 :=
  let r := if snap != 0 then t.reporters + 1 else t.reporters
  if snap > t.t0 then ⟨snap, t.t0, t.t1, r⟩
  else if snap > t.t1 then ⟨t.t0, snap, t.t1, r⟩
  else if snap > t.t2 then ⟨t.t0, t.t1, snap, r⟩
  else { t with reporters := r }

/-- The slot three nodes vouch for: the third highest (0 while fewer than three announce one). -/
def Top3.vouched (t : Top3) : UInt64 := t.t2

/-- The newest slot whose shreds its scheduled leader signed, after one more such shred (`scheduled`: the
shred's root was checked against the key the schedule names for its slot). -/
def raise (tip slot : UInt64) (scheduled : Bool) : UInt64 :=
  if scheduled && slot > tip then slot else tip

/-! ## The newest slot a follow tile goes by

A follow tile drops a shred 48 slots or more below the newest slot it has taken, as a late or replayed
one. That newest slot used to be the highest slot of any shred its leader signed. A leader can sign
shreds for any slot of its own, however far ahead, so one leader could move it far ahead, and the tile
would then drop every shred of the slots in between, which are the chain as it is. Now it is the newest
slot of the second leader: each leader counts once, at its own newest slot, and the newest slot goes by
the second highest of those. One leader cannot move it, not even with many slots of its own. While only
one leader has been seen (a cluster with a single leader, or just after starting), its newest slot is
used.

Only a slot's scheduled leader counts, when there is a schedule (`Leaders.take`). A shred whose signer was
merely found among the nodes gossip knows does not: gossip identities cost nothing to make, and two made
up ones would otherwise move the newest slot as one leader used to. Without a schedule (no snapshot loaded)
every signer the tile takes counts, as there is nothing better to go by. -/

/-- The leaders seen, each with the newest slot it signed shreds for: the eight with the newest slots. -/
structure Leaders where
  keys : Array ByteArray
  slots : Array UInt64

def Leaders.none : Leaders := ⟨Array.emptyWithCapacity 9, Array.emptyWithCapacity 9⟩

/-- After a shred of `slot` that `leader` signed. -/
def Leaders.add (l : Leaders) (leader : ByteArray) (slot : UInt64) : Leaders := Id.run do
  let mut keys := l.keys
  let mut slots := l.slots
  let mut found := false
  for h : i in [0:keys.size] do
    if keys[i]'h.upper == leader then
      found := true
      if hs : i < slots.size then
        if slot > slots[i] then
          slots := slots.set i slot
  if !found then
    keys := keys.push leader
    slots := slots.push slot
  -- the eight newest kept: the one with the oldest slot goes
  if keys.size > 8 then
    let mut low := 0
    for h : i in [0:slots.size] do
      if hl : low < slots.size then
        if slots[i]'h.upper < slots[low] then
          low := i
    let mut k2 : Array ByteArray := Array.emptyWithCapacity 9
    let mut s2 : Array UInt64 := Array.emptyWithCapacity 9
    for h : i in [0:keys.size] do
      if i != low then
        k2 := k2.push (keys[i]'h.upper)
        s2 := s2.push (if hs : i < slots.size then slots[i] else 0)
    keys := k2
    slots := s2
  return ⟨keys, slots⟩

/-- After a shred the tile took, of `slot`, whose root `leader` signed: counted if `leader` is the one the
schedule names for the slot (`scheduled`), or if there is no schedule (`hasSchedule` false). -/
def Leaders.take (l : Leaders) (leader : ByteArray) (slot : UInt64) (scheduled hasSchedule : Bool) : Leaders :=
  if scheduled || !hasSchedule then l.add leader slot else l

/-- The newest slot to go by: the second highest of the leaders' newest slots, or the only one's. -/
def Leaders.newest (l : Leaders) : UInt64 := Id.run do
  let mut a : UInt64 := 0
  let mut b : UInt64 := 0
  for s in l.slots do
    if s > a then
      b := a
      a := s
    else if s > b then
      b := s
  return if l.slots.size >= 2 then b else a

/-- The chain's tip: what three nodes vouch for, or the newest slot its scheduled leader signed shreds for,
whichever is higher. -/
def chain (vouched shreds : UInt64) : UInt64 := if shreds > vouched then shreds else vouched

end Tip
