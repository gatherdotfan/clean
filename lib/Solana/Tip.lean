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

/-- The chain's tip: what three nodes vouch for, or the newest slot its scheduled leader signed shreds for,
whichever is higher. -/
def chain (vouched shreds : UInt64) : UInt64 := if shreds > vouched then shreds else vouched

end Tip
