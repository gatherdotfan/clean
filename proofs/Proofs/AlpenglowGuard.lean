import Proofs.Alpenglow
import Proofs.VoteGuard

/-!
# The votes this client sends meet the paper's Lemmas 22 and 24

Every vote this validator signs passes `VoteGuard.Guard.admit` first (`RunVote.Side.allow`), whatever
`Voter` decided. `VoteGuard.safe` says no two votes it lets through contradict each other. Read as the
paper's votes (Table 5), that list of votes has the two properties of one correct node's votes that the
paper's safety analysis (Section 3.1) starts from, proven of Algorithms 1 and 2 in `Proofs.Alpenglow`:

* Lemma 22: one notarization or skip vote per slot;
* Lemma 24: no skip, skip-fallback or notar-fallback vote in a slot the node cast its finalization
  vote in.

So if `Voter` had a bug, the votes this node sends would still never break those two lemmas. What
`Voter` must get right beyond them (when to vote, and Lemma 30's notarization votes along a window) is
for the proof that `Voter` refines Algorithm 1.
-/

namespace Alpenglow

/-- A guard's vote as the paper's: kinds as the messages number them (1 notarization, 2 finalization,
3 skip, 4 notar-fallback, 5 skip-fallback). The guard lets through no other kind. -/
def ofGuard (v : VoteGuard.Vote) : Option (Vote ByteArray) :=
  if v.kind = 1 then some (.notar v.slot.toNat v.id)
  else if v.kind = 2 then some (.final v.slot.toNat)
  else if v.kind = 3 then some (.skip v.slot.toNat)
  else if v.kind = 4 then some (.notarFallback v.slot.toNat v.id)
  else if v.kind = 5 then some (.skipFallback v.slot.toNat)
  else none

/-- Votes no two of which contradict each other (as the guard decides it) meet Lemmas 22 and 24. -/
theorem votes_of_guard (l : List VoteGuard.Vote) (h : ∀ v ∈ l, ∀ w ∈ l, VoteGuard.conflicts v w = false) :
    Votes (l.filterMap ofGuard) := by
  constructor
  · intro x hx y hy ix iy hxy
    obtain ⟨v, hv, hvx⟩ := List.mem_filterMap.mp hx
    obtain ⟨w, hw, hwy⟩ := List.mem_filterMap.mp hy
    have hc := h v hv w hw
    unfold ofGuard at hvx hwy
    split at hvx <;> split at hwy <;> (try split at hvx) <;> (try split at hwy) <;>
      (try split at hvx) <;> (try split at hwy) <;> (try split at hvx) <;> (try split at hwy) <;>
      (try split at hvx) <;> (try split at hwy) <;>
      (cases hvx <;> cases hwy <;> simp_all [Vote.initial, Vote.slot, VoteGuard.conflicts, ← UInt64.toNat_inj])
  · intro s hs y hy hys
    obtain ⟨v, hv, hvx⟩ := List.mem_filterMap.mp hs
    obtain ⟨w, hw, hwy⟩ := List.mem_filterMap.mp hy
    have hc := h v hv w hw
    unfold ofGuard at hvx hwy
    split at hvx <;> split at hwy <;> (try split at hvx) <;> (try split at hwy) <;>
      (try split at hvx) <;> (try split at hwy) <;> (try split at hvx) <;> (try split at hwy) <;>
      (try split at hvx) <;> (try split at hwy) <;>
      (cases hvx <;> cases hwy <;> simp_all [Vote.bad, Vote.slot, VoteGuard.conflicts, ← UInt64.toNat_inj])

/-- **The votes this node sends meet Lemmas 22 and 24.** From a guard whose record holds no
contradiction, after any votes put to it and any roots moved, all the votes ever let through (those
recorded at the start and every one since), read as the paper's votes, have one notarization or skip
vote per slot, and no skip, skip-fallback or notar-fallback vote beside a finalization vote. -/
theorem guard_votes (g : VoteGuard.Guard) (steps : List VoteGuard.Step)
    (hg : ∀ v ∈ g.cast.toList, ∀ w ∈ g.cast.toList, VoteGuard.conflicts v w = false) :
    Votes ((g.cast.toList ++ (VoteGuard.run g steps).2).filterMap ofGuard) :=
  votes_of_guard _ (VoteGuard.safe g steps hg)

end Alpenglow
