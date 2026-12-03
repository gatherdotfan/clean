import Proofs.Ask
import Proofs.Alpenglow

/-!
# `Voter`'s votes, in the paper's terms

`Proofs.Alpenglow` writes Algorithms 1 and 2 from the white paper and proves, of every run, what the
paper's safety analysis (Section 3.1) uses about one correct node's votes: `Alpenglow.Votes` (Lemmas 22
and 24) and `final_notarized` (what Lemmas 27 and 28 use). Here the same statements, with the same
definitions, are proven of the votes `Voter` casts, read as the paper's votes (Table 5), from
`votes_refine` alone:

* `voter_votes`: `Alpenglow.Votes` holds of every run of `Voter` from `start`;
* `voter_final_notarized`: a finalization vote in a slot comes with this validator's notarization vote
  for a block whose notarization certificate it was given.

So what the safety analysis needs of a correct node holds of this client's rules, whatever the events.
What is not claimed: that every vote `Voter` casts is one the paper's Votor would cast on the same Pool
events, in the same order (a trace inclusion into `Alpenglow.run`); `Voter` departs from the paper in
the three ways `votes_refine` lists, and casts no vote at or below its root.
-/

namespace Voter.Paper
open Voter Voter.Ask

/-- An act read as the paper's vote: kinds as the messages number them (1 notarization, 2 finalization,
3 skip, 4 notar-fallback, 5 skip-fallback); other acts are not votes. -/
def ofAct (a : Act) : Option (Alpenglow.Vote ByteArray) :=
  if a.kind = 1 then some (.notar a.slot.toNat a.id)
  else if a.kind = 2 then some (.final a.slot.toNat)
  else if a.kind = 3 then some (.skip a.slot.toNat)
  else if a.kind = 4 then some (.notarFallback a.slot.toNat a.id)
  else if a.kind = 5 then some (.skipFallback a.slot.toNat)
  else none

/-- What an act read as a vote is: its kind and slot, and for a block vote, its block. -/
theorem ofAct_eq {a : Act} {v : Alpenglow.Vote ByteArray} (h : ofAct a = some v) :
    v.slot = a.slot.toNat ∧ (v.initial = true ↔ (a.kind = 1 ∨ a.kind = 3)) ∧
      (v.bad = true ↔ (a.kind = 3 ∨ a.kind = 4 ∨ a.kind = 5)) ∧
      (v = .final a.slot.toNat ↔ a.kind = 2) ∧ (∀ s h, v = .notar s h → a.kind = 1 ∧ a.id = h) := by
  unfold ofAct at h
  split at h
  · cases h; rename_i k; simp [Alpenglow.Vote.slot, Alpenglow.Vote.initial, Alpenglow.Vote.bad, k]
  split at h
  · cases h; rename_i _ k; simp [Alpenglow.Vote.slot, Alpenglow.Vote.initial, Alpenglow.Vote.bad, k]
  split at h
  · cases h; rename_i _ _ k; simp [Alpenglow.Vote.slot, Alpenglow.Vote.initial, Alpenglow.Vote.bad, k]
  split at h
  · cases h; rename_i _ _ _ k; simp [Alpenglow.Vote.slot, Alpenglow.Vote.initial, Alpenglow.Vote.bad, k]
  split at h
  · cases h; rename_i _ _ _ _ k; simp [Alpenglow.Vote.slot, Alpenglow.Vote.initial, Alpenglow.Vote.bad, k]
  · cases h

/-- With `OnePerSlot`, two votes to notarize or skip in one slot are the same act. -/
theorem onePerSlot_unique {l : List Act} (h : OnePerSlot l) {a b : Act} (ha : a ∈ l) (hb : b ∈ l)
    (ka : a.kind = 1 ∨ a.kind = 3) (kb : b.kind = 1 ∨ b.kind = 3) (hs : a.slot = b.slot) : a = b := by
  induction h with
  | nil => simp at ha
  | push l x _ hx ih =>
    simp only [List.mem_append, List.mem_singleton] at ha hb
    rcases ha with ha | rfl <;> rcases hb with hb | rfl
    · exact ih ha hb
    · exact absurd ⟨a, ha, hs, ka⟩ (hx kb)
    · exact absurd ⟨b, hb, hs.symm, kb⟩ (hx ka)
    · rfl

/-- With `FinalAlone`, no vote to finalize shares its slot with a skip or fallback vote. -/
theorem finalAlone_apart {l : List Act} (h : FinalAlone l) {a b : Act} (ha : a ∈ l) (hb : b ∈ l)
    (ka : a.kind = 2) (kb : b.kind = 3 ∨ b.kind = 4 ∨ b.kind = 5) (hs : a.slot = b.slot) : False := by
  induction h with
  | nil => simp at ha
  | push l x _ h2 h3 ih =>
    simp only [List.mem_append, List.mem_singleton] at ha hb
    rcases ha with ha | rfl <;> rcases hb with hb | rfl
    · exact ih ha hb
    · exact h3 kb a ha hs ka
    · obtain ⟨h1, _⟩ := h2 ka
      obtain ⟨n3, n4, n5⟩ := h1 b hb hs.symm
      rcases kb with k | k | k
      · exact n3 k
      · exact n4 k
      · exact n5 k
    · rw [ka] at kb; rcases kb with k | k | k <;> cases k

/-- **Lemmas 22 and 24 for `Voter`, in the paper's terms.** Whatever events `Voter` is given from `start`
(block ids not empty), the votes it casts, read as the paper's votes, are `Alpenglow.Votes`: the property
`Alpenglow.votes_run` proves of every run of the paper's Algorithms 1 and 2. -/
theorem voter_votes (root : Block) (T now : UInt64) (es : List Event) (hids : ∀ x ∈ es, x.ids) :
    Alpenglow.Votes ((run (start root T now) es).acts.toList.filterMap ofAct) := by
  have h1 := one_per_slot root T now es hids
  have h2 := final_alone root T now es hids
  constructor
  · intro x hx y hy ix iy hxy
    obtain ⟨a, ha, hax⟩ := List.mem_filterMap.mp hx
    obtain ⟨b, hb, hby⟩ := List.mem_filterMap.mp hy
    obtain ⟨sa, ia, _, _, _⟩ := ofAct_eq hax
    obtain ⟨sb, ib, _, _, _⟩ := ofAct_eq hby
    have e := onePerSlot_unique h1 ha hb (ia.mp ix) (ib.mp iy) (UInt64.toNat_inj.mp (by rw [← sa, ← sb]; exact hxy))
    subst e
    rw [hax] at hby; cases hby; rfl
  · intro s hs y hy hys
    obtain ⟨a, ha, hax⟩ := List.mem_filterMap.mp hs
    obtain ⟨b, hb, hby⟩ := List.mem_filterMap.mp hy
    obtain ⟨sa, _, _, fa, _⟩ := ofAct_eq hax
    obtain ⟨sb, _, bb, _, _⟩ := ofAct_eq hby
    cases e : y.bad
    · rfl
    · exfalso
      have hsa : s = a.slot.toNat := by simpa [Alpenglow.Vote.slot] using sa
      exact finalAlone_apart h2 ha hb (fa.mp (by rw [← hsa])) (bb.mp e)
        (UInt64.toNat_inj.mp (by rw [← hsa, ← sb]; exact hys.symm))

/-! ## What Lemmas 27 and 28 use -/

/-- Among `acts`: each vote to finalize comes after this validator's vote to notarize a block of its slot
whose notarization certificate is in `sn`. -/
inductive FinalCert (sn : Seen) : List Act → Prop
  | nil : FinalCert sn []
  | push (l : List Act) (a : Act) : FinalCert sn l →
      (a.kind = 2 → ∃ id, (9, a.slot, id) ∈ sn.certs ∧ (⟨1, a.slot, id⟩ : Act) ∈ l) → FinalCert sn (l ++ [a])

theorem FinalCert.mono {sn sn' : Seen} (hle : sn.le sn') {l : List Act} (h : FinalCert sn l) : FinalCert sn' l := by
  induction h with
  | nil => exact .nil
  | push l a _ ha ih =>
    refine .push l a ih (fun k => ?_)
    obtain ⟨id, hc, hv⟩ := ha k
    exact ⟨id, hle.1 _ hc, hv⟩

theorem FinalCert.final {sn : Seen} {l : List Act} (h : FinalCert sn l) {a : Act} (ha : a ∈ l) (k : a.kind = 2) :
    ∃ id, (9, a.slot, id) ∈ sn.certs ∧ (⟨1, a.slot, id⟩ : Act) ∈ l := by
  induction h with
  | nil => simp at ha
  | push l x _ hx ih =>
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · obtain ⟨id, hc, hv⟩ := ih ha
      exact ⟨id, hc, List.mem_append_left _ hv⟩
    · obtain ⟨id, hc, hv⟩ := hx k
      exact ⟨id, hc, List.mem_append_left _ hv⟩

theorem finalCert_new {r0 : Block} {sn : Seen} {c : Ctx} {base l : List Act} (h0 : FinalCert sn base)
    (h : NewOk r0 sn c base l) : FinalCert sn (base ++ l) := by
  induction h with
  | nil => simpa using h0
  | push l a _ ha ih =>
    rw [← List.append_assoc]
    refine .push _ a ih (fun k => ?_)
    obtain ⟨_, id, hc, hv⟩ := ha.final k
    exact ⟨id, hc, hv⟩

theorem seenOf_snoc (es : List Event) (e : Event) : seenOf (es ++ [e]) = (seenOf es).add e := by
  simp [seenOf, List.foldl_append]

theorem final_cert (root : Block) (T now : UInt64) (es : List Event) (hids : ∀ x ∈ es, x.ids) :
    FinalCert (seenOf es) (run (start root T now) es).acts.toList := by
  revert hids
  refine snoc_ind (P := fun es => (∀ x ∈ es, x.ids) → FinalCert (seenOf es) (run (start root T now) es).acts.toList) ?_ ?_ es
  · intro _
    show FinalCert Seen.none (start root T now).acts.toList
    simpa using finalCert_new FinalCert.nil (votes_refine_start root T now)
  · intro es e ih hids
    have h1 := ih (fun x hx => hids x (by simp [hx]))
    obtain ⟨l, el, nl⟩ := votes_refine root T now es e hids
    rw [run_snoc, el]
    have h2 : FinalCert (seenOf (es ++ [e])) (run (start root T now) es).acts.toList := by
      rw [seenOf_snoc]; exact h1.mono (le_add _ e)
    exact finalCert_new h2 nl

/-- **What Lemmas 27 and 28 use, for `Voter`, in the paper's terms.** A finalization vote `Voter` casts in
slot `s` comes with its notarization vote for a block `h` of `s` whose notarization certificate it was
given (the paper's `BlockNotarized(s, h)`, as in `Alpenglow.final_notarized`). -/
theorem voter_final_notarized (root : Block) (T now : UInt64) (es : List Event) (hids : ∀ x ∈ es, x.ids)
    (s : Nat) (hf : Alpenglow.Vote.final s ∈ (run (start root T now) es).acts.toList.filterMap ofAct) :
    ∃ h, Alpenglow.Vote.notar s h ∈ (run (start root T now) es).acts.toList.filterMap ofAct ∧
      ∃ x : UInt64, x.toNat = s ∧ (9, x, h) ∈ (seenOf es).certs := by
  obtain ⟨a, ha, hax⟩ := List.mem_filterMap.mp hf
  obtain ⟨sa, _, _, fa, _⟩ := ofAct_eq hax
  have hsa : s = a.slot.toNat := by simpa [Alpenglow.Vote.slot] using sa
  obtain ⟨id, hc, hv⟩ := (final_cert root T now es hids).final ha (fa.mp (by rw [← hsa]))
  refine ⟨id, List.mem_filterMap.mpr ⟨_, hv, ?_⟩, a.slot, hsa.symm, hc⟩
  simp [ofAct, hsa]

end Voter.Paper
