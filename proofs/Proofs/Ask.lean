import Proofs.VoterRefines

/-!
# A question of your own

The theorems here are about the code the node runs, so anyone can ask the code a new question and have
Lean's kernel check the answer: write the statement, prove it, `lake build`. This file is an example.
It asks something no other file here proves, and answers it from `votes_refine` alone, without looking
inside `Voter`:

*Does `Voter` ever cast two votes to notarize or to skip in the same slot?*

It does not (`one_per_slot`): whatever events come, among all the votes it casts from `start`, each slot
has at most one of those. That is the white paper's Lemma 22, for this client's own rules. A second
question below gets Lemma 24 the same way (`final_alone`).

To ask your own: add a file `proofs/Proofs/Yours.lean` that imports what it needs, state the property,
prove it, and run `lake build Proofs` (or `make proofs`, which then prints the axioms each headline theorem
rests on). If the property is false, no proof will be accepted; if a step is left out, Lean says so,
and `make lean-check` refuses it.
-/

namespace Voter.Ask
open Voter

/-- Among `acts`, in the order they were cast, at most one vote to notarize or to skip in each slot: each
such vote comes in a slot that had none before it. -/
inductive OnePerSlot : List Act → Prop
  | nil : OnePerSlot []
  | push (l : List Act) (a : Act) : OnePerSlot l → (a.kind = 1 ∨ a.kind = 3 → ¬ Voted a.slot l) →
      OnePerSlot (l ++ [a])

/-- Acts that meet Algorithm 1's guards keep it. -/
theorem onePerSlot_new {r0 : Block} {sn : Seen} {c : Ctx} {base l : List Act} (h0 : OnePerSlot base)
    (h : NewOk r0 sn c base l) : OnePerSlot (base ++ l) := by
  induction h with
  | nil => simpa using h0
  | push l a _ ha ih =>
    rw [← List.append_assoc]
    refine OnePerSlot.push _ a ih (fun hk => ?_)
    rcases hk with hk | hk
    · exact (ha.notar hk).1
    · exact (ha.skip hk).1

theorem run_snoc (st : State) (es : List Event) (e : Event) : run st (es ++ [e]) = e.apply (run st es) := by
  induction es generalizing st with
  | nil => rfl
  | cons x rest ih => exact ih _

/-- Induction from the end of a list. -/
theorem snoc_ind {P : List Event → Prop} (h0 : P []) (hs : ∀ es e, P es → P (es ++ [e])) : ∀ es, P es := by
  intro es
  rw [← List.reverse_reverse es]
  induction es.reverse with
  | nil => exact h0
  | cons e rest ih => rw [List.reverse_cons]; exact hs _ _ ih

/-- **At most one vote to notarize or skip in each slot**, whatever events `Voter` is given (block ids not
empty, as `votes_refine` assumes). -/
theorem one_per_slot (root : Block) (T now : UInt64) (es : List Event) (hids : ∀ x ∈ es, x.ids) :
    OnePerSlot (run (start root T now) es).acts.toList := by
  revert hids
  refine snoc_ind (P := fun es => (∀ x ∈ es, x.ids) → OnePerSlot (run (start root T now) es).acts.toList) ?_ ?_ es
  · intro _
    show OnePerSlot (start root T now).acts.toList
    simpa using onePerSlot_new OnePerSlot.nil (votes_refine_start root T now)
  · intro es e ih hids
    have h1 := ih (fun x hx => hids x (by simp [hx]))
    obtain ⟨l, el, nl⟩ := votes_refine root T now es e hids
    rw [run_snoc, el]
    exact onePerSlot_new h1 nl

/-! A second question: *does `Voter` ever cast a vote to finalize in a slot where it cast a vote to skip,
or a fallback vote, or the other way round?* It does not (`final_alone`): the white paper's Lemma 24. -/

/-- Among `acts`, in the order cast: a vote to finalize comes after a vote to notarize in its slot and
after no skip or fallback vote there; a skip or fallback vote comes after no vote to finalize there. -/
inductive FinalAlone : List Act → Prop
  | nil : FinalAlone []
  | push (l : List Act) (a : Act) : FinalAlone l →
      (a.kind = 2 → (∀ v ∈ l, v.slot = a.slot → v.kind ≠ 3 ∧ v.kind ≠ 4 ∧ v.kind ≠ 5) ∧
        ∃ id, (⟨1, a.slot, id⟩ : Act) ∈ l) →
      (a.kind = 3 ∨ a.kind = 4 ∨ a.kind = 5 → ∀ v ∈ l, v.slot = a.slot → v.kind ≠ 2) →
      FinalAlone (l ++ [a])

theorem FinalAlone.notarized {l : List Act} (h : FinalAlone l) {v : Act} (hv : v ∈ l) (hk : v.kind = 2) :
    ∃ id, (⟨1, v.slot, id⟩ : Act) ∈ l := by
  induction h with
  | nil => simp at hv
  | push l a _ h2 _ ih =>
    simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · obtain ⟨id, hi⟩ := ih hv
      exact ⟨id, List.mem_append_left _ hi⟩
    · obtain ⟨id, hi⟩ := (h2 hk).2
      exact ⟨id, List.mem_append_left _ hi⟩

theorem finalAlone_new {r0 : Block} {sn : Seen} {c : Ctx} {base l : List Act} (h0 : FinalAlone base)
    (h : NewOk r0 sn c base l) : FinalAlone (base ++ l) := by
  induction h with
  | nil => simpa using h0
  | push l a _ ha ih =>
    rw [← List.append_assoc]
    refine FinalAlone.push _ a ih (fun hk => ?_) (fun hk => ?_)
    · obtain ⟨h1, id, _, hv⟩ := ha.final hk
      exact ⟨fun v hv he => ⟨(h1 v hv he).2.1, (h1 v hv he).2.2.1, (h1 v hv he).2.2.2⟩, id, hv⟩
    · intro v hv he h2
      rcases hk with hk | hk | hk
      · obtain ⟨id, hi⟩ := ih.notarized hv h2
        exact (ha.skip hk).1 ⟨_, hi, he, Or.inl rfl⟩
      · exact (ha.nf hk).1 v hv he |>.1 h2
      · exact (ha.sf hk).1 v hv he |>.1 h2

/-- **No vote to finalize beside a skip or fallback vote in its slot**, whatever events `Voter` is given
(block ids not empty). -/
theorem final_alone (root : Block) (T now : UInt64) (es : List Event) (hids : ∀ x ∈ es, x.ids) :
    FinalAlone (run (start root T now) es).acts.toList := by
  revert hids
  refine snoc_ind (P := fun es => (∀ x ∈ es, x.ids) → FinalAlone (run (start root T now) es).acts.toList) ?_ ?_ es
  · intro _
    show FinalAlone (start root T now).acts.toList
    simpa using finalAlone_new FinalAlone.nil (votes_refine_start root T now)
  · intro es e ih hids
    have h1 := ih (fun x hx => hids x (by simp [hx]))
    obtain ⟨l, el, nl⟩ := votes_refine root T now es e hids
    rw [run_snoc, el]
    exact finalAlone_new h1 nl

end Voter.Ask
