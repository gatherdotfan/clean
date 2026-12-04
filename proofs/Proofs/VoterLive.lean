import Proofs.VoterRefines

/-!
# What `Voter` does that keeps a network going

`Proofs.AlpenglowProgress` proves that a network keeps going, for nodes that act on their Pool as
`LHonest` says. Here, the same rules are proven of `Voter`'s code, on a run that does not end: the
events the vote service gives the rules, one after another, from `start`.

This part: the run, and the rule for a timeout (`timer_voted`). Once a deadline is set for a slot above
the block the validator started from, and the time is later told past it, the validator has voted in the
slot (a block or a skip), or holds a block final in a later slot: its root moved past the slot.
-/

namespace Voter.Stream

open Voter

/-- An endless run: the events the rules are given, one after another, from `start r0 T now`. -/
structure Run where
  r0 : Block
  T : UInt64
  now : UInt64
  ev : Nat → Event

namespace Run

variable (R : Run)

/-- The first `i` events. -/
def pre (i : Nat) : List Event := (List.range i).map R.ev

/-- The state after the first `i` events, and what they told the rules. -/
def st (i : Nat) : State := run (start R.r0 R.T R.now) (R.pre i)
def sn (i : Nat) : Seen := seenOf (R.pre i)

/-- Block ids are not empty (`Event.ids`). -/
def Ids : Prop := ∀ i, (R.ev i).ids

variable {R}

theorem pre_succ (i : Nat) : R.pre (i + 1) = R.pre i ++ [R.ev i] := by
  simp [pre, List.range_succ]

theorem run_append (st : State) (a b : List Event) : run st (a ++ b) = run (run st a) b := by
  induction a generalizing st with
  | nil => rfl
  | cons e a ih => exact ih (e.apply st)

theorem st_succ (i : Nat) : R.st (i + 1) = (R.ev i).apply (R.st i) := by
  simp only [st, pre_succ, run_append]; rfl

theorem inv (hids : R.Ids) (i : Nat) : Inv R.r0 (R.sn i) (R.st i) :=
  inv_run R.r0 Seen.none _ (R.pre i) (start_good R.r0 R.T R.now ⟨none, [], [], 0⟩).1
    (fun e he => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp he; exact hids k)

/-- From one point of the run to a later one: no vote taken back, no deadline lost but by the time or
the root, the root never back. -/
theorem keeps {i j : Nat} (h : i ≤ j) : Keeps (R.st i) (R.st j) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact keeps_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with e | e
    · rw [e]; exact keeps_refl _
    · rw [st_succ]; exact keeps_trans (ih (by omega)) (keeps_apply _ _)

/-- The root is the block the validator started from, or one of a slot it voted in. -/
theorem root_voted (i : Nat) : (R.st i).root = R.r0.slot ∨ ((R.st i).about (R.st i).root).any = true := by
  let st0 : State := ⟨R.r0.slot, Array.emptyWithCapacity 64, Array.emptyWithCapacity 4, Array.emptyWithCapacity 24,
    0, R.T, 0, Array.emptyWithCapacity 8, false, 0, R.r0.id⟩
  have k : Keeps st0 (R.st i) :=
    keeps_trans (keeps_parentReady st0 (R.r0.slot + 1) R.r0 R.now) (keeps_run _ (R.pre i))
  by_cases hlt : st0.root < (R.st i).root
  · exact Or.inr (k.2.2.2 hlt)
  · exact Or.inl (UInt64.le_antisymm (UInt64.not_lt.mp hlt) k.1)

end Run

/-- A slot voted in, as its record says, has the vote among the acts. -/
theorem any_voted {r0 : Block} {sn : Seen} {st : State} (h : Inv r0 sn st) {x : UInt64}
    (ha : (st.about x).any = true) : Voted x st.acts.toList := by
  rw [about_eq] at ha
  cases hf : st.slots.toList.find? (fun s => s.slot == x) with
  | none => rw [hf] at ha; simp [blank, Slot.any] at ha
  | some r =>
    rw [hf] at ha
    have hr := h.recs r (List.mem_of_find?_eq_some hf)
    have hx : r.slot = x := by simpa using List.find?_some hf
    simp only [Option.getD_some, Slot.any, Bool.or_eq_true, bne_iff_ne, ne_eq] at ha
    rcases ha with ha | ha
    · exact ⟨_, hr.voted ha, hx, Or.inl rfl⟩
    · exact ⟨_, hr.skipped ha, hx, Or.inr rfl⟩

/-- **The timeout rule.** A deadline set for a slot above the block the validator started from, once the
time is told past it: the validator has voted in the slot, or holds a block final in a later slot. -/
theorem timer_voted {R : Run} (hids : R.Ids) {i : Nat} {t : Timer} (ht : t ∈ (R.st i).timers.toList)
    {j : Nat} {now : UInt64} (hij : i ≤ j) (hev : R.ev j = .tick now) (hdue : t.at_ ≤ now)
    (hg : R.r0.slot < t.slot) :
    Voted t.slot (R.st (j + 1)).acts.toList ∨ ∃ b, isFinal (R.sn (j + 1)) b ∧ t.slot < b.slot := by
  have e : R.st (j + 1) = (R.st j).tick now := by rw [Run.st_succ, hev]; rfl
  have k := Run.keeps (R := R) hij
  have kt := keeps_tick (R.st j) now
  have hi := Run.inv hids (j + 1)
  -- the slot is voted in, or at or below the root
  have A : t.slot ≤ (R.st (j + 1)).root ∨ ((R.st (j + 1)).about t.slot).any = true := by
    rw [e]
    rcases k.2.1 t ht with h | h | h
    · exact tick_live _ now t h hdue
    · exact Or.inl (UInt64.le_trans h kt.1)
    · rcases kt.2.2.1 _ h with h' | h'
      · exact Or.inr h'
      · exact Or.inl (UInt64.le_of_lt h')
  rcases A with hle | ha
  · rcases UInt64.lt_or_eq_of_le hle with hlt | heq
    · rcases hi.root with h0 | hf
      · have : (R.st (j + 1)).root = R.r0.slot := by rw [← h0]
        rw [this] at hlt; exact absurd hg (UInt64.not_lt.mpr (UInt64.le_of_lt hlt))
      · exact Or.inr ⟨_, hf, hlt⟩
    · rcases Run.root_voted (R := R) (j + 1) with h0 | hv
      · rw [← heq] at h0; rw [h0] at hg; exact absurd hg (UInt64.lt_irrefl _)
      · rw [← heq] at hv; exact Or.inl (any_voted hi hv)
  · exact Or.inl (any_voted hi ha)

end Voter.Stream
