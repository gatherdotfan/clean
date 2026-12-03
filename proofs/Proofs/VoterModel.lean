import Proofs.VoterPaper

/-!
# `Voter` runs the paper's Algorithms 1 and 2

`Proofs.Alpenglow` writes Votor (Algorithms 1 and 2 of the white paper) as a function of the events the
Pool, Blokstor and the clock give it. Here, checked by Lean's kernel: whatever events `Voter` is given from
`start`, there is a sequence of the model's events on which the model casts exactly the votes `Voter`
casts, in the same order (`voter_runs_model`).

The model's events are built from what `Voter` does: a vote to notarize is the model's `Block` event for
that block (Blokstor reporting it), a certificate that a block is notarized its `BlockNotarized`, a parent
found ready for the first slot of a window its `ParentReady`, a deadline that skips a window its `Timeout`,
and a fallback vote its `SafeToNotar` or `SafeToSkip`. The block hashes of the model are this client's
blocks (slot and id), so "the parent is the block of the slot before" means the same on both sides.

The model starts as a validator that has voted in every slot up to the root it starts from (`initAt`): a
restarted validator casts no vote there, and neither does `Voter`. The root it starts from is past genesis
(slot 1 or later); there `Voter`'s first window (slot 1) is not reached.

That each of these events is one the Pool, Blokstor and the clock report on what `Voter` was told:
`Proofs.VoterEvents`.
-/

namespace Voter.Model
open Voter

instance : DecidableEq Block := fun a b =>
  decidable_of_iff (a.slot = b.slot ∧ a.id = b.id) (by cases a; cases b; simp)

abbrev MState := Alpenglow.State Block

/-! ## What every run of the model keeps -/

/-- In the model: a slot with a vote to notarize is voted in; a slot voted in that is not the first of its
window has the slot before it voted in; and a slot with a finalization vote has a block voted for that is
notarized. -/
structure MInv (m : MState) : Prop where
  notar : ∀ x h, h ∈ (m.slots x).votedNotar → (m.slots x).voted = true
  down : ∀ x, (m.slots x).voted = true → x % 4 ≠ 0 → (m.slots (x - 1)).voted = true
  over : ∀ x, (m.slots x).itsOver = true → ∃ h, h ∈ (m.slots x).votedNotar ∧ h ∈ (m.slots x).blockNotarized

theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by simp [h]

theorem minv_congr {a b : MState} (h : b.slots = a.slots) (hi : MInv a) : MInv b where
  notar := fun x y hx => by rw [h] at hx ⊢; exact hi.notar x y hx
  down := fun x hx hm => by rw [h] at hx ⊢; exact hi.down x hx hm
  over := fun x hx => by rw [h] at hx ⊢; exact hi.over x hx

theorem minv_of {a b : MState} (hi : MInv a) (h : b.slots = a.slots) : MInv b := minv_congr h hi

theorem minv_set {st : MState} (hi : MInv st) (s : Nat) (r : Alpenglow.SlotState Block)
    (hn : ∀ h ∈ r.votedNotar, r.voted = true)
    (hd : r.voted = true → s % 4 ≠ 0 → (st.slots (s - 1)).voted = true)
    (hup : (st.slots s).voted = true → r.voted = true)
    (ho : r.itsOver = true → ∃ h, h ∈ r.votedNotar ∧ h ∈ r.blockNotarized) : MInv (st.set s r) where
  notar := by
    intro x h hx
    simp only [Alpenglow.set_slots] at hx ⊢
    by_cases e : x = s
    · rw [ite_t e] at hx ⊢; exact hn h hx
    · rw [ite_f e] at hx ⊢; exact hi.notar x h hx
  down := by
    intro x hx hm
    simp only [Alpenglow.set_slots] at hx ⊢
    by_cases e : x = s
    · rw [ite_t e] at hx
      subst e
      have h1 := hd hx hm
      have e2 : ¬ (x - 1 = x) := by omega
      rw [ite_f e2]; exact h1
    · rw [ite_f e] at hx
      have h1 := hi.down x hx hm
      by_cases e2 : x - 1 = s
      · rw [ite_t e2]; exact hup (e2 ▸ h1)
      · rw [ite_f e2]; exact h1
  over := by
    intro x hx
    simp only [Alpenglow.set_slots] at hx ⊢
    by_cases e : x = s
    · rw [ite_t e] at hx ⊢; exact ho hx
    · rw [ite_f e] at hx ⊢; exact hi.over x hx

theorem minv_tryFinal {st : MState} (hi : MInv st) (s : Nat) (h : Block) : MInv (Alpenglow.tryFinal st s h) := by
  unfold Alpenglow.tryFinal; dsimp only
  split
  · rename_i hc
    refine minv_set (minv_congr (by simp) hi) s _ (fun x hx => hi.notar s x hx) (fun hv hm => ?_)
      (fun hv => by simpa using hv) (fun _ => ⟨h, hc.2.1, hc.1⟩)
    simp only [Alpenglow.send_slots]; exact hi.down s hv hm
  · exact hi

theorem minv_tryNotar (P : Alpenglow.Params) (hw : P.window = 4) {st : MState} (hi : MInv st)
    (b : Alpenglow.Block Block) : MInv (Alpenglow.tryNotar P st b).2 := by
  unfold Alpenglow.tryNotar; dsimp only
  split
  · exact hi
  split
  · rename_i hv hc
    apply minv_tryFinal
    refine minv_of (minv_set (st := st.send (.notar b.slot b.hash)) (minv_of hi rfl) b.slot
      { st.slots b.slot with voted := true, votedNotar := (st.slots b.slot).votedNotar ++ [b.hash] }
      (fun _ _ => rfl) (fun _ hm => ?_) (fun _ => rfl) (fun ho => ?_)) rfl
    · simp only [Alpenglow.send_slots]
      rcases hc with ⟨hf, _⟩ | ⟨_, hp⟩
      · simp [Alpenglow.Params.first, hw] at hf; omega
      · exact hi.notar _ _ hp
    · obtain ⟨x, h1, h2⟩ := hi.over b.slot ho
      exact ⟨x, List.mem_append_left _ h1, h2⟩
  · exact hi

/-- What a skip of one slot changes in the model. -/
theorem skipOne_slots (st : MState) (k y : Nat) :
    ((Alpenglow.skipOne st k).slots y).voted = ((st.slots y).voted || decide (y = k)) ∧
    ((Alpenglow.skipOne st k).slots y).votedNotar = (st.slots y).votedNotar ∧
    ((Alpenglow.skipOne st k).slots y).blockNotarized = (st.slots y).blockNotarized ∧
    ((Alpenglow.skipOne st k).slots y).itsOver = (st.slots y).itsOver ∧
    ((Alpenglow.skipOne st k).slots y).parentReady = (st.slots y).parentReady := by
  unfold Alpenglow.skipOne; dsimp only
  split
  · rename_i hv
    refine ⟨?_, rfl, rfl, rfl, rfl⟩
    by_cases e : y = k
    · subst e; simp [hv]
    · simp [e]
  · by_cases e : y = k
    · subst e; simp
    · simp [e]

theorem foldl_skip (l : List Nat) (st : MState) (y : Nat) :
    ((l.foldl Alpenglow.skipOne st).slots y).voted = ((st.slots y).voted || decide (y ∈ l)) ∧
    ((l.foldl Alpenglow.skipOne st).slots y).votedNotar = (st.slots y).votedNotar ∧
    ((l.foldl Alpenglow.skipOne st).slots y).blockNotarized = (st.slots y).blockNotarized ∧
    ((l.foldl Alpenglow.skipOne st).slots y).itsOver = (st.slots y).itsOver ∧
    ((l.foldl Alpenglow.skipOne st).slots y).parentReady = (st.slots y).parentReady := by
  induction l generalizing st with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨a1, a2, a3, a4, a5⟩ := ih (Alpenglow.skipOne st k)
    obtain ⟨b1, b2, b3, b4, b5⟩ := skipOne_slots st k y
    refine ⟨?_, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5⟩
    rw [a1, b1]
    by_cases e : y = k <;> simp [e]

theorem mem_window (P : Alpenglow.Params) (hw : P.window = 4) (s y : Nat) :
    y ∈ P.windowSlots s ↔ y - y % 4 = s - s % 4 := by
  simp only [Alpenglow.Params.windowSlots, hw, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨y % 4, by omega, by omega⟩

theorem minv_skipWindow (P : Alpenglow.Params) (hw : P.window = 4) {st : MState} (hi : MInv st) (s : Nat) :
    MInv (Alpenglow.trySkipWindow P st s) := by
  unfold Alpenglow.trySkipWindow
  have hf := foldl_skip (P.windowSlots s) st
  refine ⟨fun x h hx => ?_, fun x hx hm => ?_, fun x hx => ?_⟩
  · rw [(hf x).2.1] at hx; rw [(hf x).1, hi.notar x h hx]; rfl
  · rw [(hf x).1] at hx; rw [(hf (x - 1)).1]
    by_cases e : x ∈ P.windowSlots s
    · have : x - 1 ∈ P.windowSlots s := by
        rw [mem_window P hw] at e ⊢; omega
      simp [this]
    · simp only [e, decide_false, Bool.or_false] at hx
      rw [hi.down x hx hm]; rfl
  · rw [(hf x).2.2.2.1] at hx; rw [(hf x).2.1, (hf x).2.2.1]; exact hi.over x hx

theorem minv_checkPending (P : Alpenglow.Params) (hw : P.window = 4) {st : MState} (hi : MInv st) :
    MInv (Alpenglow.checkPending P st) := by
  unfold Alpenglow.checkPending
  generalize List.range st.horizon = l
  induction l generalizing st with
  | nil => exact hi
  | cons k rest ih =>
    simp only [List.foldl_cons]
    apply ih
    unfold Alpenglow.checkOne
    split
    · exact minv_tryNotar P hw hi _
    · exact hi

theorem minv_step (P : Alpenglow.Params) (hw : P.window = 4) {st : MState} (hi : MInv st)
    (e : Alpenglow.Event Block) : MInv (Alpenglow.step P st e) := by
  cases e with
  | block b =>
    simp only [Alpenglow.step]
    have h1 := minv_tryNotar P hw hi b
    generalize Alpenglow.tryNotar P st b = res at h1 ⊢
    obtain ⟨ok, st1⟩ := res
    dsimp only
    split
    · exact minv_checkPending P hw h1
    split
    · exact minv_of (a := st1) h1 rfl
    · exact h1
  | timeout s =>
    simp only [Alpenglow.step]
    split
    · exact minv_skipWindow P hw hi s
    · exact hi
  | blockNotarized s h =>
    simp only [Alpenglow.step]
    apply minv_tryFinal
    refine minv_set hi s _ (fun x hx => hi.notar s x hx) (fun hv hm => hi.down s hv hm) (fun hv => hv) (fun ho => ?_)
    obtain ⟨x, h1, h2⟩ := hi.over s ho
    exact ⟨x, h1, List.mem_append_left _ h2⟩
  | parentReady s h now =>
    simp only [Alpenglow.step]
    have h1 : MInv (Alpenglow.checkPending P (st.set s { st.slots s with parentReady := (st.slots s).parentReady ++ [h] })) :=
      minv_checkPending P hw (minv_set hi s _ (fun x hx => hi.notar s x hx) (fun hv hm => hi.down s hv hm)
        (fun hv => hv) (fun ho => hi.over s ho))
    split
    · exact minv_of h1 rfl
    · exact h1
  | safeToNotar s h =>
    simp only [Alpenglow.step]
    have h1 := minv_skipWindow P hw hi s
    generalize Alpenglow.trySkipWindow P st s = st1 at h1 ⊢
    split
    · exact minv_set (st := st1.send _) (minv_of h1 rfl) s { st1.slots s with badWindow := true } (fun x hx => h1.notar s x hx) (fun hv hm => h1.down s hv hm)
        (fun hv => hv) (fun ho => h1.over s ho)
    · exact h1
  | safeToSkip s =>
    simp only [Alpenglow.step]
    have h1 := minv_skipWindow P hw hi s
    generalize Alpenglow.trySkipWindow P st s = st1 at h1 ⊢
    split
    · exact minv_set (st := st1.send _) (minv_of h1 rfl) s { st1.slots s with badWindow := true } (fun x hx => h1.notar s x hx) (fun hv hm => h1.down s hv hm)
        (fun hv => hv) (fun ho => h1.over s ho)
    · exact h1

theorem minv_run (P : Alpenglow.Params) (hw : P.window = 4) {st : MState} (hi : MInv st)
    (evs : List (Alpenglow.Event Block)) : MInv (Alpenglow.run P st evs) := by
  unfold Alpenglow.run
  induction evs generalizing st with
  | nil => exact hi
  | cons e rest ih => exact ih (minv_step P hw hi e)

theorem run_append (P : Alpenglow.Params) (m : MState) (a b : List (Alpenglow.Event Block)) :
    Alpenglow.run P m (a ++ b) = Alpenglow.run P (Alpenglow.run P m a) b := by
  simp [Alpenglow.run, List.foldl_append]

/-! ## The votes, read as the model's -/

/-- An act read as the model's vote, the block hash being this client's block (slot and id). -/
def conv (a : Act) : Option (Alpenglow.Vote Block) :=
  if a.kind = 1 then some (.notar a.slot.toNat ⟨a.slot, a.id⟩)
  else if a.kind = 2 then some (.final a.slot.toNat)
  else if a.kind = 3 then some (.skip a.slot.toNat)
  else if a.kind = 4 then some (.notarFallback a.slot.toNat ⟨a.slot, a.id⟩)
  else if a.kind = 5 then some (.skipFallback a.slot.toNat)
  else none

theorem conv_push (acts : Array Act) (a : Act) :
    (acts.push a).toList.filterMap conv = acts.toList.filterMap conv ++ (conv a).toList := by
  rw [Array.toList_push, List.filterMap_append]
  cases e : conv a <;> simp [e]

theorem conv_other (a : Act) (h : 6 ≤ a.kind) : conv a = none := by
  have h1 : a.kind ≠ 1 := by intro e; rw [e] at h; exact absurd h (by decide)
  have h2 : a.kind ≠ 2 := by intro e; rw [e] at h; exact absurd h (by decide)
  have h3 : a.kind ≠ 3 := by intro e; rw [e] at h; exact absurd h (by decide)
  have h4 : a.kind ≠ 4 := by intro e; rw [e] at h; exact absurd h (by decide)
  have h5 : a.kind ≠ 5 := by intro e; rw [e] at h; exact absurd h (by decide)
  simp [conv, h1, h2, h3, h4, h5]

/-! ## The simulation -/

/-- `Voter`'s state and the model's agree: the model has sent the votes `Voter` cast; and for each slot after
the root, what the model notes of it (voted in, the block voted for, the blocks notarized, a finalization
vote cast, a skip or fallback vote cast, the parents ready in the first slot of a window) is what `Voter`'s
record of it says. The slots of the root's window up to the root count as voted in. -/
structure Core (st : State) (m : MState) : Prop where
  sent : m.sent = st.acts.toList.filterMap conv
  pending : ∀ k, m.pending k = none
  since : st.since = 0
  root1 : 1 ≤ st.root.toNat
  held : ∀ r ∈ st.slots.toList, ∀ h ∈ r.held.toList, h.block.id.size ≠ 0 ∧ h.parent.id.size ≠ 0
  voted : ∀ x : UInt64, st.root < x → (m.slots x.toNat).voted = (st.about x).any
  notar : ∀ x : UInt64, st.root ≤ x → ∀ h, h ∈ (m.slots x.toNat).votedNotar ↔
    ((st.about x).voted.size ≠ 0 ∧ h = ⟨x, (st.about x).voted⟩)
  bn : ∀ x : UInt64, st.root < x → ∀ h, h ∈ (m.slots x.toNat).blockNotarized ↔ among (st.about x).notarized h = true
  over : ∀ x : UInt64, st.root < x → (m.slots x.toNat).itsOver = (st.about x).over
  bad : ∀ x : UInt64, st.root < x → (m.slots x.toNat).badWindow = (st.about x).bad
  ready : ∀ x : UInt64, st.root < x → x.toNat % 4 = 0 → ∀ h,
    h ∈ (m.slots x.toNat).parentReady ↔ among (st.about x).ready h = true
  below : ∀ n : Nat, n ≤ st.root.toNat → n - n % 4 = st.root.toNat - st.root.toNat % 4 → (m.slots n).voted = true

section
variable {P : Alpenglow.Params} (hw : P.window = 4)
include hw

/-- From `a` to `b`, the model can follow: whatever model state agrees with `a`, some events take it to one
that agrees with `b`. -/
def Step (P : Alpenglow.Params) (a b : State) : Prop :=
  ∀ m, Core a m → MInv m → ∃ evs, Core b (Alpenglow.run P m evs)

omit hw in
theorem step_refl (a : State) : Step P a a := fun _ h _ => ⟨[], h⟩

theorem step_trans {a b c : State} (h1 : Step P a b) (h2 : Step P b c) : Step P a c := by
  intro m hc hi
  obtain ⟨e1, c1⟩ := h1 m hc hi
  obtain ⟨e2, c2⟩ := h2 _ c1 (minv_run P hw hi e1)
  exact ⟨e1 ++ e2, by rw [run_append]; exact c2⟩

end

theorem held_about {st : State} {m : MState} (h : Core st m) (x : UInt64) :
    ∀ y ∈ (st.about x).held.toList, y.block.id.size ≠ 0 ∧ y.parent.id.size ≠ 0 := by
  rcases about_mem st x with e | e
  · rw [e]; simp [blank]
  · exact h.held _ e

theorem toNat_ne {x y : UInt64} (h : y ≠ x) : y.toNat ≠ x.toNat := fun e => h (UInt64.toNat_inj.mp e)

/-- A change to one slot `x`: `Voter`'s other records and the model's other slots stay as they were. -/
theorem core_at {st st' : State} {m m' : MState} (h : Core st m) (x : UInt64)
    (hroot : st'.root = st.root) (hsince : st'.since = 0) (hsent : m'.sent = st'.acts.toList.filterMap conv)
    (hpend : ∀ k, m'.pending k = none)
    (hheld : ∀ r ∈ st'.slots.toList, ∀ y ∈ r.held.toList, y.block.id.size ≠ 0 ∧ y.parent.id.size ≠ 0)
    (hother : ∀ y, y ≠ x → st'.about y = st.about y)
    (hmother : ∀ n, n ≠ x.toNat → m'.slots n = m.slots n)
    (hv : st.root < x → (m'.slots x.toNat).voted = (st'.about x).any)
    (hn : st.root ≤ x → ∀ y, y ∈ (m'.slots x.toNat).votedNotar ↔
      ((st'.about x).voted.size ≠ 0 ∧ y = ⟨x, (st'.about x).voted⟩))
    (hbn : st.root < x → ∀ y, y ∈ (m'.slots x.toNat).blockNotarized ↔ among (st'.about x).notarized y = true)
    (ho : st.root < x → (m'.slots x.toNat).itsOver = (st'.about x).over)
    (hb : st.root < x → (m'.slots x.toNat).badWindow = (st'.about x).bad)
    (hr : st.root < x → x.toNat % 4 = 0 → ∀ y, y ∈ (m'.slots x.toNat).parentReady ↔ among (st'.about x).ready y = true)
    (hup : (m.slots x.toNat).voted = true → (m'.slots x.toNat).voted = true) : Core st' m' where
  sent := hsent
  pending := hpend
  since := hsince
  root1 := by rw [hroot]; exact h.root1
  held := hheld
  voted := by
    intro y hy; rw [hroot] at hy
    by_cases e : y = x
    · subst e; exact hv hy
    · rw [hmother _ (toNat_ne e), hother _ e]; exact h.voted y hy
  notar := by
    intro y hy; rw [hroot] at hy
    by_cases e : y = x
    · subst e; exact hn hy
    · rw [hmother _ (toNat_ne e), hother _ e]; exact h.notar y hy
  bn := by
    intro y hy; rw [hroot] at hy
    by_cases e : y = x
    · subst e; exact hbn hy
    · rw [hmother _ (toNat_ne e), hother _ e]; exact h.bn y hy
  over := by
    intro y hy; rw [hroot] at hy
    by_cases e : y = x
    · subst e; exact ho hy
    · rw [hmother _ (toNat_ne e), hother _ e]; exact h.over y hy
  bad := by
    intro y hy; rw [hroot] at hy
    by_cases e : y = x
    · subst e; exact hb hy
    · rw [hmother _ (toNat_ne e), hother _ e]; exact h.bad y hy
  ready := by
    intro y hy hm; rw [hroot] at hy
    by_cases e : y = x
    · subst e; exact hr hy hm
    · rw [hmother _ (toNat_ne e), hother _ e]; exact h.ready y hy hm
  below := by
    intro n hn1 hn2; rw [hroot] at hn1 hn2
    by_cases e : n = x.toNat
    · subst e; exact hup (h.below _ hn1 hn2)
    · rw [hmother _ e]; exact h.below n hn1 hn2

/-! ## A skip -/

theorem does_since (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) : (st.does k s id).since = st.since := by
  unfold State.does; split <;> rfl


theorem core_skip {st : State} {m : MState} (h : Core st m) (x : UInt64)
    (hb : x ≤ st.root → (m.slots x.toNat).voted = true) :
    Core (st.skip x) (Alpenglow.skipOne m x.toNat) := by
  unfold State.skip Alpenglow.skipOne
  dsimp only
  by_cases c : st.root < x ∧ (st.about x).any = false
  · have hc : (decide (x > st.root) && !(st.about x).any) = true := by simp [c.1, c.2]
    rw [ite_t hc]
    have hmv : (m.slots x.toNat).voted = false := by rw [h.voted x c.1]; exact c.2
    rw [ite_f (by simp [hmv])]
    have hput := put_about_same st { st.about x with skipped := true }
    rw [about_slot] at hput
    refine core_at h x (by rw [does_root, put_root]) (by rw [does_since, put_since]; exact h.since)
      ?_ (fun k => by
        show (if k = x.toNat then none else m.pending k) = none
        split
        · rfl
        · exact h.pending k)
      ?_ (fun y hy => by rw [does_about, put_about_other _ _ _ (by rw [about_slot]; exact hy)])
      (fun n hn => by simp [hn]) (fun _ => ?_) (fun _ y => ?_) (fun _ y => ?_) (fun _ => ?_) (fun _ => ?_)
      (fun _ _ y => ?_) (fun _ => by simp)
    · rw [does_push _ _ _ _ (by rw [put_since]; exact h.since)]
      show m.sent ++ [_] = _
      rw [conv_push, put_acts, h.sent]; simp [conv]
    · intro r hr y hy
      rw [does_slots] at hr
      rcases mem_put st _ r hr with rfl | hm
      · exact held_about h x y hy
      · exact h.held r hm y hy
    · rw [does_about, hput]; simp [Slot.any]
    · rw [does_about, hput]
      have := h.notar x (UInt64.le_of_lt c.1) y
      simpa using this
    · rw [does_about, hput]; simpa using h.bn x c.1 y
    · rw [does_about, hput]; simpa using h.over x c.1
    · rw [does_about, hput]; simp [Slot.bad]
    · rw [does_about, hput]; simpa using h.ready x c.1 (by assumption) y
  · have hc : ¬ (decide (x > st.root) && !(st.about x).any) = true := by
      intro e; apply c; simp at e; exact ⟨e.1, by simpa using e.2⟩
    rw [ite_f hc]
    have hmv : (m.slots x.toNat).voted = true := by
      by_cases hl : st.root < x
      · rw [h.voted x hl]
        cases e : (st.about x).any
        · exact absurd ⟨hl, e⟩ c
        · rfl
      · exact hb (UInt64.not_lt.mp hl)
    rw [ite_t hmv]; exact h

theorem skip_noop (st : State) (x : UInt64) (h : ¬ (st.root < x ∧ (st.about x).any = false)) : st.skip x = st := by
  unfold State.skip; dsimp only
  rw [ite_f]; intro e; apply h; simp at e; exact ⟨e.1, by simpa using e.2⟩

theorem first_lt (s : UInt64) : (first s).toNat + 3 < 18446744073709551616 := by
  have := (first_mod s).1; have := (first s).toNat_lt; omega

theorem first_add_toNat (s k : UInt64) (hk : k.toNat ≤ 3) : (first s + k).toNat = (first s).toNat + k.toNat := by
  rw [UInt64.toNat_add]; have := first_lt s; exact Nat.mod_eq_of_lt (by omega)

/-- The skips of a window, one slot after another, on both sides, when one slot of it after the root is not
voted in. -/
theorem core_window {st : State} {m : MState} (h : Core st m) (s i : UInt64) (hi : i.toNat ≤ 3)
    (hk : st.root < first s + i) :
    Core (st.skipWindow s) (Alpenglow.skipOne (Alpenglow.skipOne (Alpenglow.skipOne (Alpenglow.skipOne m
      (first s).toNat) ((first s).toNat + 1)) ((first s).toNat + 2)) ((first s).toNat + 3)) := by
  have F := (first_mod s).1
  have L := first_lt s
  have hR : st.root.toNat < (first s).toNat + 4 := by
    have := UInt64.lt_iff_toNat_lt.mp hk; rw [first_add_toNat s i hi] at this; omega
  have hb : ∀ (st' : State) (m' : MState), Core st' m' → st'.root = st.root → ∀ x : UInt64,
      (first s).toNat ≤ x.toNat → x.toNat ≤ (first s).toNat + 3 → x ≤ st'.root → (m'.slots x.toNat).voted = true := by
    intro st' m' c er x l1 l2 hx
    have hx' := UInt64.le_iff_toNat_le.mp hx
    rw [er] at hx'
    exact c.below _ (by rw [er]; exact hx') (by rw [er]; omega)
  have a1 := first_add_toNat s 1 (by decide)
  have a2 := first_add_toNat s 2 (by decide)
  have a3 := first_add_toNat s 3 (by decide)
  simp only [UInt64.toNat_one] at a1
  have t2 : (2 : UInt64).toNat = 2 := rfl
  have t3 : (3 : UInt64).toNat = 3 := rfl
  rw [t2] at a2; rw [t3] at a3
  unfold State.skipWindow; dsimp only
  have c1 := core_skip h (first s) (hb st m h rfl _ (Nat.le_refl _) (by omega))
  have c2 := core_skip c1 (first s + 1) (hb _ _ c1 (skip_root _ _) _ (by omega) (by omega))
  have c3 := core_skip c2 (first s + 2) (hb _ _ c2 (by rw [skip_root, skip_root]) _ (by omega) (by omega))
  have c4 := core_skip c3 (first s + 3) (hb _ _ c3 (by rw [skip_root, skip_root, skip_root]) _ (by omega) (by omega))
  rw [a1, a2, a3] at c4
  exact c4

/-- The model's events for a skip of the window of `s`: a timeout for a slot of it not yet voted in, if any. -/
def skipEv (st : State) (s : UInt64) : List (Alpenglow.Event Block) :=
  if st.root < first s ∧ (st.about (first s)).any = false then [.timeout (first s).toNat]
  else if st.root < first s + 1 ∧ (st.about (first s + 1)).any = false then [.timeout (first s + 1).toNat]
  else if st.root < first s + 2 ∧ (st.about (first s + 2)).any = false then [.timeout (first s + 2).toNat]
  else if st.root < first s + 3 ∧ (st.about (first s + 3)).any = false then [.timeout (first s + 3).toNat]
  else []

theorem window_four {P : Alpenglow.Params} (hw : P.window = 4) (n : Nat) :
    P.windowSlots n = [n - n % 4 + 0, n - n % 4 + 1, n - n % 4 + 2, n - n % 4 + 3] := by
  simp [Alpenglow.Params.windowSlots, hw, List.range_succ]

theorem run_timeout {P : Alpenglow.Params} (hw : P.window = 4) (m : MState) (n : Nat) (hv : (m.slots n).voted = false) :
    Alpenglow.run P m [.timeout n] = Alpenglow.skipOne (Alpenglow.skipOne (Alpenglow.skipOne (Alpenglow.skipOne m
      (n - n % 4)) (n - n % 4 + 1)) (n - n % 4 + 2)) (n - n % 4 + 3) := by
  show Alpenglow.step P m (.timeout n) = _
  simp only [Alpenglow.step, hv, Alpenglow.trySkipWindow, window_four hw]
  simp

theorem core_skipWindow {P : Alpenglow.Params} (hw : P.window = 4) {st : State} {m : MState} (h : Core st m)
    (s : UInt64) : Core (st.skipWindow s) (Alpenglow.run P m (skipEv st s)) := by
  have F := (first_mod s).1
  have L := first_lt s
  have go : ∀ i : UInt64, i.toNat ≤ 3 → st.root < first s + i → (st.about (first s + i)).any = false →
      Core (st.skipWindow s) (Alpenglow.run P m [.timeout (first s + i).toNat]) := by
    intro i hi hl ha
    rw [run_timeout hw m _ (by rw [h.voted _ hl]; exact ha)]
    have e : (first s + i).toNat - (first s + i).toNat % 4 = (first s).toNat := by
      rw [first_add_toNat s i hi]; omega
    rw [e]; exact core_window h s i hi hl
  unfold skipEv
  split
  · rename_i c; have := go 0 (by decide) (by simpa using c.1) (by simpa using c.2); simpa using this
  split
  · rename_i _ c; exact go 1 (by decide) c.1 c.2
  split
  · rename_i _ _ c; exact go 2 (by decide) c.1 c.2
  split
  · rename_i _ _ _ c; exact go 3 (by decide) c.1 c.2
  · rename_i c0 c1 c2 c3
    unfold State.skipWindow; dsimp only
    rw [skip_noop _ _ c0, skip_noop _ _ c1, skip_noop _ _ c2, skip_noop _ _ c3]; exact h

theorem step_skipWindow {P : Alpenglow.Params} (hw : P.window = 4) (st : State) (s : UInt64) :
    Step P st (st.skipWindow s) := fun _ h _ => ⟨skipEv st s, core_skipWindow hw h s⟩

/-! ## A finalization vote -/

theorem among_iff (bs : Array Block) (b : Block) : among bs b = true ↔ b ∈ bs.toList := by
  constructor
  · intro h; obtain ⟨x, hx, rfl⟩ := among_mem _ _ h; exact hx
  · intro h; rw [among_eq, List.any_eq_true]; exact ⟨b, h, by simp [Block.same]⟩

/-- `b ∈ votedNotar` in the model is `Voter` having voted for `b`. -/
theorem notar_iff {st : State} {m : MState} (h : Core st m) (b : Block) (hle : st.root ≤ b.slot) (hid : b.id.size ≠ 0) :
    b ∈ (m.slots b.slot.toNat).votedNotar ↔ (st.about b.slot).voted = b.id := by
  rw [h.notar b.slot hle b]
  constructor
  · rintro ⟨_, e⟩; rw [e]
  · intro e; refine ⟨by rw [e]; exact hid, ?_⟩; rw [e]

theorem core_tryFinal {st : State} {m : MState} (h : Core st m) (b : Block) (hlt : st.root < b.slot)
    (hid : b.id.size ≠ 0)
    (hov : (st.about b.slot).over = true → ¬ (among (st.about b.slot).notarized b = true ∧
      (st.about b.slot).voted = b.id ∧ (st.about b.slot).bad = false)) :
    Core (st.tryFinal b) (Alpenglow.tryFinal m b.slot.toNat b) := by
  have hbn := h.bn b.slot hlt b
  have hvn := notar_iff h b (UInt64.le_of_lt hlt) hid
  have hbd := h.bad b.slot hlt
  unfold State.tryFinal Alpenglow.tryFinal
  dsimp only
  by_cases c : among (st.about b.slot).notarized b = true ∧ (st.about b.slot).over = false ∧
      (st.about b.slot).bad = false ∧ (st.about b.slot).voted = b.id
  · have hv : ¬ ((!among (st.about b.slot).notarized b || (st.about b.slot).over || (st.about b.slot).bad ||
        (st.about b.slot).voted != b.id) = true) := by simp [c.1, c.2.1, c.2.2.1, c.2.2.2]
    rw [ite_f hv]
    have hm : b ∈ (m.slots b.slot.toNat).blockNotarized ∧ b ∈ (m.slots b.slot.toNat).votedNotar ∧
        (m.slots b.slot.toNat).badWindow = false := ⟨hbn.mpr c.1, hvn.mpr c.2.2.2, by rw [hbd]; exact c.2.2.1⟩
    rw [ite_t hm]
    have hput := put_about_same st { st.about b.slot with over := true }
    rw [about_slot] at hput
    refine core_at h b.slot (by rw [does_root, put_root]) (by rw [does_since, put_since]; exact h.since)
      ?_ (fun k => h.pending k) ?_ (fun y hy => by rw [does_about, put_about_other _ _ _ (by rw [about_slot]; exact hy)])
      (fun n hn => by simp [hn]) (fun _ => ?_) (fun _ y => ?_) (fun _ y => ?_) (fun _ => ?_) (fun _ => ?_)
      (fun _ _ y => ?_) (fun hv => by simpa using hv)
    · rw [does_push _ _ _ _ (by rw [put_since]; exact h.since)]
      show m.sent ++ [_] = _
      rw [conv_push, put_acts, h.sent]; simp [conv]
    · intro r hr y hy
      rw [does_slots] at hr
      rcases mem_put st _ r hr with rfl | hm
      · exact held_about h b.slot y hy
      · exact h.held r hm y hy
    · rw [does_about, hput]; simpa [Slot.any] using h.voted b.slot hlt
    · rw [does_about, hput]; simpa using h.notar b.slot (UInt64.le_of_lt hlt) y
    · rw [does_about, hput]; simpa using h.bn b.slot hlt y
    · rw [does_about, hput]; simp
    · rw [does_about, hput]; simpa [Slot.bad] using hbd
    · rw [does_about, hput]; simpa using h.ready b.slot hlt (by assumption) y
  · have hv : (!among (st.about b.slot).notarized b || (st.about b.slot).over || (st.about b.slot).bad ||
        (st.about b.slot).voted != b.id) = true := by
      by_cases e1 : among (st.about b.slot).notarized b = true
      · by_cases e2 : (st.about b.slot).over = true
        · simp [e2]
        · by_cases e3 : (st.about b.slot).bad = true
          · simp [e3]
          · have e4 : (st.about b.slot).voted ≠ b.id := fun e => c ⟨e1, by simpa using e2, by simpa using e3, e⟩
            simp [e4]
      · simp at e1; simp [e1]
    rw [ite_t hv]
    have hm : ¬ (b ∈ (m.slots b.slot.toNat).blockNotarized ∧ b ∈ (m.slots b.slot.toNat).votedNotar ∧
        (m.slots b.slot.toNat).badWindow = false) := by
      rintro ⟨m1, m2, m3⟩
      have n1 := hbn.mp m1
      have n2 := hvn.mp m2
      have n3 : (st.about b.slot).bad = false := by rw [← hbd]; exact m3
      cases e : (st.about b.slot).over
      · exact c ⟨n1, e, n3, n2⟩
      · exact hov e ⟨n1, n2, n3⟩
    rw [ite_f hm]; exact h

/-! ## A vote to notarize -/

theorem checkPending_none (P : Alpenglow.Params) (st : MState) (h : ∀ k, st.pending k = none) :
    Alpenglow.checkPending P st = st := by
  unfold Alpenglow.checkPending
  generalize List.range st.horizon = l
  induction l with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.foldl_cons]
    have : Alpenglow.checkOne P st k = st := by unfold Alpenglow.checkOne; rw [h k]
    rw [this]; exact ih

/-- The model's `Block` event, for a block it votes to notarize. -/
theorem run_block {P : Alpenglow.Params} (m : MState) (B : Alpenglow.Block Block) (hp : ∀ k, m.pending k = none)
    (hv : (m.slots B.slot).voted = false)
    (hc : (P.first B.slot = true ∧ B.parent ∈ (m.slots B.slot).parentReady) ∨
      (P.first B.slot = false ∧ B.parent ∈ (m.slots (B.slot - 1)).votedNotar)) :
    Alpenglow.run P m [.block B] = Alpenglow.tryFinal (((m.send (.notar B.slot B.hash)).set B.slot { m.slots B.slot with voted := true, votedNotar := (m.slots B.slot).votedNotar ++ [B.hash] }).unpend B.slot) B.slot B.hash := by
  have ht : Alpenglow.tryNotar P m B = (true, Alpenglow.tryFinal (((m.send (.notar B.slot B.hash)).set B.slot { m.slots B.slot with voted := true, votedNotar := (m.slots B.slot).votedNotar ++ [B.hash] }).unpend B.slot) B.slot B.hash) := by
    unfold Alpenglow.tryNotar; dsimp only; rw [ite_f (by simp [hv]), ite_t hc]
  show Alpenglow.step P m (.block B) = _
  simp only [Alpenglow.step, ht]
  apply checkPending_none
  intro k
  unfold Alpenglow.tryFinal; dsimp only
  split
  · show (if k = B.slot then none else m.pending k) = none
    split
    · rfl
    · exact hp k
  · show (if k = B.slot then none else m.pending k) = none
    split
    · rfl
    · exact hp k

theorem mod4 (x : UInt64) : (x % 4).toNat = x.toNat % 4 := by simp [UInt64.toNat_mod]

theorem over_any {st : State} {m : MState} (h : Core st m) (hi : MInv m) (x : UInt64) (hx : st.root < x)
    (ho : (st.about x).over = true) : (st.about x).any = true := by
  rw [← h.over x hx] at ho
  obtain ⟨y, hy, _⟩ := hi.over _ ho
  rw [← h.voted x hx]; exact hi.notar _ y hy

theorem core_tryNotarize {P : Alpenglow.Params} (hw : P.window = 4) {st : State} {m : MState} (h : Core st m)
    (hi : MInv m) (b p : Block) (hids : b.id.size ≠ 0 ∧ p.id.size ≠ 0) :
    ∃ evs, (evs = [] ∨ evs = [.block ⟨b.slot.toNat, b, p⟩]) ∧ Core (st.tryNotarize b p).1 (Alpenglow.run P m evs) := by
  unfold State.tryNotarize
  simp only [Id.run]
  split
  · exact ⟨[], Or.inl rfl, h⟩
  · rename_i hn
    have hna : (st.about b.slot).any = false := by simp at hn; simpa using hn.1
    have hroot : st.root < b.slot := by simp at hn; exact hn.2
    have hb2 : 2 ≤ b.slot.toNat := by have := UInt64.lt_iff_toNat_lt.mp hroot; have := h.root1; omega
    have hmv : (m.slots b.slot.toNat).voted = false := by rw [h.voted _ hroot]; exact hna
    have hv0 : (st.about b.slot).voted.size = 0 := by
      unfold Slot.any at hna; simp at hna; rw [hna.1]; rfl
    have hov : (st.about b.slot).over = false := by
      cases e : (st.about b.slot).over
      · rfl
      · have := over_any h hi b.slot hroot e; rw [hna] at this; exact absurd this (by simp)
    have key : (P.first b.slot.toNat = true ∧ p ∈ (m.slots b.slot.toNat).parentReady) ∨
        (P.first b.slot.toNat = false ∧ p ∈ (m.slots (b.slot.toNat - 1)).votedNotar) →
        ∃ evs, (evs = [] ∨ evs = [.block ⟨b.slot.toNat, b, p⟩]) ∧
          Core (((st.put { st.about b.slot with voted := b.id }).does 1 b.slot b.id).tryFinal b) (Alpenglow.run P m evs) := by
      intro hc
      refine ⟨[.block ⟨b.slot.toNat, b, p⟩], Or.inr rfl, ?_⟩
      rw [run_block m ⟨b.slot.toNat, b, p⟩ h.pending hmv hc]
      dsimp only
      have hput := put_about_same st { st.about b.slot with voted := b.id }
      rw [about_slot] at hput
      have c1 : Core ((st.put { st.about b.slot with voted := b.id }).does 1 b.slot b.id)
          (((m.send (.notar b.slot.toNat b)).set b.slot.toNat { m.slots b.slot.toNat with voted := true, votedNotar := (m.slots b.slot.toNat).votedNotar ++ [b] }).unpend b.slot.toNat) := by
        refine core_at h b.slot (by rw [does_root, put_root]) (by rw [does_since, put_since]; exact h.since)
          ?_ (fun k => by
            show (if k = b.slot.toNat then none else m.pending k) = none
            split
            · rfl
            · exact h.pending k) ?_
          (fun y hy => by rw [does_about, put_about_other _ _ _ (by rw [about_slot]; exact hy)])
          (fun n hn => by simp [Alpenglow.State.unpend, hn]) (fun _ => ?_) (fun _ y => ?_) (fun _ y => ?_)
          (fun _ => ?_) (fun _ => ?_) (fun _ _ y => ?_) (fun _ => by simp [Alpenglow.State.unpend])
        · rw [does_push _ _ _ _ (by rw [put_since]; exact h.since)]
          show m.sent ++ [_] = _
          rw [conv_push, put_acts, h.sent]; simp [conv]
        · intro r hr y hy
          rw [does_slots] at hr
          rcases mem_put st _ r hr with rfl | hm
          · exact held_about h b.slot y hy
          · exact h.held r hm y hy
        · rw [does_about, hput]; simp [Slot.any, Alpenglow.State.unpend, hids.1]
        · rw [does_about, hput]
          have e0 := h.notar b.slot (UInt64.le_of_lt hroot) y
          simp only [Alpenglow.State.unpend, Alpenglow.set_slots, Alpenglow.send_slots, ite_true, List.mem_append,
            List.mem_singleton]
          constructor
          · rintro (hy | rfl)
            · exact absurd (e0.mp hy).1 (by rw [hv0]; simp)
            · exact ⟨hids.1, rfl⟩
          · rintro ⟨_, rfl⟩; right; rfl
        · rw [does_about, hput]; simpa [Alpenglow.State.unpend] using h.bn b.slot hroot y
        · rw [does_about, hput]; simpa [Alpenglow.State.unpend] using h.over b.slot hroot
        · rw [does_about, hput]; simpa [Alpenglow.State.unpend, Slot.bad] using h.bad b.slot hroot
        · rw [does_about, hput]; simpa [Alpenglow.State.unpend] using h.ready b.slot hroot (by assumption) y
      refine core_tryFinal c1 b (by rw [does_root, put_root]; exact hroot) hids.1 (fun ho => ?_)
      rw [does_about, hput] at ho; simp [hov] at ho
    split
    · rename_i hfirst
      split
      · exact ⟨[], Or.inl rfl, h⟩
      · rename_i hamong
        apply key
        left
        have hm : b.slot % 4 = 0 := by
          simp at hfirst
          rcases hfirst with e | e
          · exact e
          · rw [e] at hb2; simp at hb2
        refine ⟨by simp [Alpenglow.Params.first, hw, ← mod4, hm], ?_⟩
        rw [h.ready b.slot hroot (by rw [← mod4, hm]; rfl) p]
        simpa using hamong
    · rename_i hfirst
      split
      · exact ⟨[], Or.inl rfl, h⟩
      · rename_i hpar
        apply key
        right
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hpar
        have hm : b.slot.toNat % 4 ≠ 0 := by
          intro e; apply hfirst
          have : b.slot % 4 = 0 := UInt64.toNat_inj.mp (by rw [mod4, e]; rfl)
          simp [this]
        refine ⟨by simp [Alpenglow.Params.first, hw, hm], ?_⟩
        have hps : p.slot.toNat + 1 = b.slot.toNat := by
          have e := congrArg UInt64.toNat hpar.1
          rw [UInt64.toNat_add] at e
          have := p.slot.toNat_lt
          simp at e
          by_cases ov : p.slot.toNat + 1 < 18446744073709551616
          · rw [Nat.mod_eq_of_lt ov] at e; exact e
          · have : p.slot.toNat + 1 = 18446744073709551616 := by omega
            rw [this] at e; simp at e; omega
        have hle : st.root ≤ p.slot := by
          rw [UInt64.le_iff_toNat_le]; have := UInt64.lt_iff_toNat_lt.mp hroot; omega
        have e2 : b.slot.toNat - 1 = p.slot.toNat := by omega
        rw [e2]
        exact (notar_iff h p hle hids.2).mpr hpar.2

theorem step_tryNotarize {P : Alpenglow.Params} (hw : P.window = 4) (st : State) (b p : Block)
    (hids : b.id.size ≠ 0 ∧ p.id.size ≠ 0) : Step P st (st.tryNotarize b p).1 :=
  fun _ h hi => let ⟨evs, _, c⟩ := core_tryNotarize hw h hi b p hids; ⟨evs, c⟩

/-! ## What the model does not see -/

theorem core_congr {st st' : State} {m : MState} (h : Core st m) (hr : st'.root = st.root) (hs : st'.since = st.since)
    (hsl : st'.slots = st.slots) (ha : st'.acts.toList.filterMap conv = st.acts.toList.filterMap conv) : Core st' m where
  sent := by rw [ha]; exact h.sent
  pending := h.pending
  since := by rw [hs]; exact h.since
  root1 := by rw [hr]; exact h.root1
  held := by rw [hsl]; exact h.held
  voted := fun x hx => by rw [about_of_slots hsl]; rw [hr] at hx; exact h.voted x hx
  notar := fun x hx => by rw [about_of_slots hsl]; rw [hr] at hx; exact h.notar x hx
  bn := fun x hx => by rw [about_of_slots hsl]; rw [hr] at hx; exact h.bn x hx
  over := fun x hx => by rw [about_of_slots hsl]; rw [hr] at hx; exact h.over x hx
  bad := fun x hx => by rw [about_of_slots hsl]; rw [hr] at hx; exact h.bad x hx
  ready := fun x hx => by rw [about_of_slots hsl]; rw [hr] at hx; exact h.ready x hx
  below := fun n h1 h2 => by rw [hr] at h1 h2; exact h.below n h1 h2

theorem core_mcongr {st : State} {m m' : MState} (h : Core st m) (hs : m'.slots = m.slots) (hse : m'.sent = m.sent)
    (hp : m'.pending = m.pending) : Core st m' where
  sent := by rw [hse]; exact h.sent
  pending := fun k => by rw [hp]; exact h.pending k
  since := h.since
  root1 := h.root1
  held := h.held
  voted := fun x hx => by rw [hs]; exact h.voted x hx
  notar := fun x hx => by rw [hs]; exact h.notar x hx
  bn := fun x hx => by rw [hs]; exact h.bn x hx
  over := fun x hx => by rw [hs]; exact h.over x hx
  bad := fun x hx => by rw [hs]; exact h.bad x hx
  ready := fun x hx => by rw [hs]; exact h.ready x hx
  below := fun n h1 h2 => by rw [hs]; exact h.below n h1 h2

/-- A record put in that changes nothing the model sees (in a slot that is not the first of its window, or not
after the root, the parents ready are not seen). -/
theorem core_put_same {st : State} {m : MState} (h : Core st m) (r : Slot) (x : UInt64) (hx : r.slot = x)
    (hheld : ∀ y ∈ r.held.toList, y.block.id.size ≠ 0 ∧ y.parent.id.size ≠ 0)
    (hv : r.voted = (st.about x).voted) (hs : r.skipped = (st.about x).skipped)
    (ho : r.over = (st.about x).over) (hf : r.fallbacks = (st.about x).fallbacks)
    (hsf : r.skipFallback = (st.about x).skipFallback) (hn : r.notarized = (st.about x).notarized)
    (hr : st.root < x → x.toNat % 4 = 0 → r.ready = (st.about x).ready) : Core (st.put r) m := by
  subst hx
  have hput := put_about_same st r
  refine core_at (m' := m) h r.slot (put_root _ _) (by rw [put_since]; exact h.since) (by rw [put_acts]; exact h.sent)
    h.pending ?_ (fun y hy => put_about_other _ _ _ hy) (fun _ _ => rfl) (fun hl => ?_) (fun hl y => ?_)
    (fun hl y => ?_) (fun hl => ?_) (fun hl => ?_) (fun hl hm y => ?_) id
  · intro r' hr' y hy
    rcases mem_put st r r' hr' with rfl | hm
    · exact hheld y hy
    · exact h.held r' hm y hy
  · rw [hput, h.voted _ hl]; simp [Slot.any, hv, hs]
  · rw [hput, hv]; exact h.notar _ hl y
  · rw [hput, hn]; exact h.bn _ hl y
  · rw [hput, ho]; exact h.over _ hl
  · rw [hput, h.bad _ hl]; simp [Slot.bad, hs, hf, hsf]
  · rw [hput, hr hl hm]; exact h.ready _ hl hm y

theorem step_does_other (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) (hk : 6 ≤ k) {P : Alpenglow.Params} :
    Step P st (st.does k s id) := fun _ h _ =>
  ⟨[], core_congr h (does_root _ _ _ _) (does_since _ _ _ _) (does_slots _ _ _ _)
    (by rw [does_push _ _ _ _ h.since, conv_push, conv_other ⟨k, s, id⟩ hk]; simp)⟩

theorem step_wants (st : State) (b : Block) {P : Alpenglow.Params} : Step P st (st.wants b) := by
  unfold State.wants; split
  · exact step_refl _
  · exact step_does_other _ _ _ _ (by decide)

theorem step_startTimers (st : State) (slot now : UInt64) {P : Alpenglow.Params} : Step P st (st.startTimers slot now) := by
  rw [startTimers_eq]; split
  · exact step_refl _
  · exact fun _ h _ => ⟨[], core_congr h rfl rfl rfl rfl⟩

theorem step_highest (st : State) (x : UInt64) {P : Alpenglow.Params} : Step P st { st with highest := x } :=
  fun _ h _ => ⟨[], core_congr h rfl rfl rfl rfl⟩

theorem step_tryWaiting {P : Alpenglow.Params} (hw : P.window = 4) (st0 : State) : Step P st0 st0.tryWaiting := by
  intro m h hi
  suffices hs : Step P st0 st0.tryWaiting from hs m h hi
  unfold State.tryWaiting
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s => Step P st0 s) _ _ _ ?_ (step_refl st0)
  intro r hr s hs
  show Step P st0 (forIn (m := Id) r.held s _)
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s => Step P st0 s) _ _ _ ?_ hs
  intro hh hm s hs
  exact step_trans hw hs (step_tryNotarize hw _ _ _ (h.held r hr hh hm))

/-! ## Parents ready -/

theorem run_parentReady {P : Alpenglow.Params} (m : MState) (s : Nat) (b : Block) (n : Nat)
    (hp : ∀ k, m.pending k = none) :
    (Alpenglow.run P m [.parentReady s b n]).slots = (m.set s { m.slots s with parentReady := (m.slots s).parentReady ++ [b] }).slots ∧
    (Alpenglow.run P m [.parentReady s b n]).sent = m.sent ∧
    (Alpenglow.run P m [.parentReady s b n]).pending = m.pending := by
  show (Alpenglow.step P m (.parentReady s b n)).slots = _ ∧ (Alpenglow.step P m (.parentReady s b n)).sent = _ ∧
    (Alpenglow.step P m (.parentReady s b n)).pending = _
  simp only [Alpenglow.step]
  rw [checkPending_none P (m.set s { m.slots s with parentReady := (m.slots s).parentReady ++ [b] }) hp]
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- A parent ready for a slot after the root, noted: the model's `ParentReady` if the slot is the first of
its window. -/
theorem core_ready {P : Alpenglow.Params} {st0 : State} {m : MState} (h : Core st0 m) (slot : UInt64) (p : Block)
    (now : UInt64) (hlt : st0.root < slot) :
    Core (st0.put { st0.about slot with ready := (st0.about slot).ready.push p })
      (Alpenglow.run P m (if slot.toNat % 4 = 0 then [.parentReady slot.toNat p now.toNat] else [])) := by
  have hput := put_about_same st0 { st0.about slot with ready := (st0.about slot).ready.push p }
  rw [about_slot] at hput
  by_cases hm : slot.toNat % 4 = 0
  · rw [ite_t hm]
    obtain ⟨e1, e2, e3⟩ := run_parentReady (P := P) m slot.toNat p now.toNat h.pending
    refine core_at h slot (put_root _ _) (by rw [put_since]; exact h.since) (by rw [e2, put_acts]; exact h.sent)
      (fun k => by rw [e3]; exact h.pending k) ?_
      (fun y hy => put_about_other _ _ _ (by rw [about_slot]; exact hy))
      (fun n hn => by rw [e1]; simp [hn]) (fun _ => ?_) (fun _ y => ?_) (fun _ y => ?_) (fun _ => ?_)
      (fun _ => ?_) (fun _ _ y => ?_) (fun hv => by rw [e1]; simpa using hv)
    · intro r' hr' y hy
      rcases mem_put st0 _ r' hr' with rfl | hm'
      · exact held_about h slot y hy
      · exact h.held r' hm' y hy
    · rw [e1, hput]; simpa [Slot.any] using h.voted slot hlt
    · rw [e1, hput]; simpa using h.notar slot (UInt64.le_of_lt hlt) y
    · rw [e1, hput]; simpa using h.bn slot hlt y
    · rw [e1, hput]; simpa using h.over slot hlt
    · rw [e1, hput]; simpa [Slot.bad] using h.bad slot hlt
    · rw [e1, hput]
      simp only [Alpenglow.set_slots, ite_true, List.mem_append, List.mem_singleton]
      rw [h.ready slot hlt hm y, among_iff, among_iff]
      simp
  · rw [ite_f hm]
    exact core_put_same h _ slot (about_slot _ _) (held_about h slot) rfl rfl rfl rfl rfl rfl
      (fun _ hm' => absurd hm' hm)

theorem step_parentReady {P : Alpenglow.Params} (hw : P.window = 4) (st0 : State) (slot : UInt64) (p : Block)
    (now : UInt64) : Step P st0 (st0.parentReady slot p now) := by
  unfold State.parentReady
  split
  · exact step_refl _
  · rename_i hn
    have hlt : st0.root < slot := UInt64.not_le.mp hn
    dsimp only
    have s1 : Step P st0 (if among (st0.about slot).ready p then st0 else st0.put { st0.about slot with ready := (st0.about slot).ready.push p }) := by
      split
      · exact step_refl _
      · exact fun m h _ => ⟨_, core_ready h slot p now hlt⟩
    have s2 := step_trans hw s1 (step_tryWaiting hw _)
    have s3 := step_trans hw s2 (step_startTimers _ slot now)
    exact step_trans hw s3 (step_highest _ _)

/-! ## Fallback votes -/

theorem first_toNat (s : UInt64) : (first s).toNat = s.toNat - s.toNat % 4 := by
  have h1 : (s % 4).toNat ≤ s.toNat := by simp [UInt64.toNat_mod]; omega
  unfold first; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)]; simp [UInt64.toNat_mod]

/-- After a skip of the window of `s`, with `s` after the root, the model has every slot of the window voted in. -/
theorem window_voted {P : Alpenglow.Params} (hw : P.window = 4) {st : State} {m : MState} (h : Core st m)
    (s : UInt64) (hs : st.root < s)
    (hall : ∀ k : UInt64, k < 4 → st.root < first s + k → (st.about (first s + k)).any = true) :
    ∀ n ∈ P.windowSlots s.toNat, (m.slots n).voted = true := by
  intro n hn
  rw [mem_window P hw] at hn
  have F := first_toNat s
  have L := first_lt s
  have hsr := UInt64.lt_iff_toNat_lt.mp hs
  have hn4 : n % 4 < 4 := Nat.mod_lt _ (by decide)
  let k : UInt64 := UInt64.ofNat (n % 4)
  have hk : k.toNat = n % 4 := by
    show (UInt64.ofNat (n % 4)).toNat = n % 4
    simp; omega
  have hfk : (first s + k).toNat = n := by rw [first_add_toNat s k (by omega), hk]; omega
  by_cases hl : st.root < first s + k
  · rw [← hfk, h.voted _ hl]; exact hall k (by rw [UInt64.lt_iff_toNat_lt, hk]; simp; omega) hl
  · have hle := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hl)
    rw [hfk] at hle
    exact h.below n hle (by omega)

theorem trySkipWindow_noop (P : Alpenglow.Params) (m : MState) (s : Nat)
    (h : ∀ n ∈ P.windowSlots s, (m.slots n).voted = true) : Alpenglow.trySkipWindow P m s = m := by
  unfold Alpenglow.trySkipWindow
  generalize P.windowSlots s = l at h
  induction l with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.foldl_cons]
    have : Alpenglow.skipOne m k = m := by
      unfold Alpenglow.skipOne; rw [ite_t (h k (by simp))]
    rw [this]; exact ih (fun n hn => h n (by simp [hn]))

theorem skipWindow_all (st : State) (s : UInt64) :
    ∀ k : UInt64, k < 4 → (st.skipWindow s).root < first s + k → ((st.skipWindow s).about (first s + k)).any = true :=
  fun k hk hl => skipWindow_live st s k hk (by rwa [skipWindow_root] at hl)

theorem core_nfCast {P : Alpenglow.Params} (hw : P.window = 4) {st : State} {m : MState} (h : Core st m) (b : Block)
    (hlt : st.root < b.slot)
    (hall : ∀ k : UInt64, k < 4 → st.root < first b.slot + k → (st.about (first b.slot + k)).any = true)
    (hn : ¬ ((st.about b.slot).over || !(st.about b.slot).any || has (st.about b.slot).fallbacks b.id) = true) :
    Core ((st.put { st.about b.slot with fallbacks := (st.about b.slot).fallbacks.push b.id }).does 4 b.slot b.id)
      (Alpenglow.run P m [.safeToNotar b.slot.toNat b]) := by
  have hov : (st.about b.slot).over = false := by
    cases e : (st.about b.slot).over
    · rfl
    · simp [e] at hn
  have hrun : Alpenglow.run P m [.safeToNotar b.slot.toNat b] =
      (m.send (.notarFallback b.slot.toNat b)).set b.slot.toNat { m.slots b.slot.toNat with badWindow := true } := by
    show Alpenglow.step P m (.safeToNotar b.slot.toNat b) = _
    simp only [Alpenglow.step]
    rw [trySkipWindow_noop P m _ (window_voted hw h b.slot hlt hall)]
    rw [ite_t (by rw [h.over _ hlt]; exact hov)]
  rw [hrun]
  have hput := put_about_same st { st.about b.slot with fallbacks := (st.about b.slot).fallbacks.push b.id }
  rw [about_slot] at hput
  refine core_at h b.slot (by rw [does_root, put_root]) (by rw [does_since, put_since]; exact h.since)
    ?_ (fun k => h.pending k) ?_ (fun y hy => by rw [does_about, put_about_other _ _ _ (by rw [about_slot]; exact hy)])
    (fun n hn => by simp [hn]) (fun _ => ?_) (fun _ y => ?_) (fun _ y => ?_) (fun _ => ?_) (fun _ => ?_)
    (fun _ _ y => ?_) (fun hv => by simpa using hv)
  · rw [does_push _ _ _ _ (by rw [put_since]; exact h.since)]
    show m.sent ++ [_] = _
    rw [conv_push, put_acts, h.sent]; simp [conv]
  · intro r hr y hy
    rw [does_slots] at hr
    rcases mem_put st _ r hr with rfl | hm
    · exact held_about h b.slot y hy
    · exact h.held r hm y hy
  · rw [does_about, hput]; simpa [Slot.any] using h.voted b.slot hlt
  · rw [does_about, hput]; simpa using h.notar b.slot (UInt64.le_of_lt hlt) y
  · rw [does_about, hput]; simpa using h.bn b.slot hlt y
  · rw [does_about, hput]; simpa using h.over b.slot hlt
  · rw [does_about, hput]; simp [Slot.bad]
  · rw [does_about, hput]; simpa using h.ready b.slot hlt (by assumption) y

theorem step_nfCast {P : Alpenglow.Params} (hw : P.window = 4) (st : State) (b : Block) (hlt : st.root < b.slot)
    (hall : ∀ k : UInt64, k < 4 → st.root < first b.slot + k → (st.about (first b.slot + k)).any = true) :
    Step P st (if (st.about b.slot).over || !(st.about b.slot).any || has (st.about b.slot).fallbacks b.id then st
      else (st.put { st.about b.slot with fallbacks := (st.about b.slot).fallbacks.push b.id }).does 4 b.slot b.id) := by
  split
  · exact step_refl _
  · rename_i hn
    exact fun m h _ => ⟨_, core_nfCast hw h b hlt hall hn⟩

theorem step_notarFallback {P : Alpenglow.Params} (hw : P.window = 4) (st0 : State) (b : Block) :
    Step P st0 (st0.notarFallback b) := by
  unfold State.notarFallback
  split
  · exact step_refl _
  rename_i hroot
  dsimp only
  exact step_trans hw (step_skipWindow hw st0 b.slot)
    (step_nfCast hw _ b (by rw [skipWindow_root]; exact UInt64.not_le.mp hroot) (skipWindow_all st0 b.slot))

theorem core_sfCast {P : Alpenglow.Params} (hw : P.window = 4) {st : State} {m : MState} (h : Core st m) (s : UInt64)
    (hall : ∀ k : UInt64, k < 4 → st.root < first s + k → (st.about (first s + k)).any = true)
    (hn : ¬ (s <= st.root || (st.about s).over || !(st.about s).any || (st.about s).skipFallback) = true) :
    Core ((st.put { st.about s with skipFallback := true }).does 5 s ByteArray.empty)
      (Alpenglow.run P m [.safeToSkip s.toNat]) := by
  have hlt : st.root < s := by
    cases e : decide (s ≤ st.root)
    · simpa using e
    · simp at e; simp [e] at hn
  have hov : (st.about s).over = false := by
    cases e : (st.about s).over
    · rfl
    · simp [e] at hn
  have hrun : Alpenglow.run P m [.safeToSkip s.toNat] =
      (m.send (.skipFallback s.toNat)).set s.toNat { m.slots s.toNat with badWindow := true } := by
    show Alpenglow.step P m (.safeToSkip s.toNat) = _
    simp only [Alpenglow.step]
    rw [trySkipWindow_noop P m _ (window_voted hw h s hlt hall)]
    rw [ite_t (by rw [h.over _ hlt]; exact hov)]
  rw [hrun]
  have hput := put_about_same st { st.about s with skipFallback := true }
  rw [about_slot] at hput
  refine core_at h s (by rw [does_root, put_root]) (by rw [does_since, put_since]; exact h.since)
    ?_ (fun k => h.pending k) ?_ (fun y hy => by rw [does_about, put_about_other _ _ _ (by rw [about_slot]; exact hy)])
    (fun n hn => by simp [hn]) (fun _ => ?_) (fun _ y => ?_) (fun _ y => ?_) (fun _ => ?_) (fun _ => ?_)
    (fun _ _ y => ?_) (fun hv => by simpa using hv)
  · rw [does_push _ _ _ _ (by rw [put_since]; exact h.since)]
    show m.sent ++ [_] = _
    rw [conv_push, put_acts, h.sent]; simp [conv]
  · intro r hr y hy
    rw [does_slots] at hr
    rcases mem_put st _ r hr with rfl | hm
    · exact held_about h s y hy
    · exact h.held r hm y hy
  · rw [does_about, hput]; simpa [Slot.any] using h.voted s hlt
  · rw [does_about, hput]; simpa using h.notar s (UInt64.le_of_lt hlt) y
  · rw [does_about, hput]; simpa using h.bn s hlt y
  · rw [does_about, hput]; simpa using h.over s hlt
  · rw [does_about, hput]; simp [Slot.bad]
  · rw [does_about, hput]; simpa using h.ready s hlt (by assumption) y

theorem step_sfCast {P : Alpenglow.Params} (hw : P.window = 4) (st : State) (s : UInt64)
    (hall : ∀ k : UInt64, k < 4 → st.root < first s + k → (st.about (first s + k)).any = true) :
    Step P st (if s <= st.root || (st.about s).over || !(st.about s).any || (st.about s).skipFallback then st
      else (st.put { st.about s with skipFallback := true }).does 5 s ByteArray.empty) := by
  split
  · exact step_refl _
  · rename_i hn
    exact fun m h _ => ⟨_, core_sfCast hw h s hall hn⟩

theorem step_skipFallbackVote {P : Alpenglow.Params} (hw : P.window = 4) (st0 : State) (s : UInt64) :
    Step P st0 (st0.skipFallbackVote s) := by
  unfold State.skipFallbackVote; dsimp only
  exact step_trans hw (step_skipWindow hw st0 s) (step_sfCast hw _ s (skipWindow_all st0 s))

theorem step_trySafe {P : Alpenglow.Params} (hw : P.window = 4) (st0 : State) : Step P st0 st0.trySafe := by
  unfold State.trySafe
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s => Step P st0 s) _ _ _ ?_ (step_refl st0)
  intro r _ s hs
  show Step P st0 (forIn (m := Id) r.safe s _)
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s => Step P st0 s) _ _ _ ?_ hs
  intro b _ s hs
  split
  · exact step_trans hw hs (step_notarFallback hw _ _)
  split
  · rw [← Array.forIn_toList]
    have inner := forIn_mem (fun p : State × Bool => Step P st0 p.1) r.held.toList (s, false)
      (fun h p => if h.block.same b = true then
          if p.fst.certifiedParent h.parent = true then pure (ForInStep.yield (p.fst.notarFallback b, true))
          else pure (ForInStep.yield (p.fst, true))
        else pure (ForInStep.yield (p.fst, p.snd)))
      (by
        intro hh _ p hp
        split
        · split
          · exact step_trans hw hp (step_notarFallback hw _ _)
          · exact hp
        · exact hp) hs
    generalize forIn (m := Id) r.held.toList (s, false) _ = res at inner ⊢
    show Step P st0 (if (!res.snd) = true then pure (ForInStep.yield (res.fst.wants b)) else pure (ForInStep.yield res.fst) : Id _).value
    split
    · exact step_trans hw inner (step_wants _ _)
    · exact inner
  · exact hs

theorem step_withSafe {P : Alpenglow.Params} (hw : P.window = 4) (st : State) (slot : UInt64) (safe : Array Block) :
    Step P st (st.withSafe slot safe) := by
  unfold State.withSafe; dsimp only
  split
  · have s1 : Step P st (st.put { st.about slot with safe := safe }) := fun _ h _ =>
      ⟨[], core_put_same h _ slot (about_slot _ _) (held_about h slot) rfl rfl rfl rfl rfl rfl (fun _ _ => rfl)⟩
    exact step_trans hw s1 (step_trySafe hw _)
  · exact step_refl _

theorem step_weigh {P : Alpenglow.Params} (hw : P.window = 4) (st : State) (slot : UInt64)
    (notar : Array (ByteArray × UInt64)) (skip total : UInt64) : Step P st (st.weigh slot notar skip total) := by
  unfold State.weigh; dsimp only
  split
  · exact step_refl _
  · split
    · exact step_trans hw (step_withSafe hw _ _ _) (step_skipFallbackVote hw _ _)
    · exact step_withSafe hw _ _ _

/-! ## The root moves -/

theorem best_loop_any (st : State) (l : List Block) (init : Block) :
    forIn (m := Id) l init (bestStep st) = init ∨ (st.about (forIn (m := Id) l init (bestStep st)).slot).any = true := by
  induction l generalizing init with
  | nil => left; rfl
  | cons b rest ih =>
    rw [List.forIn_cons]
    by_cases hc : (decide (b.slot > init.slot) && (st.about b.slot).any && (st.about b.slot).holds b) = true
    · have : bestStep st b init = pure (ForInStep.yield b) := by simp only [bestStep, hc, ite_true]
      rw [this]
      show forIn rest b (bestStep st) = init ∨ (st.about (forIn rest b (bestStep st)).slot).any = true
      rcases ih b with e | e
      · right; rw [e]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.1.2
      · right; exact e
    · have : bestStep st b init = pure (ForInStep.yield init) := by simp only [bestStep, hc]; rfl
      rw [this]
      exact ih init

theorem best_any (st : State) (h : st.root < st.best.slot) : (st.about st.best.slot).any = true := by
  have e : st.best = forIn (m := Id) st.final.toList ⟨st.root, ByteArray.empty⟩ (bestStep st) := by
    unfold State.best; simp only [Id.run]; rw [← Array.forIn_toList]; rfl
  rcases best_loop_any st st.final.toList ⟨st.root, ByteArray.empty⟩ with e' | e'
  · rw [e, e'] at h; exact absurd h (UInt64.lt_irrefl _)
  · rw [e]; exact e'

/-- In the model, the slots of a window up to one voted in are voted in. -/
theorem minv_chain {m : MState} (hi : MInv m) (y : Nat) (hy : (m.slots y).voted = true) :
    ∀ d n, n + d = y → n - n % 4 = y - y % 4 → (m.slots n).voted = true := by
  intro d
  induction d generalizing y with
  | zero => intro n hn _; rw [show n = y by omega]; exact hy
  | succ d ih =>
    intro n hn hw4
    have hm : y % 4 ≠ 0 := by omega
    exact ih (y - 1) (hi.down y hy hm) n (by omega) (by omega)

theorem core_tryRoot {st : State} {m : MState} (h : Core st m) (hi : MInv m) : Core st.tryRoot m := by
  by_cases hb : st.best.slot ≤ st.root
  · have : st.tryRoot = st := by unfold State.tryRoot; simp only [Id.run, hb, ite_true]; rfl
    rw [this]; exact h
  · show Core st.tryRoot m
    rw [tryRoot_eq st hb]
    have hlt : st.root < st.best.slot := UInt64.not_le.mp hb
    have hany := best_any st hlt
    have hmv : (m.slots st.best.slot.toNat).voted = true := by rw [h.voted _ hlt]; exact hany
    have hs : (forIn (m := Id) st.slots (Array.emptyWithCapacity st.slots.size) (keepStep st.best.slot)).toList =
        st.slots.toList.filter (fun s => decide (s.slot ≥ st.best.slot)) := by
      rw [← Array.forIn_toList, keep_slots]; simp
    generalize forIn (m := Id) st.slots (Array.emptyWithCapacity st.slots.size) (keepStep st.best.slot) = S at hs
    generalize forIn (m := Id) st.final (Array.emptyWithCapacity 4) (keepFinal st.best.slot) = F
    generalize forIn (m := Id) st.timers (Array.emptyWithCapacity st.timers.size) (keepTimer st.best.slot) = T
    have he : ∀ x, st.best.slot ≤ x →
        ({ st with root := st.best.slot, rootId := st.best.id, slots := S, final := F, timers := T } : State).about x = st.about x := by
      intro x hx
      rw [about_eq, about_eq]
      show (S.toList.find? _).getD _ = _
      rw [hs, find_keep _ _ _ hx]
    have hb1 := UInt64.lt_iff_toNat_lt.mp hlt
    have c1 : Core ({ st with root := st.best.slot, rootId := st.best.id, slots := S, final := F, timers := T } : State) m :=
      ⟨h.sent, h.pending, h.since, by show 1 ≤ st.best.slot.toNat; have := h.root1; omega,
        fun r hr y hy => by
          change r ∈ S.toList at hr; rw [hs] at hr; exact h.held r (List.mem_filter.mp hr).1 y hy,
        fun x hx => by rw [he x (UInt64.le_of_lt hx)]; exact h.voted x (UInt64.lt_trans hlt hx),
        fun x hx => by rw [he x hx]; exact h.notar x (UInt64.le_trans (UInt64.le_of_lt hlt) hx),
        fun x hx => by rw [he x (UInt64.le_of_lt hx)]; exact h.bn x (UInt64.lt_trans hlt hx),
        fun x hx => by rw [he x (UInt64.le_of_lt hx)]; exact h.over x (UInt64.lt_trans hlt hx),
        fun x hx => by rw [he x (UInt64.le_of_lt hx)]; exact h.bad x (UInt64.lt_trans hlt hx),
        fun x hx => by rw [he x (UInt64.le_of_lt hx)]; exact h.ready x (UInt64.lt_trans hlt hx),
        fun n h1 h2 => by
          have h1' : n ≤ st.best.slot.toNat := h1
          have h2' : n - n % 4 = st.best.slot.toNat - st.best.slot.toNat % 4 := h2
          exact minv_chain hi _ hmv (st.best.slot.toNat - n) n (by omega) h2'⟩
    exact core_congr c1 (does_root _ _ _ _) (does_since _ _ _ _) (does_slots _ _ _ _)
      (by rw [does_push ({ st with root := st.best.slot, rootId := st.best.id, slots := S, final := F, timers := T } : State) _ _ _ h.since,
        conv_push, conv_other ⟨20, _, _⟩ (by show (6 : UInt8) ≤ 20; decide)]; simp)

theorem step_tryRoot {P : Alpenglow.Params} (st : State) : Step P st st.tryRoot :=
  fun _ h hi => ⟨[], core_tryRoot h hi⟩

/-! ## Finality -/

theorem step_armFinal {P : Alpenglow.Params} (hw : P.window = 4) (st0 : State) (b : Block) (now : UInt64) :
    Step P st0 (st0.armFinal b now) := by
  unfold State.armFinal
  simp only [Id.run]
  split
  · rw [← Array.forIn_toList]
    refine forIn_mem (fun s => Step P st0 s) _ _ _ ?_ (step_refl _)
    intro hh _ s hs
    split
    · exact step_trans hw hs (step_parentReady hw _ _ _ _)
    · exact hs
  · exact step_refl _

theorem step_settle {P : Alpenglow.Params} (hw : P.window = 4) (st0 : State) (b : Block) (now : UInt64) :
    Step P st0 (st0.settle b now) := by
  unfold State.settle; dsimp only
  split
  · exact step_trans hw (step_tryRoot st0) (step_armFinal hw _ _ _)
  · exact step_tryRoot st0

theorem step_finalized {P : Alpenglow.Params} (hw : P.window = 4) (st0 : State) (b : Block) (now : UInt64) :
    Step P st0 (st0.finalized b now) := by
  unfold State.finalized
  dsimp only
  have h0 : Step P st0 (if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0) := by
    split
    · exact fun _ h _ => ⟨[], core_congr h rfl rfl rfl rfl⟩
    · exact step_refl _
  generalize (if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0) = st at h0 ⊢
  split
  · exact h0
  · split
    · exact step_trans hw h0 (step_settle hw _ _ _)
    · have e1 : Step P st ({ st with final := st.final.push b } : State) := fun _ h _ => ⟨[], core_congr h rfl rfl rfl rfl⟩
      exact step_trans hw h0 (step_trans hw (step_trans hw e1 (step_wants _ b)) (step_settle hw _ _ _))

/-! ## Certificates -/

theorem step_spread {P : Alpenglow.Params} (hw : P.window = 4) (st0 : State) (from_ : UInt64) (parents : Array Block)
    (now : UInt64) : Step P st0 (st0.spread from_ parents now) := by
  unfold State.spread
  simp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine forIn_value (fun p : State × UInt64 => Step P st0 p.1) _ (st0, from_) _ ?_ (step_refl st0)
  intro _ p hp
  rw [← Array.forIn_toList]
  have inner := forIn_mem (fun s => Step P st0 s) parents.toList p.1
    (fun q s => if (!among (s.about p.2).ready q) = true then
        pure (ForInStep.yield (if (p.2 % 4 == 0) = true then s.parentReady p.2 q now
          else s.put { s.about p.2 with ready := (s.about p.2).ready.push q }))
      else pure (ForInStep.yield s))
    (by
      intro q _ s hs
      split
      · show Step P st0 (if (p.2 % 4 == 0) = true then s.parentReady p.2 q now
          else s.put { s.about p.2 with ready := (s.about p.2).ready.push q })
        split
        · exact step_trans hw hs (step_parentReady hw _ _ _ _)
        · rename_i h4
          refine step_trans hw hs (fun m h _ => ⟨[], core_put_same h _ p.2 (about_slot _ _) (held_about h _)
            rfl rfl rfl rfl rfl rfl (fun _ hm => ?_)⟩)
          exfalso; apply h4
          have : p.2 % 4 = 0 := UInt64.toNat_inj.mp (by rw [mod4, hm]; rfl)
          simp [this]
      · exact hs) hp
  generalize forIn (m := Id) parents.toList p.1 _ = res at inner ⊢
  show (fun p : State × UInt64 => Step P st0 p.1)
    ((if (!(res.about p.2).skipCert) = true then pure (ForInStep.done (res, p.2)) else pure (ForInStep.yield (res, p.2 + 1)) : Id _).value)
  split
  · exact inner
  · exact inner

theorem step_certifiedAbove {P : Alpenglow.Params} (hw : P.window = 4) (st : State) (b : Block) (now floor : UInt64) :
    Step P st (st.certifiedAbove b now floor) := by
  unfold State.certifiedAbove
  dsimp only
  split
  · exact step_refl _
  · have s1 : Step P st (st.put { st.about b.slot with certified := (st.about b.slot).certified.push b }) := fun _ h _ =>
      ⟨[], core_put_same h _ b.slot (about_slot _ _) (held_about h _) rfl rfl rfl rfl rfl rfl (fun _ _ => rfl)⟩
    have s2 := step_trans hw s1
      (step_spread hw _ (b.slot + 1) ((Array.emptyWithCapacity 1 : Array Block).push b) now)
    generalize (st.put { st.about b.slot with certified := (st.about b.slot).certified.push b }).spread (b.slot + 1) ((Array.emptyWithCapacity 1 : Array Block).push b) now = s at s2 ⊢
    split
    · exact step_trans hw s2 (step_trySafe hw _)
    · exact s2

theorem step_certifiedBlock {P : Alpenglow.Params} (hw : P.window = 4) (st : State) (b : Block) (now : UInt64) :
    Step P st (st.certifiedBlock b now) := step_certifiedAbove hw _ _ _ _

/-- A notarization certificate for a block not yet known notarized: the model's `BlockNotarized`. -/
theorem core_notarized {P : Alpenglow.Params} {st0 : State} {m : MState} (h : Core st0 m) (hi : MInv m) (slot : UInt64)
    (id : ByteArray) (hid : id.size ≠ 0) (hlt : st0.root < slot) (hnm : ¬ among (st0.about slot).notarized ⟨slot, id⟩ = true) :
    Core ((st0.put { st0.about slot with notarized := (st0.about slot).notarized.push ⟨slot, id⟩ }).tryFinal ⟨slot, id⟩)
      (Alpenglow.run P m [.blockNotarized slot.toNat ⟨slot, id⟩]) := by
  have hrun : Alpenglow.run P m [.blockNotarized slot.toNat ⟨slot, id⟩] =
      Alpenglow.tryFinal (m.set slot.toNat { m.slots slot.toNat with blockNotarized := (m.slots slot.toNat).blockNotarized ++ [⟨slot, id⟩] }) slot.toNat ⟨slot, id⟩ := rfl
  rw [hrun]
  have hput := put_about_same st0 { st0.about slot with notarized := (st0.about slot).notarized.push ⟨slot, id⟩ }
  rw [about_slot] at hput
  have c1 : Core (st0.put { st0.about slot with notarized := (st0.about slot).notarized.push ⟨slot, id⟩ })
      (m.set slot.toNat { m.slots slot.toNat with blockNotarized := (m.slots slot.toNat).blockNotarized ++ [⟨slot, id⟩] }) := by
    refine core_at h slot (put_root _ _) (by rw [put_since]; exact h.since) (by rw [put_acts]; exact h.sent)
      h.pending ?_ (fun y hy => put_about_other _ _ _ (by rw [about_slot]; exact hy))
      (fun n hn => by simp [hn]) (fun _ => ?_) (fun _ y => ?_) (fun _ y => ?_) (fun _ => ?_) (fun _ => ?_)
      (fun _ _ y => ?_) (fun hv => by simpa using hv)
    · intro r' hr' y hy
      rcases mem_put st0 _ r' hr' with rfl | hm'
      · exact held_about h slot y hy
      · exact h.held r' hm' y hy
    · rw [hput]; simpa [Slot.any] using h.voted slot hlt
    · rw [hput]; simpa using h.notar slot (UInt64.le_of_lt hlt) y
    · rw [hput]
      simp only [Alpenglow.set_slots, ite_true, List.mem_append, List.mem_singleton]
      rw [h.bn slot hlt y, among_iff, among_iff]
      simp
    · rw [hput]; simpa using h.over slot hlt
    · rw [hput]; simpa [Slot.bad] using h.bad slot hlt
    · rw [hput]; simpa using h.ready slot hlt (by assumption) y
  refine core_tryFinal c1 ⟨slot, id⟩ (by rw [put_root]; exact hlt) hid (fun ho => ?_)
  have ho' : (st0.about slot).over = true := by
    have := ho; simp only at this; rw [hput] at this; exact this
  rintro ⟨_, hv, _⟩
  have hv' : (st0.about slot).voted = id := by
    have := hv; simp only at this; rw [hput] at this; exact this
  rw [← h.over slot hlt] at ho'
  obtain ⟨y, hy1, hy2⟩ := hi.over _ ho'
  obtain ⟨_, hyeq⟩ := (h.notar slot (UInt64.le_of_lt hlt) y).mp hy1
  have := (h.bn slot hlt y).mp hy2
  rw [hyeq, hv'] at this
  exact hnm this

theorem step_notarized {P : Alpenglow.Params} (st0 : State) (slot : UInt64) (id : ByteArray) (hid : id.size ≠ 0)
    (hlt : st0.root < slot) (hnm : ¬ among (st0.about slot).notarized ⟨slot, id⟩ = true) :
    Step P st0 ((st0.put { st0.about slot with notarized := (st0.about slot).notarized.push ⟨slot, id⟩ }).tryFinal ⟨slot, id⟩) :=
  fun _ h hi => ⟨_, core_notarized h hi slot id hid hlt hnm⟩

theorem step_certificate {P : Alpenglow.Params} (hw : P.window = 4) (st0 : State) (kind : UInt8) (slot : UInt64)
    (id : ByteArray) (now : UInt64) (hid : kind = 9 → id.size ≠ 0) : Step P st0 (st0.certificate kind slot id now) := by
  unfold State.certificate
  simp only [Id.run]
  split
  · exact step_refl _
  · rename_i hroot
    have hlt : st0.root < slot := UInt64.not_le.mp hroot
    split
    · -- 10
      split
      · exact step_trans hw (step_wants _ _) (step_certifiedBlock hw _ _ _)
      · exact step_certifiedBlock hw _ _ _
    · split
      · -- 9
        rename_i _ hk
        have hk : kind = 9 := by simpa using hk
        split
        · exact step_refl _
        · rename_i hnm
          have s1 := step_notarized (P := P) st0 slot id (hid hk) hlt hnm
          have s2 := step_trans hw s1 (step_wants _ ⟨slot, id⟩)
          have s3 := step_trans hw s2 (step_certifiedBlock hw _ ⟨slot, id⟩ now)
          split
          · exact step_trans hw s3 (step_finalized hw _ _ _)
          · exact s3
      · split
        · -- 7
          split
          · exact step_refl _
          · rw [← Array.forIn_toList]
            have s0 : Step P st0 (st0.put { st0.about slot with finalCert := true }) := fun _ h _ =>
              ⟨[], core_put_same h _ slot (about_slot _ _) (held_about h _) rfl rfl rfl rfl rfl rfl (fun _ _ => rfl)⟩
            refine forIn_mem (fun s => Step P st0 s) _ _ _ ?_ s0
            intro x _ s hs
            exact step_trans hw hs (step_finalized hw _ _ _)
        · split
          · -- 8
            exact step_trans hw (step_finalized hw _ _ _) (step_certifiedAbove hw _ _ _ _)
          · split
            · -- 11
              have s1 : Step P st0 (st0.put { st0.about slot with skipCert := true }) := fun _ h _ =>
                ⟨[], core_put_same h _ slot (about_slot _ _) (held_about h _) rfl rfl rfl rfl rfl rfl (fun _ _ => rfl)⟩
              exact step_trans hw s1 (step_spread hw _ _ _ _)
            · exact step_refl _

/-! ## The other events -/

theorem step_hold {P : Alpenglow.Params} (st : State) (b p : Block) (hids : b.id.size ≠ 0 ∧ p.id.size ≠ 0) :
    Step P st (st.hold b p) := by
  unfold State.hold; dsimp only; split
  · exact step_refl _
  · intro m h _
    refine ⟨[], core_put_same h _ b.slot (about_slot _ _) (fun y hy => ?_) rfl rfl rfl rfl rfl rfl (fun _ _ => rfl)⟩
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact held_about h b.slot y hy
    · exact hids

theorem step_notarizeHeld {P : Alpenglow.Params} (hw : P.window = 4) (st : State) (b p : Block)
    (hids : b.id.size ≠ 0 ∧ p.id.size ≠ 0) : Step P st (st.notarizeHeld b p) := by
  unfold State.notarizeHeld; dsimp only; split
  · exact step_trans hw (step_tryNotarize hw st b p hids) (step_tryWaiting hw _)
  · exact step_tryNotarize hw st b p hids

theorem step_safeAgain {P : Alpenglow.Params} (hw : P.window = 4) (st : State) : Step P st st.safeAgain := by
  unfold State.safeAgain; split
  · exact step_trySafe hw _
  · exact step_refl _

theorem step_block {P : Alpenglow.Params} (hw : P.window = 4) (st : State) (b p : Block) (now : UInt64)
    (hids : b.id.size ≠ 0 ∧ p.id.size ≠ 0) : Step P st (st.block b p now) := by
  unfold State.block; split
  · exact step_refl _
  · exact step_trans hw (step_hold st b p hids) (step_trans hw (step_notarizeHeld hw _ b p hids)
      (step_trans hw (step_safeAgain hw _) (step_settle hw _ b now)))

theorem step_tick {P : Alpenglow.Params} (hw : P.window = 4) (st : State) (now : UInt64) : Step P st (st.tick now) := by
  rw [tick_eq]
  generalize forIn (m := Id) st.timers (Array.emptyWithCapacity st.timers.size) (laterStep now) = later
  refine forIn_mem (fun s => Step P st s) _ _ _ ?_ (fun _ h _ => ⟨[], core_congr h rfl rfl rfl rfl⟩)
  intro t _ s hs
  show Step P st (tickStep now t s).value
  unfold tickStep
  split
  · exact step_trans hw hs (step_skipWindow hw _ _)
  · exact hs

theorem step_stall {P : Alpenglow.Params} (st : State) (f : UInt64) : Step P st (st.stall f) := by
  unfold State.stall; split
  · exact step_refl _
  · exact fun _ h _ => ⟨[], core_congr h rfl rfl rfl rfl⟩

theorem step_apply {P : Alpenglow.Params} (hw : P.window = 4) (st : State) (e : Event) (he : e.ids) :
    Step P st (e.apply st) := by
  cases e with
  | block b p now => exact step_block hw _ _ _ _ he
  | certificate k s id now => exact step_certificate hw _ _ _ _ _ he
  | weigh s notar skip total => exact step_weigh hw _ _ _ _ _
  | stall f => exact step_stall _ _
  | tick now => exact step_tick hw _ _

theorem step_run {P : Alpenglow.Params} (hw : P.window = 4) (st : State) (es : List Event) (hids : ∀ e ∈ es, e.ids) :
    Step P st (run st es) := by
  induction es generalizing st with
  | nil => exact step_refl _
  | cons e es ih =>
    exact step_trans hw (step_apply hw st e (hids e (by simp))) (ih _ (fun x hx => hids x (by simp [hx])))

/-! ## From the start -/

/-- The model at the start: Votor's initial state (`State.init`), but with every slot up to `R` voted in, as
for a validator restarted at root `R`. -/
def initAt (R : UInt64) : MState :=
  { Alpenglow.State.init with slots := fun n => if n ≤ R.toNat then { Alpenglow.SlotState.empty with voted := true } else Alpenglow.SlotState.empty }

theorem minv_initAt (R : UInt64) : MInv (initAt R) where
  notar := by intro x h hx; simp only [initAt] at hx; split at hx <;> simp [Alpenglow.SlotState.empty] at hx
  down := by
    intro x hx hm
    simp only [initAt] at hx ⊢
    split at hx
    · rw [ite_t (by omega)]
    · simp [Alpenglow.SlotState.empty] at hx
  over := by intro x hx; simp only [initAt] at hx; split at hx <;> simp [Alpenglow.SlotState.empty] at hx

theorem about_empty (st : State) (hs : st.slots.toList = []) (x : UInt64) : st.about x = blank x := by
  rw [about_eq, hs]; rfl

theorem core_start (root : Block) (T : UInt64) (h1 : 1 ≤ root.slot.toNat) :
    Core (⟨root.slot, Array.emptyWithCapacity 64, Array.emptyWithCapacity 4, Array.emptyWithCapacity 24,
      0, T, 0, Array.emptyWithCapacity 8, false, 0, root.id⟩ : State) (initAt root.slot) := by
  have he := about_empty (⟨root.slot, Array.emptyWithCapacity 64, Array.emptyWithCapacity 4, Array.emptyWithCapacity 24,
      0, T, 0, Array.emptyWithCapacity 8, false, 0, root.id⟩ : State) (by simp)
  refine ⟨by simp [initAt, Alpenglow.State.init], fun k => rfl, rfl, h1, by simp, fun x hx => ?_, fun x hx y => ?_,
    fun x hx y => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx _ y => ?_, fun n hn _ => ?_⟩
  · have : ¬ x.toNat ≤ root.slot.toNat := by have := UInt64.lt_iff_toNat_lt.mp (show root.slot < x from hx); omega
    rw [he]; simp [initAt, this, Alpenglow.SlotState.empty, blank, Slot.any]
  · rw [he]; simp only [initAt]; split <;> simp [Alpenglow.SlotState.empty, blank]
  · have : ¬ x.toNat ≤ root.slot.toNat := by have := UInt64.lt_iff_toNat_lt.mp (show root.slot < x from hx); omega
    rw [he, among_iff]; simp [initAt, this, Alpenglow.SlotState.empty, blank]
  · have : ¬ x.toNat ≤ root.slot.toNat := by have := UInt64.lt_iff_toNat_lt.mp (show root.slot < x from hx); omega
    rw [he]; simp [initAt, this, Alpenglow.SlotState.empty, blank]
  · have : ¬ x.toNat ≤ root.slot.toNat := by have := UInt64.lt_iff_toNat_lt.mp (show root.slot < x from hx); omega
    rw [he]; simp [initAt, this, Alpenglow.SlotState.empty, blank, Slot.bad]
  · have : ¬ x.toNat ≤ root.slot.toNat := by have := UInt64.lt_iff_toNat_lt.mp (show root.slot < x from hx); omega
    rw [he, among_iff]; simp [initAt, this, Alpenglow.SlotState.empty, blank]
  · show ((initAt root.slot).slots n).voted = true
    have hn' : n ≤ root.slot.toNat := hn
    simp [initAt, hn']

/-- **`Voter` runs the paper's Algorithms 1 and 2.** Whatever events `Voter` is given from `start` (block
ids, and the block ids of notarization certificates, not empty; a root past genesis), there are events of
the model's (the Pool, Blokstor and the clock reporting) on which the model, starting as a validator that
has voted in every slot up to that root, casts exactly the votes `Voter` casts, in the same order. -/
theorem voter_runs_model (P : Alpenglow.Params) (hw : P.window = 4) (root : Block) (T now : UInt64)
    (es : List Event) (h1 : 1 ≤ root.slot.toNat) (hids : ∀ e ∈ es, e.ids) :
    ∃ evs, (Alpenglow.run P (initAt root.slot) evs).sent = (run (start root T now) es).acts.toList.filterMap conv := by
  let st0 : State := ⟨root.slot, Array.emptyWithCapacity 64, Array.emptyWithCapacity 4, Array.emptyWithCapacity 24,
    0, T, 0, Array.emptyWithCapacity 8, false, 0, root.id⟩
  have s := step_trans hw (step_parentReady hw st0 (root.slot + 1) root now)
    (step_run hw (st0.parentReady (root.slot + 1) root now) es hids)
  obtain ⟨evs, c⟩ := s _ (core_start root T h1) (minv_initAt root.slot)
  exact ⟨evs, c.sent⟩

end Voter.Model
