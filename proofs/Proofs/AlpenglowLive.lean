import Proofs.Alpenglow

/-!
# Alpenglow's liveness, for one node (Section 3.2)

What the white paper's liveness analysis (Section 3.2, v1.2) says of one correct node, proven here of
every run of `Proofs.Alpenglow`'s Votor, whatever the events:

* `timeouts_set`, Lemma 34: once the node handled `ParentReady(s, …)`, a timeout is scheduled for every
  slot of the window of `s`; the first `ParentReady` of a window schedules `Timeout(i)` at
  `clock() + Δtimeout + (i − s + 1)·Δblock` (`first_ready_timeouts`, Definition 17).
* `timeout_ready`, Corollary 35: every timeout scheduled was scheduled by a `ParentReady` of its window,
  at that time.
* `timeout_votes`, Lemma 36: once the node handled `Timeout(s)`, it has voted in `s`: a notarization vote
  or a skip vote (`voted_sent`).
* `skipFallback_cast` and `notarFallback_cast`, the steps of Lemmas 38 and 39 that are the node's own:
  on `SafeToSkip(s)` the node casts a skip-fallback vote for `s`, and on `SafeToNotar(s, b)` a
  notar-fallback vote for `b`, unless `ItsOver` is in the slot's state.
* `itsOver_notarized`, the step of Lemma 37 that is the node's own: `ItsOver` is in a slot's state only
  with a block of it notarized (`BlockNotarized`) that the node voted to notarize.

What the other nodes do (Lemma 37's and 38's stake, Theorem 3) is not here: that needs a model of the
network and its timing.

Underneath: every step only adds to each slot's state, to the timeouts and to the votes sent (`Grows`),
and only `ParentReady` adds to the parents ready or to the timeouts (`Same`).
-/

set_option linter.unusedSectionVars false

namespace Alpenglow

variable {H : Type} [DecidableEq H]

/-! ## What only grows -/

/-- Definition 18's objects are only ever added to a slot's state. -/
structure SGrow (r r' : SlotState H) : Prop where
  parentReady : ∀ h ∈ r.parentReady, h ∈ r'.parentReady
  voted : r.voted = true → r'.voted = true
  votedNotar : ∀ h ∈ r.votedNotar, h ∈ r'.votedNotar
  blockNotarized : ∀ h ∈ r.blockNotarized, h ∈ r'.blockNotarized
  itsOver : r.itsOver = true → r'.itsOver = true
  badWindow : r.badWindow = true → r'.badWindow = true

/-- From `a` to `b`: every slot's state grows, and timeouts and votes are only added. -/
structure Grows (a b : State H) : Prop where
  slots : ∀ x, SGrow (a.slots x) (b.slots x)
  timeouts : ∃ l, b.timeouts = a.timeouts ++ l
  sent : ∃ l, b.sent = a.sent ++ l

/-- From `a` to `b`: the parents ready and the timeouts are as they were. -/
structure Same (a b : State H) : Prop where
  ready : ∀ x, (b.slots x).parentReady = (a.slots x).parentReady
  timeouts : b.timeouts = a.timeouts

def Calm (a b : State H) : Prop := Grows a b ∧ Same a b

theorem sgrow_refl (r : SlotState H) : SGrow r r := ⟨fun _ h => h, id, fun _ h => h, fun _ h => h, id, id⟩

theorem sgrow_trans {a b c : SlotState H} (h1 : SGrow a b) (h2 : SGrow b c) : SGrow a c :=
  ⟨fun x hx => h2.parentReady x (h1.parentReady x hx), fun hx => h2.voted (h1.voted hx),
   fun x hx => h2.votedNotar x (h1.votedNotar x hx), fun x hx => h2.blockNotarized x (h1.blockNotarized x hx),
   fun hx => h2.itsOver (h1.itsOver hx), fun hx => h2.badWindow (h1.badWindow hx)⟩

theorem grows_refl (a : State H) : Grows a a := ⟨fun _ => sgrow_refl _, ⟨[], by simp⟩, ⟨[], by simp⟩⟩

theorem grows_trans {a b c : State H} (h1 : Grows a b) (h2 : Grows b c) : Grows a c := by
  obtain ⟨s1, ⟨l1, t1⟩, ⟨k1, e1⟩⟩ := h1
  obtain ⟨s2, ⟨l2, t2⟩, ⟨k2, e2⟩⟩ := h2
  exact ⟨fun x => sgrow_trans (s1 x) (s2 x), ⟨l1 ++ l2, by rw [t2, t1, List.append_assoc]⟩,
    ⟨k1 ++ k2, by rw [e2, e1, List.append_assoc]⟩⟩

theorem calm_refl (a : State H) : Calm a a := ⟨grows_refl a, fun _ => rfl, rfl⟩

theorem calm_trans {a b c : State H} (h1 : Calm a b) (h2 : Calm b c) : Calm a c :=
  ⟨grows_trans h1.1 h2.1, fun x => (h2.2.ready x).trans (h1.2.ready x), h2.2.timeouts.trans h1.2.timeouts⟩

theorem grows_set (st : State H) (s : Nat) (r : SlotState H) (hg : SGrow (st.slots s) r) : Grows st (st.set s r) := by
  refine ⟨fun x => ?_, ⟨[], by simp [State.set]⟩, ⟨[], by simp⟩⟩
  simp only [set_slots]; split
  · rename_i h; rw [h]; exact hg
  · exact sgrow_refl _

theorem calm_set (st : State H) (s : Nat) (r : SlotState H) (hg : SGrow (st.slots s) r)
    (hr : r.parentReady = (st.slots s).parentReady) : Calm st (st.set s r) := by
  refine ⟨grows_set st s r hg, fun x => ?_, rfl⟩
  · simp only [set_slots]; split
    · rename_i h; rw [h]; exact hr
    · rfl

theorem calm_send (st : State H) (v : Vote H) : Calm st (st.send v) :=
  ⟨⟨fun _ => sgrow_refl _, ⟨[], by simp [State.send]⟩, ⟨[v], rfl⟩⟩, fun _ => rfl, rfl⟩

theorem calm_unpend (st : State H) (s : Nat) : Calm st (st.unpend s) :=
  ⟨⟨fun _ => sgrow_refl _, ⟨[], by simp [State.unpend]⟩, ⟨[], by simp⟩⟩, fun _ => rfl, rfl⟩

theorem calm_tryFinal (st : State H) (s : Nat) (h : H) : Calm st (tryFinal st s h) := by
  unfold tryFinal; dsimp only
  split
  · exact calm_trans (calm_send st _) (calm_set (st.send (.final s)) s { st.slots s with itsOver := true }
      ⟨fun _ h => h, id, fun _ h => h, fun _ h => h, fun _ => rfl, id⟩ rfl)
  · exact calm_refl st

theorem calm_tryNotar (P : Params) (st : State H) (b : Block H) : Calm st (tryNotar P st b).2 := by
  unfold tryNotar; dsimp only
  split
  · exact calm_refl st
  split
  · exact calm_trans (calm_trans (calm_trans (calm_send st _) (calm_set (st.send (.notar b.slot b.hash)) b.slot { st.slots b.slot with voted := true, votedNotar := (st.slots b.slot).votedNotar ++ [b.hash] }
      ⟨fun _ h => h, fun _ => rfl, fun _ h => List.mem_append_left _ h, fun _ h => h, id, id⟩ rfl))
      (calm_unpend _ _)) (calm_tryFinal _ _ _)
  · exact calm_refl st

theorem calm_skipOne (st : State H) (k : Nat) : Calm st (skipOne st k) := by
  unfold skipOne; dsimp only
  split
  · exact calm_refl st
  · exact calm_trans (calm_trans (calm_send st _) (calm_set (st.send (.skip k)) k { st.slots k with voted := true, badWindow := true }
      ⟨fun _ h => h, fun _ => rfl, fun _ h => h, fun _ h => h, id, fun _ => rfl⟩ rfl)) (calm_unpend _ _)

theorem calm_foldl_skip (l : List Nat) (st : State H) : Calm st (l.foldl skipOne st) := by
  induction l generalizing st with
  | nil => exact calm_refl st
  | cons k rest ih => exact calm_trans (calm_skipOne st k) (ih _)

theorem calm_trySkipWindow (P : Params) (st : State H) (s : Nat) : Calm st (trySkipWindow P st s) :=
  calm_foldl_skip _ st

theorem calm_checkPending (P : Params) (st : State H) : Calm st (checkPending P st) := by
  unfold checkPending
  generalize List.range st.horizon = l
  induction l generalizing st with
  | nil => exact calm_refl st
  | cons k rest ih =>
    simp only [List.foldl_cons]
    refine calm_trans ?_ (ih _)
    unfold checkOne
    split
    · exact calm_tryNotar P st _
    · exact calm_refl st

theorem grows_setTimeouts (P : Params) (st : State H) (s now : Nat) : Grows st (setTimeouts P st s now) :=
  ⟨fun _ => sgrow_refl _, ⟨_, rfl⟩, ⟨[], by simp [setTimeouts]⟩⟩

/-- Every event only adds to the node's state, timeouts and votes. -/
theorem grows_step (P : Params) (st : State H) (e : Event H) : Grows st (step P st e) := by
  cases e with
  | block b =>
    simp only [step]
    have h1 := calm_tryNotar P st b
    generalize tryNotar P st b = res at h1 ⊢
    obtain ⟨ok, st1⟩ := res
    dsimp only
    split
    · exact grows_trans h1.1 (calm_checkPending P st1).1
    split
    · exact grows_trans h1.1 ⟨fun _ => sgrow_refl _, ⟨[], by simp⟩, ⟨[], by simp⟩⟩
    · exact h1.1
  | timeout s =>
    simp only [step]
    split
    · exact (calm_trySkipWindow P st s).1
    · exact grows_refl st
  | blockNotarized s h =>
    simp only [step]
    exact grows_trans (calm_set st s { st.slots s with blockNotarized := (st.slots s).blockNotarized ++ [h] } ⟨fun _ h => h, id, fun _ h => h, fun _ h => List.mem_append_left _ h, id, id⟩ rfl).1
      (calm_tryFinal _ s h).1
  | parentReady s h now =>
    simp only [step]
    have h1 := grows_trans (grows_set st s { st.slots s with parentReady := (st.slots s).parentReady ++ [h] } ⟨fun _ h => List.mem_append_left _ h, id, fun _ h => h, fun _ h => h, id, id⟩)
      (calm_checkPending P (st.set s { st.slots s with parentReady := (st.slots s).parentReady ++ [h] })).1
    split
    · exact grows_trans h1 (grows_setTimeouts P _ s now)
    · exact h1
  | safeToNotar s h =>
    simp only [step]
    have h1 := calm_trySkipWindow P st s
    generalize trySkipWindow P st s = st1 at h1 ⊢
    split
    · exact grows_trans h1.1 (calm_trans (calm_send st1 _) (calm_set (st1.send (.notarFallback s h)) s { st1.slots s with badWindow := true }
        ⟨fun _ h => h, id, fun _ h => h, fun _ h => h, id, fun _ => rfl⟩ rfl)).1
    · exact h1.1
  | safeToSkip s =>
    simp only [step]
    have h1 := calm_trySkipWindow P st s
    generalize trySkipWindow P st s = st1 at h1 ⊢
    split
    · exact grows_trans h1.1 (calm_trans (calm_send st1 _) (calm_set (st1.send (.skipFallback s)) s { st1.slots s with badWindow := true }
        ⟨fun _ h => h, id, fun _ h => h, fun _ h => h, id, fun _ => rfl⟩ rfl)).1
    · exact h1.1

theorem grows_run (P : Params) (st : State H) (evs : List (Event H)) : Grows st (run P st evs) := by
  unfold run
  induction evs generalizing st with
  | nil => exact grows_refl st
  | cons e rest ih => exact grows_trans (grows_step P st e) (ih _)

/-- Every event but `ParentReady` leaves the parents ready and the timeouts as they were. -/
theorem same_step (P : Params) (st : State H) (e : Event H) (he : ∀ s h n, e ≠ .parentReady s h n) :
    Same st (step P st e) := by
  cases e with
  | block b =>
    simp only [step]
    have h1 := calm_tryNotar P st b
    generalize tryNotar P st b = res at h1 ⊢
    obtain ⟨ok, st1⟩ := res
    dsimp only
    split
    · exact (calm_trans h1 (calm_checkPending P st1)).2
    split
    · exact ⟨fun x => h1.2.ready x, h1.2.timeouts⟩
    · exact h1.2
  | timeout s =>
    simp only [step]
    split
    · exact (calm_trySkipWindow P st s).2
    · exact (calm_refl st).2
  | blockNotarized s h =>
    simp only [step]
    exact (calm_trans (calm_set st s { st.slots s with blockNotarized := (st.slots s).blockNotarized ++ [h] } ⟨fun _ h => h, id, fun _ h => h, fun _ h => List.mem_append_left _ h, id, id⟩ rfl)
      (calm_tryFinal _ s h)).2
  | parentReady s h now => exact absurd rfl (he s h now)
  | safeToNotar s h =>
    simp only [step]
    have h1 := calm_trySkipWindow P st s
    generalize trySkipWindow P st s = st1 at h1 ⊢
    split
    · exact (calm_trans h1 (calm_trans (calm_send st1 _) (calm_set (st1.send (.notarFallback s h)) s { st1.slots s with badWindow := true }
        ⟨fun _ h => h, id, fun _ h => h, fun _ h => h, id, fun _ => rfl⟩ rfl))).2
    · exact h1.2
  | safeToSkip s =>
    simp only [step]
    have h1 := calm_trySkipWindow P st s
    generalize trySkipWindow P st s = st1 at h1 ⊢
    split
    · exact (calm_trans h1 (calm_trans (calm_send st1 _) (calm_set (st1.send (.skipFallback s)) s { st1.slots s with badWindow := true }
        ⟨fun _ h => h, id, fun _ h => h, fun _ h => h, id, fun _ => rfl⟩ rfl))).2
    · exact h1.2

/-- The timeouts `setTimeouts(s)` schedules at `now`: Definition 17. -/
def scheduled (P : Params) (s now : Nat) : List (Nat × Nat) :=
  (P.windowSlots s).map (fun i => (i, now + P.timeout + (i - s + 1) * P.block))

/-- `ParentReady(s, h)` at `now`: `h` is added to the parents ready of `s`, and nothing else; the timeouts of
the window are scheduled if it is the first. -/
theorem step_ready (P : Params) (st : State H) (s : Nat) (h : H) (now : Nat) :
    ((step P st (.parentReady s h now)).slots s).parentReady = (st.slots s).parentReady ++ [h] ∧
    (∀ x, x ≠ s → ((step P st (.parentReady s h now)).slots x).parentReady = (st.slots x).parentReady) ∧
    (step P st (.parentReady s h now)).timeouts =
      st.timeouts ++ (if (st.slots s).parentReady = [] then scheduled P s now else []) := by
  simp only [step]
  have c := calm_checkPending P (st.set s { st.slots s with parentReady := (st.slots s).parentReady ++ [h] })
  generalize checkPending P (st.set s { st.slots s with parentReady := (st.slots s).parentReady ++ [h] }) = st1 at c ⊢
  have r1 : (st1.slots s).parentReady = (st.slots s).parentReady ++ [h] := by rw [c.2.ready s]; simp
  have r2 : ∀ x, x ≠ s → (st1.slots x).parentReady = (st.slots x).parentReady := by
    intro x hx; rw [c.2.ready x]; simp [hx]
  have r3 : st1.timeouts = st.timeouts := c.2.timeouts
  split
  · exact ⟨r1, r2, by simp [setTimeouts, scheduled, r3]⟩
  · exact ⟨r1, r2, by simp [r3]⟩

/-! ## Lemma 34 and Corollary 35 -/

/-- **Definition 17.** The first `ParentReady(s, …)` of a window, at `now`, schedules `Timeout(i)` at
`now + Δtimeout + (i − s + 1)·Δblock` for every slot `i` of the window. -/
theorem first_ready_timeouts (P : Params) (st : State H) (s : Nat) (h : H) (now : Nat)
    (hfirst : (st.slots s).parentReady = []) :
    ∀ i ∈ P.windowSlots s, (i, now + P.timeout + (i - s + 1) * P.block) ∈ (step P st (.parentReady s h now)).timeouts := by
  intro i hi
  rw [(step_ready P st s h now).2.2]
  simp only [hfirst, ite_true, scheduled, List.mem_append, List.mem_map]
  exact Or.inr ⟨i, hi, rfl⟩

/-- A window with a parent ready has a timeout scheduled for each of its slots. -/
def Armed (P : Params) (st : State H) : Prop :=
  ∀ s, (st.slots s).parentReady ≠ [] → ∀ i ∈ P.windowSlots s, ∃ T, (i, T) ∈ st.timeouts

theorem armed_init (P : Params) : Armed P (State.init : State H) := by
  intro s hs; exact absurd rfl hs

theorem armed_step (P : Params) {st : State H} (ha : Armed P st) (e : Event H) : Armed P (step P st e) := by
  have hg := (grows_step P st e).timeouts
  obtain ⟨l, hl⟩ := hg
  by_cases hr : ∃ s h n, e = .parentReady s h n
  · obtain ⟨s, h, n, rfl⟩ := hr
    obtain ⟨r1, r2, r3⟩ := step_ready P st s h n
    intro x hx i hi
    by_cases hxs : x = s
    · subst hxs
      by_cases h0 : (st.slots x).parentReady = []
      · exact ⟨_, first_ready_timeouts P st x h n h0 i hi⟩
      · obtain ⟨T, hT⟩ := ha x h0 i hi
        exact ⟨T, by rw [hl]; exact List.mem_append_left _ hT⟩
    · rw [r2 x hxs] at hx
      obtain ⟨T, hT⟩ := ha x hx i hi
      exact ⟨T, by rw [hl]; exact List.mem_append_left _ hT⟩
  · have hs := same_step P st e (fun s h n he => hr ⟨s, h, n, he⟩)
    intro x hx i hi
    rw [hs.ready x] at hx
    rw [hs.timeouts]
    exact ha x hx i hi

theorem armed_run (P : Params) {st : State H} (ha : Armed P st) (evs : List (Event H)) : Armed P (run P st evs) := by
  unfold run
  induction evs generalizing st with
  | nil => exact ha
  | cons e rest ih => exact ih (armed_step P ha e)

/-- **Lemma 34.** Once the node handled `ParentReady(s, …)`, whatever events come after, a timeout is
scheduled for every slot `i` of the window of `s`. -/
theorem timeouts_set (P : Params) {st : State H} (ha : Armed P st) (pre post : List (Event H)) (s : Nat) (h : H) (n : Nat) :
    ∀ i ∈ P.windowSlots s, ∃ T, (i, T) ∈ (run P st (pre ++ .parentReady s h n :: post)).timeouts := by
  intro i hi
  have e : run P st (pre ++ .parentReady s h n :: post) = run P (step P (run P st pre) (.parentReady s h n)) post := by
    simp [run, List.foldl_append]
  rw [e]
  have h1 := armed_step P (armed_run P ha pre) (.parentReady s h n)
  have hne : ((step P (run P st pre) (.parentReady s h n)).slots s).parentReady ≠ [] := by
    rw [(step_ready P _ s h n).1]; simp
  obtain ⟨T, hT⟩ := h1 s hne i hi
  obtain ⟨l, hl⟩ := (grows_run P (step P (run P st pre) (.parentReady s h n)) post).timeouts
  exact ⟨T, by rw [hl]; exact List.mem_append_left _ hT⟩

/-- **Corollary 35.** A timeout scheduled in a run was scheduled before it, or by a `ParentReady(s, …)` of the
run at time `n` with `i` a slot of the window of `s`, at `n + Δtimeout + (i − s + 1)·Δblock`. -/
theorem timeout_ready (P : Params) (st : State H) (evs : List (Event H)) (i T : Nat)
    (hT : (i, T) ∈ (run P st evs).timeouts) :
    (i, T) ∈ st.timeouts ∨ ∃ s h n, Event.parentReady s h n ∈ evs ∧ i ∈ P.windowSlots s ∧
      T = n + P.timeout + (i - s + 1) * P.block := by
  unfold run at hT
  induction evs generalizing st with
  | nil => exact Or.inl hT
  | cons e rest ih =>
    simp only [List.foldl_cons] at hT
    rcases ih _ hT with h1 | ⟨s, h, n, hm, hw, he⟩
    · by_cases hr : ∃ s h n, e = .parentReady s h n
      · obtain ⟨s, h, n, rfl⟩ := hr
        rw [(step_ready P st s h n).2.2] at h1
        simp only [List.mem_append] at h1
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · split at h1
          · simp only [scheduled, List.mem_map] at h1
            obtain ⟨j, hj, he⟩ := h1
            simp only [Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            exact Or.inr ⟨s, h, n, by simp, hj, rfl⟩
          · simp at h1
      · rw [(same_step P st e (fun s h n he => hr ⟨s, h, n, he⟩)).timeouts] at h1
        exact Or.inl h1
    · exact Or.inr ⟨s, h, n, by simp [hm], hw, he⟩

/-! ## Lemma 36 -/

theorem slot_mem_window (P : Params) (hw : 0 < P.window) (s : Nat) : s ∈ P.windowSlots s := by
  simp only [Params.windowSlots, List.mem_map, List.mem_range]
  exact ⟨s % P.window, Nat.mod_lt _ hw, Nat.sub_add_cancel (Nat.mod_le _ _)⟩

theorem foldl_skip_voted (l : List Nat) (st : State H) (k : Nat) (hk : k ∈ l) :
    ((l.foldl skipOne st).slots k).voted = true := by
  induction l generalizing st with
  | nil => simp at hk
  | cons x rest ih =>
    simp only [List.foldl_cons]
    by_cases hx : k = x
    · subst hx
      have h1 : ((skipOne st k).slots k).voted = true := by
        unfold skipOne; dsimp only
        split
        · assumption
        · simp [State.unpend]
      exact (calm_foldl_skip rest _).1.slots k |>.voted h1
    · exact ih _ (by simpa [hx] using hk)

/-- After `Timeout(s)`, the node has voted in `s`. -/
theorem step_timeout_voted (P : Params) (hw : 0 < P.window) (st : State H) (s : Nat) :
    ((step P st (.timeout s)).slots s).voted = true := by
  simp only [step]
  split
  · exact foldl_skip_voted _ st s (slot_mem_window P hw s)
  · rename_i h; simpa using h

/-- A slot voted in has a notarization or skip vote sent. -/
def VotedSent (st : State H) : Prop := ∀ s, (st.slots s).voted = true → ∃ v ∈ st.sent, v.initial = true ∧ v.slot = s

theorem votedSent_init : VotedSent (State.init : State H) := by
  intro s hs; simp [State.init, SlotState.empty] at hs

/-- A step that sets a slot voted in only where it sends the slot's notarization or skip vote. -/
theorem votedSent_of {a b : State H} (hg : Grows a b) (ha : VotedSent a)
    (hv : ∀ s, (b.slots s).voted = true → (a.slots s).voted = true ∨ ∃ v ∈ b.sent, v.initial = true ∧ v.slot = s) :
    VotedSent b := by
  intro s hs
  rcases hv s hs with h | h
  · obtain ⟨v, hv, hi, he⟩ := ha s h
    obtain ⟨l, hl⟩ := hg.sent
    exact ⟨v, by rw [hl]; exact List.mem_append_left _ hv, hi, he⟩
  · exact h

theorem vs_set (st : State H) (s : Nat) (r : SlotState H) (hg : SGrow (st.slots s) r)
    (hv : r.voted = (st.slots s).voted) (hs : VotedSent st) :
    VotedSent (st.set s r) := by
  refine votedSent_of (grows_set st s r hg) hs (fun x hx => Or.inl ?_)
  simp only [set_slots] at hx
  split at hx
  · rename_i h; rw [h, ← hv]; exact hx
  · exact hx

theorem vs_tryFinal (st : State H) (s : Nat) (h : H) (hs : VotedSent st) : VotedSent (tryFinal st s h) := by
  unfold tryFinal; dsimp only
  split
  · have h1 : VotedSent (st.send (.final s)) := votedSent_of (calm_send st _).1 hs (fun x hx => Or.inl hx)
    exact vs_set (st.send (.final s)) s { st.slots s with itsOver := true } ⟨fun _ h => h, id, fun _ h => h, fun _ h => h, fun _ => rfl, id⟩ rfl h1
  · exact hs

theorem vs_tryNotar (P : Params) (st : State H) (b : Block H) (hs : VotedSent st) : VotedSent (tryNotar P st b).2 := by
  unfold tryNotar; dsimp only
  split
  · exact hs
  split
  · apply vs_tryFinal
    let st1 := (st.send (.notar b.slot b.hash)).set b.slot
      { st.slots b.slot with voted := true, votedNotar := (st.slots b.slot).votedNotar ++ [b.hash] }
    have g : Grows st st1 := (calm_trans (calm_send st _) (calm_set (st.send (.notar b.slot b.hash)) b.slot { st.slots b.slot with voted := true, votedNotar := (st.slots b.slot).votedNotar ++ [b.hash] }
      ⟨fun _ h => h, fun _ => rfl, fun _ h => List.mem_append_left _ h, fun _ h => h, id, id⟩ rfl)).1
    have h1 : VotedSent st1 := by
      refine votedSent_of g hs (fun x hx => ?_)
      simp only [st1, set_slots, send_slots] at hx
      split at hx
      · rename_i e
        exact Or.inr ⟨.notar b.slot b.hash, by simp [st1], rfl, e.symm⟩
      · exact Or.inl hx
    exact votedSent_of (calm_unpend st1 b.slot).1 h1 (fun x hx => Or.inl hx)
  · exact hs

theorem vs_skipOne (st : State H) (k : Nat) (hs : VotedSent st) : VotedSent (skipOne st k) := by
  unfold skipOne; dsimp only
  split
  · exact hs
  · let st1 := (st.send (.skip k)).set k { st.slots k with voted := true, badWindow := true }
    have g : Grows st st1 := (calm_trans (calm_send st _) (calm_set (st.send (.skip k)) k { st.slots k with voted := true, badWindow := true }
      ⟨fun _ h => h, fun _ => rfl, fun _ h => h, fun _ h => h, id, fun _ => rfl⟩ rfl)).1
    have h1 : VotedSent st1 := by
      refine votedSent_of g hs (fun x hx => ?_)
      simp only [st1, set_slots, send_slots] at hx
      split at hx
      · rename_i e
        exact Or.inr ⟨.skip k, by simp [st1], rfl, e.symm⟩
      · exact Or.inl hx
    exact votedSent_of (calm_unpend st1 k).1 h1 (fun x hx => Or.inl hx)

theorem vs_trySkipWindow (P : Params) (st : State H) (s : Nat) (hs : VotedSent st) :
    VotedSent (trySkipWindow P st s) := by
  unfold trySkipWindow
  generalize P.windowSlots s = l
  induction l generalizing st with
  | nil => exact hs
  | cons k rest ih => exact ih _ (vs_skipOne st k hs)

theorem vs_checkPending (P : Params) (st : State H) (hs : VotedSent st) : VotedSent (checkPending P st) := by
  unfold checkPending
  generalize List.range st.horizon = l
  induction l generalizing st with
  | nil => exact hs
  | cons k rest ih =>
    simp only [List.foldl_cons]
    apply ih
    unfold checkOne
    split
    · exact vs_tryNotar P st _ hs
    · exact hs

theorem vs_step (P : Params) (st : State H) (e : Event H) (hs : VotedSent st) : VotedSent (step P st e) := by
  cases e with
  | block b =>
    simp only [step]
    have h1 := vs_tryNotar P st b hs
    generalize tryNotar P st b = res at h1 ⊢
    obtain ⟨ok, st1⟩ := res
    dsimp only
    split
    · exact vs_checkPending P st1 h1
    split
    · intro x hx
      obtain ⟨v, hv, hi, he⟩ := h1 x hx
      exact ⟨v, hv, hi, he⟩
    · exact h1
  | timeout s =>
    simp only [step]
    split
    · exact vs_trySkipWindow P st s hs
    · exact hs
  | blockNotarized s h =>
    simp only [step]
    exact vs_tryFinal _ s h (vs_set st s { st.slots s with blockNotarized := (st.slots s).blockNotarized ++ [h] } ⟨fun _ h => h, id, fun _ h => h, fun _ h => List.mem_append_left _ h, id, id⟩
      rfl hs)
  | parentReady s h now =>
    simp only [step]
    have h1 := vs_checkPending P _ (vs_set st s { st.slots s with parentReady := (st.slots s).parentReady ++ [h] }
      ⟨fun _ h => List.mem_append_left _ h, id, fun _ h => h, fun _ h => h, id, id⟩ rfl hs)
    split
    · exact h1
    · exact h1
  | safeToNotar s h =>
    simp only [step]
    have h1 := vs_trySkipWindow P st s hs
    generalize trySkipWindow P st s = st1 at h1 ⊢
    split
    · exact vs_set (st1.send (.notarFallback s h)) s { st1.slots s with badWindow := true } ⟨fun _ h => h, id, fun _ h => h, fun _ h => h, id, fun _ => rfl⟩ rfl
        (votedSent_of (calm_send st1 _).1 h1 (fun x hx => Or.inl hx))
    · exact h1
  | safeToSkip s =>
    simp only [step]
    have h1 := vs_trySkipWindow P st s hs
    generalize trySkipWindow P st s = st1 at h1 ⊢
    split
    · exact vs_set (st1.send (.skipFallback s)) s { st1.slots s with badWindow := true } ⟨fun _ h => h, id, fun _ h => h, fun _ h => h, id, fun _ => rfl⟩ rfl
        (votedSent_of (calm_send st1 _).1 h1 (fun x hx => Or.inl hx))
    · exact h1

theorem vs_run (P : Params) (st : State H) (evs : List (Event H)) (hs : VotedSent st) : VotedSent (run P st evs) := by
  unfold run
  induction evs generalizing st with
  | nil => exact hs
  | cons e rest ih => exact ih _ (vs_step P st e hs)

/-- **Lemma 36.** Once the node handled `Timeout(s)`, whatever events come after, it has cast a notarization
vote or a skip vote in `s` (from the initial state, with a window of at least one slot). -/
theorem timeout_votes (P : Params) (hw : 0 < P.window) (pre post : List (Event H)) (s : Nat) :
    ∃ v ∈ (run P State.init (pre ++ .timeout s :: post)).sent, v.initial = true ∧ v.slot = s := by
  have e : run P (State.init : State H) (pre ++ .timeout s :: post) =
      run P (step P (run P State.init pre) (.timeout s)) post := by
    simp [run, List.foldl_append]
  have hv := step_timeout_voted P hw (run P State.init pre) s
  have hs := vs_run P _ post (vs_step P _ (.timeout s) (vs_run P State.init pre votedSent_init))
  rw [e]
  exact hs s ((grows_run P _ post).slots s |>.voted hv)

/-! ## The node's own steps of Lemmas 38 and 39 -/

theorem skipOne_over (st : State H) (k y : Nat) : ((skipOne st k).slots y).itsOver = (st.slots y).itsOver := by
  unfold skipOne; dsimp only
  split
  · rfl
  · simp only [State.unpend, set_slots, send_slots]; split
    · rename_i h; rw [h]
    · rfl

theorem trySkipWindow_over (P : Params) (st : State H) (s y : Nat) :
    ((trySkipWindow P st s).slots y).itsOver = (st.slots y).itsOver := by
  unfold trySkipWindow
  generalize P.windowSlots s = l
  induction l generalizing st with
  | nil => rfl
  | cons k rest ih => simp only [List.foldl_cons]; rw [ih, skipOne_over]

/-- **Lemma 38, the node's step.** On `SafeToSkip(s)`, without `ItsOver` in the slot's state, whatever events
come after, the node has cast a skip-fallback vote for `s`. (`ItsOver` is only ever added, so it is enough
that it is not there in the end.) -/
theorem skipFallback_cast (P : Params) (st : State H) (pre post : List (Event H)) (s : Nat)
    (hn : ((run P st (pre ++ .safeToSkip s :: post)).slots s).itsOver = false) :
    Vote.skipFallback s ∈ (run P st (pre ++ .safeToSkip s :: post)).sent := by
  have e : run P st (pre ++ .safeToSkip s :: post) = run P (step P (run P st pre) (.safeToSkip s)) post := by
    simp [run, List.foldl_append]
  rw [e] at hn ⊢
  have g := grows_run P (step P (run P st pre) (.safeToSkip s)) post
  have h0 : ((step P (run P st pre) (.safeToSkip s)).slots s).itsOver = false := by
    cases h : ((step P (run P st pre) (.safeToSkip s)).slots s).itsOver
    · rfl
    · rw [(g.slots s).itsOver h] at hn; exact absurd hn (by simp)
  obtain ⟨l, hl⟩ := g.sent
  rw [hl]; apply List.mem_append_left
  revert h0
  simp only [step]
  have ho := trySkipWindow_over P (run P st pre) s s
  generalize trySkipWindow P (run P st pre) s = st1 at ho ⊢
  split
  · intro _; simp
  · rename_i hc; intro h0
    simp only [Bool.not_eq_false] at hc
    rw [hc] at h0; exact absurd h0 (by simp)

/-- **Lemma 39, the node's step.** On `SafeToNotar(s, b)`, without `ItsOver` in the slot's state, whatever
events come after, the node has cast a notar-fallback vote for `b`. -/
theorem notarFallback_cast (P : Params) (st : State H) (pre post : List (Event H)) (s : Nat) (b : H)
    (hn : ((run P st (pre ++ .safeToNotar s b :: post)).slots s).itsOver = false) :
    Vote.notarFallback s b ∈ (run P st (pre ++ .safeToNotar s b :: post)).sent := by
  have e : run P st (pre ++ .safeToNotar s b :: post) = run P (step P (run P st pre) (.safeToNotar s b)) post := by
    simp [run, List.foldl_append]
  rw [e] at hn ⊢
  have g := grows_run P (step P (run P st pre) (.safeToNotar s b)) post
  have h0 : ((step P (run P st pre) (.safeToNotar s b)).slots s).itsOver = false := by
    cases h : ((step P (run P st pre) (.safeToNotar s b)).slots s).itsOver
    · rfl
    · rw [(g.slots s).itsOver h] at hn; exact absurd hn (by simp)
  obtain ⟨l, hl⟩ := g.sent
  rw [hl]; apply List.mem_append_left
  revert h0
  simp only [step]
  have ho := trySkipWindow_over P (run P st pre) s s
  generalize trySkipWindow P (run P st pre) s = st1 at ho ⊢
  split
  · intro _; simp
  · rename_i hc; intro h0
    simp only [Bool.not_eq_false] at hc
    rw [hc] at h0; exact absurd h0 (by simp)

/-! ## The node's step of Lemma 37 -/

/-- `ItsOver` in a slot's state comes with a block of the slot notarized that the node voted to notarize. -/
def OverOk (st : State H) : Prop :=
  ∀ s, (st.slots s).itsOver = true → ∃ h ∈ (st.slots s).blockNotarized, h ∈ (st.slots s).votedNotar

theorem overOk_init : OverOk (State.init : State H) := by
  intro s hs; simp [State.init, SlotState.empty] at hs

theorem overOk_of {a b : State H} (hg : Grows a b) (ha : OverOk a)
    (hv : ∀ s, (b.slots s).itsOver = true → (a.slots s).itsOver = true ∨
      ∃ h ∈ (b.slots s).blockNotarized, h ∈ (b.slots s).votedNotar) : OverOk b := by
  intro s hs
  rcases hv s hs with h | h
  · obtain ⟨x, h1, h2⟩ := ha s h
    exact ⟨x, (hg.slots s).blockNotarized x h1, (hg.slots s).votedNotar x h2⟩
  · exact h

theorem oo_set (st : State H) (s : Nat) (r : SlotState H) (hg : SGrow (st.slots s) r)
    (hv : r.itsOver = (st.slots s).itsOver) (hs : OverOk st) :
    OverOk (st.set s r) := by
  refine overOk_of (grows_set st s r hg) hs (fun x hx => Or.inl ?_)
  simp only [set_slots] at hx
  split at hx
  · rename_i h; rw [h, ← hv]; exact hx
  · exact hx

theorem oo_calm {a b : State H} (hc : Calm a b) (hs : a.slots = b.slots) (ha : OverOk a) : OverOk b :=
  overOk_of hc.1 ha (fun s h => Or.inl (by rw [hs]; exact h))

theorem oo_tryFinal (st : State H) (s : Nat) (h : H) (hs : OverOk st) : OverOk (tryFinal st s h) := by
  unfold tryFinal; dsimp only
  split
  · rename_i hc
    refine overOk_of (calm_trans (calm_send st (.final s)) (calm_set (st.send (.final s)) s { st.slots s with itsOver := true }
      ⟨fun _ h => h, id, fun _ h => h, fun _ h => h, fun _ => rfl, id⟩ rfl)).1 hs (fun x hx => ?_)
    simp only [set_slots, send_slots] at hx ⊢
    split at hx
    · rename_i e; subst e
      right; simp only [ite_true]; exact ⟨h, hc.1, hc.2.1⟩
    · left; exact hx
  · exact hs

theorem oo_tryNotar (P : Params) (st : State H) (b : Block H) (hs : OverOk st) : OverOk (tryNotar P st b).2 := by
  unfold tryNotar; dsimp only
  split
  · exact hs
  split
  · apply oo_tryFinal
    exact oo_calm (calm_unpend _ _) rfl (oo_set (st.send (.notar b.slot b.hash)) b.slot { st.slots b.slot with voted := true, votedNotar := (st.slots b.slot).votedNotar ++ [b.hash] }
      ⟨fun _ h => h, fun _ => rfl, fun _ h => List.mem_append_left _ h, fun _ h => h, id, id⟩ rfl
      (oo_calm (calm_send st _) rfl hs))
  · exact hs

theorem oo_skipOne (st : State H) (k : Nat) (hs : OverOk st) : OverOk (skipOne st k) := by
  unfold skipOne; dsimp only
  split
  · exact hs
  · exact oo_calm (calm_unpend _ _) rfl (oo_set (st.send (.skip k)) k { st.slots k with voted := true, badWindow := true }
      ⟨fun _ h => h, fun _ => rfl, fun _ h => h, fun _ h => h, id, fun _ => rfl⟩ rfl
      (oo_calm (calm_send st _) rfl hs))

theorem oo_trySkipWindow (P : Params) (st : State H) (s : Nat) (hs : OverOk st) : OverOk (trySkipWindow P st s) := by
  unfold trySkipWindow
  generalize P.windowSlots s = l
  induction l generalizing st with
  | nil => exact hs
  | cons k rest ih => exact ih _ (oo_skipOne st k hs)

theorem oo_checkPending (P : Params) (st : State H) (hs : OverOk st) : OverOk (checkPending P st) := by
  unfold checkPending
  generalize List.range st.horizon = l
  induction l generalizing st with
  | nil => exact hs
  | cons k rest ih =>
    simp only [List.foldl_cons]
    apply ih
    unfold checkOne
    split
    · exact oo_tryNotar P st _ hs
    · exact hs

theorem oo_step (P : Params) (st : State H) (e : Event H) (hs : OverOk st) : OverOk (step P st e) := by
  cases e with
  | block b =>
    simp only [step]
    have h1 := oo_tryNotar P st b hs
    generalize tryNotar P st b = res at h1 ⊢
    obtain ⟨ok, st1⟩ := res
    dsimp only
    split
    · exact oo_checkPending P st1 h1
    split
    · exact h1
    · exact h1
  | timeout s =>
    simp only [step]
    split
    · exact oo_trySkipWindow P st s hs
    · exact hs
  | blockNotarized s h =>
    simp only [step]
    exact oo_tryFinal _ s h (oo_set st s { st.slots s with blockNotarized := (st.slots s).blockNotarized ++ [h] } ⟨fun _ h => h, id, fun _ h => h, fun _ h => List.mem_append_left _ h, id, id⟩
      rfl hs)
  | parentReady s h now =>
    simp only [step]
    have h1 := oo_checkPending P _ (oo_set st s { st.slots s with parentReady := (st.slots s).parentReady ++ [h] }
      ⟨fun _ h => List.mem_append_left _ h, id, fun _ h => h, fun _ h => h, id, id⟩ rfl hs)
    split
    · exact h1
    · exact h1
  | safeToNotar s h =>
    simp only [step]
    have h1 := oo_trySkipWindow P st s hs
    generalize trySkipWindow P st s = st1 at h1 ⊢
    split
    · exact oo_set (st1.send (.notarFallback s h)) s { st1.slots s with badWindow := true } ⟨fun _ h => h, id, fun _ h => h, fun _ h => h, id, fun _ => rfl⟩ rfl
        (oo_calm (calm_send st1 _) rfl h1)
    · exact h1
  | safeToSkip s =>
    simp only [step]
    have h1 := oo_trySkipWindow P st s hs
    generalize trySkipWindow P st s = st1 at h1 ⊢
    split
    · exact oo_set (st1.send (.skipFallback s)) s { st1.slots s with badWindow := true } ⟨fun _ h => h, id, fun _ h => h, fun _ h => h, id, fun _ => rfl⟩ rfl
        (oo_calm (calm_send st1 _) rfl h1)
    · exact h1

/-- **Lemma 37, the node's step.** Whatever the events, `ItsOver` is in a slot's state only with a block of
the slot that the node voted to notarize and that the Pool reported notarized (`BlockNotarized`). -/
theorem itsOver_notarized (P : Params) (evs : List (Event H)) (s : Nat)
    (h : ((run P State.init evs).slots s).itsOver = true) :
    ∃ b ∈ ((run P State.init evs).slots s).blockNotarized, b ∈ ((run P State.init evs).slots s).votedNotar := by
  have oo_run : ∀ (st : State H) (l : List (Event H)), OverOk st → OverOk (run P st l) := by
    intro st l hs
    unfold run
    induction l generalizing st with
    | nil => exact hs
    | cons e rest ih => exact ih _ (oo_step P st e hs)
  exact oo_run _ evs overOk_init s h

end Alpenglow
