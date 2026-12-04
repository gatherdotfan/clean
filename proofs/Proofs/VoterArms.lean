import Proofs.VoterEvents
import Proofs.VoterLiveReady

/-!
# When `Voter`'s deadlines fall, from its code

A deadline (`Timer`) is put among the timers in one place only: `arm`, from `startTimers`, at the time
`now` of the event being handled, for `now + delay + (k - k0 + 1) · slotTime` (slot `k` of a window found
ready at `k0`, `delay ≥ 400` ms). No step changes a deadline once set: `tryRoot` and `tick` only take
some away. So every deadline among the timers at any point of a run was set at some earlier point, by an
event that told a time `now` (or by `start`, at the run's first time), and falls no earlier than
`now + 400 + (k - k0 + 1) · slotTime` (`Late`).

* `arms_apply`: one event. A deadline after it was there before, or the event tells a time `now` and the
  deadline is `Late` for `now`. (For each of `Voter`'s steps, `arms_*`.)
* `timer_origin`: a run. Every deadline among the timers at boundary `j` was there at a boundary `i ≤ j`
  where it was new: `i = 0` (`start`, at `R.now`) or `i = i' + 1` for an event `i'` that tells a time
  `now`; and it is `Late` for that time.
* `fires_of_time`: `Fires` (the clock, for `THonest.skip`'s timeouts) of `Time`, an assumption about the
  environment's clock only: every event that tells a time tells the model's time at the boundary after
  it, the run starts at the model's time, times stay below `2⁶⁴` less an hour and four slot times, and the
  model's `Δt ≤ 400` ms and `Δb ≤` the slot time.
-/

namespace Voter.Stream

open Voter Voter.Events

/-- Deadline `t` falls no earlier than `now + 400 + (k - k0 + 1) · T` (slot `k`, its window ready at `k0`). -/
def Late (now T : UInt64) (t : Timer) : Prop :=
  now.toNat + 400 + (t.slot.toNat - t.ready.toNat + 1) * T.toNat ≤ t.at_.toNat

/-- `now` is far enough below `2⁶⁴` that a deadline set at `now` (an hour's wait at most, four slot times) does
not overflow. -/
def Fits (now T : UInt64) : Prop := now.toNat + 3600000 + 4 * T.toNat < 18446744073709551616

/-- From `a` (of slot time `T`) to `b`: the slot time kept, and every deadline of `b` was in `a` or is `Late`
for `now`. -/
def Arms (now T : UInt64) (a b : State) : Prop :=
  a.slotTime = T → b.slotTime = T ∧ ∀ t ∈ b.timers.toList, t ∈ a.timers.toList ∨ Late now T t

section
variable {now T : UInt64}

theorem arms_refl (a : State) : Arms now T a a := fun h => ⟨h, fun _ ht => Or.inl ht⟩

theorem arms_trans {a b c : State} (h1 : Arms now T a b) (h2 : Arms now T b c) : Arms now T a c := fun h => by
  obtain ⟨hb, k1⟩ := h1 h
  obtain ⟨hc, k2⟩ := h2 hb
  refine ⟨hc, fun t ht => ?_⟩
  rcases k2 t ht with h' | h'
  · exact k1 t h'
  · exact Or.inr h'

theorem arms_eq {a b : State} (ht : b.timers = a.timers) (hs : b.slotTime = a.slotTime) : Arms now T a b :=
  fun h => ⟨by rw [hs]; exact h, fun t h' => Or.inl (by rw [ht] at h'; exact h')⟩

theorem arms_frame {a b : State} (hf : Frame a b) : Arms now T a b :=
  fun h => ⟨by rw [hf.2.2]; exact h, fun t ht => Or.inl (hf.1 t ht)⟩

theorem add_toNat_le (a b : UInt64) : (a + b).toNat ≤ a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_le _ _

/-- The deadlines `arm` adds at `now + d` are `Late` for `now`. -/
theorem late_arm (ts : Array Timer) (slot d : UInt64) (hd1 : 400 ≤ d.toNat) (hd2 : d ≤ 3600000) (hf : Fits now T)
    (t : Timer) (ht : t ∈ (arm ts slot (now + d) T).toList) : t ∈ ts.toList ∨ Late now T t := by
  have h2 := UInt64.le_iff_toNat_le.mp hd2
  have h36 : (3600000 : UInt64).toNat = 3600000 := rfl
  rw [h36] at h2
  unfold Fits at hf
  have key : ∀ (s' a : UInt64) (B : Nat), (s'.toNat - slot.toNat + 1) * T.toNat ≤ B →
      now.toNat + d.toNat + B ≤ a.toNat → Late now T ⟨slot, s', a⟩ := by
    intro s' a B hB ha
    unfold Late
    dsimp only
    generalize (s'.toNat - slot.toNat + 1) * T.toNat = P at hB ⊢
    omega
  have sl : ∀ m : UInt64, m.toNat ≤ 3 → (slot + m).toNat - slot.toNat + 1 ≤ m.toNat + 1 := by
    intro m _
    have := add_toNat_le slot m
    omega
  rcases mem_arm _ _ _ _ t ht with h | rfl | rfl | rfl | rfl
  · exact Or.inl h
  · right
    refine key slot _ (1 * T.toNat) (Nat.mul_le_mul_right _ (by omega)) ?_
    simp only [UInt64.toNat_add]; omega
  · right
    refine key _ _ (2 * T.toNat) (Nat.mul_le_mul_right _ (sl 1 (by decide))) ?_
    simp only [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
  · right
    refine key _ _ (3 * T.toNat) (Nat.mul_le_mul_right _ (sl 2 (by decide))) ?_
    simp only [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
  · right
    refine key _ _ (4 * T.toNat) (Nat.mul_le_mul_right _ (sl 3 (by decide))) ?_
    simp only [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega

/-! ## Each of `Voter`'s steps -/

theorem arms_put (st : State) (r : Slot) : Arms now T st (st.put r) := arms_frame (put_frame _ _)

theorem arms_does (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) : Arms now T st (st.does k s id) :=
  arms_eq (does_timers _ _ _ _) (does_slotTime _ _ _ _)

theorem arms_wants (st : State) (b : Block) : Arms now T st (st.wants b) := arms_frame (wants_frame _ _)

theorem arms_tryFinal (st : State) (b : Block) : Arms now T st (st.tryFinal b) :=
  arms_eq (tryFinal_timers _ _) (tryFinal_slotTime _ _)

theorem arms_tryNotarize (st : State) (b p : Block) : Arms now T st (st.tryNotarize b p).1 :=
  arms_eq (tryNotarize_timers _ _ _) (tryNotarize_slotTime _ _ _)

theorem arms_notarFallback (st : State) (b : Block) : Arms now T st (st.notarFallback b) :=
  arms_frame (notarFallback_frame _ _)

theorem arms_skipFallbackVote (st : State) (s : UInt64) : Arms now T st (st.skipFallbackVote s) :=
  arms_frame (skipFallbackVote_frame _ _)

theorem arms_tryRoot (st : State) : Arms now T st st.tryRoot := arms_frame (tryRoot_frame _)

theorem arms_hold (st : State) (b p : Block) : Arms now T st (st.hold b p) := arms_frame (hold_frame _ _ _)

theorem arms_stall (st : State) (f : UInt64) : Arms now T st (st.stall f) := arms_frame (stall_frame _ _)

theorem arms_trySafe (st0 : State) : Arms now T st0 st0.trySafe := by
  unfold State.trySafe
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_value (fun s => Arms now T st0 s) _ _ _ ?_ (arms_refl _)
  intro r s hs
  show Arms now T st0 (forIn (m := Id) r.safe s _)
  rw [← Array.forIn_toList]
  refine forIn_value (fun s => Arms now T st0 s) _ _ _ ?_ hs
  intro b s hs
  split
  · exact arms_trans hs (arms_notarFallback _ _)
  split
  · rw [← Array.forIn_toList]
    have inner := forIn_value (fun p : State × Bool => Arms now T st0 p.1) r.held.toList (s, false)
      (fun h p => if h.block.same b = true then
          if p.fst.certifiedParent h.parent = true then pure (ForInStep.yield (p.fst.notarFallback b, true))
          else pure (ForInStep.yield (p.fst, true))
        else pure (ForInStep.yield (p.fst, p.snd)))
      (by
        intro h p hp
        split
        · split
          · exact arms_trans hp (arms_notarFallback _ _)
          · exact hp
        · exact hp) hs
    generalize forIn (m := Id) r.held.toList (s, false) _ = res at inner ⊢
    show Arms now T st0 (if (!res.snd) = true then pure (ForInStep.yield (res.fst.wants b)) else pure (ForInStep.yield res.fst) : Id _).value
    split
    · exact arms_trans inner (arms_wants _ _)
    · exact inner
  · exact hs

theorem arms_tryWaiting (st0 : State) : Arms now T st0 st0.tryWaiting := by
  unfold State.tryWaiting
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_value (fun s => Arms now T st0 s) _ _ _ ?_ (arms_refl _)
  intro r s hs
  show Arms now T st0 (forIn (m := Id) r.held s _)
  rw [← Array.forIn_toList]
  refine forIn_value (fun s => Arms now T st0 s) _ _ _ ?_ hs
  intro h s hs
  exact arms_trans hs (arms_tryNotarize _ _ _)

/-- The one step that sets deadlines: at `now`, each `Late` for `now`. -/
theorem arms_startTimers (st : State) (slot : UInt64) (hf : Fits now T) : Arms now T st (st.startTimers slot now) := by
  rw [startTimers_eq]; split
  · exact arms_refl _
  · intro hT
    refine ⟨hT, fun t ht => ?_⟩
    rw [hT] at ht
    exact late_arm _ _ _ (delay_ge _ _) (delay_le _ _) hf t ht

theorem arms_parentReady (st : State) (slot : UInt64) (p : Block) (hf : Fits now T) :
    Arms now T st (st.parentReady slot p now) := by
  unfold State.parentReady
  split
  · exact arms_refl _
  · dsimp only
    have h1 : Arms now T st (if among (st.about slot).ready p then st else st.put { st.about slot with ready := (st.about slot).ready.push p }) := by
      split
      · exact arms_refl _
      · exact arms_put _ _
    have h2 := arms_trans (arms_trans h1 (arms_tryWaiting _)) (arms_startTimers _ slot hf)
    generalize ((if among (st.about slot).ready p then st else st.put { st.about slot with ready := (st.about slot).ready.push p }).tryWaiting).startTimers slot now = s at h2 ⊢
    exact arms_trans h2 (arms_eq rfl rfl)

theorem arms_armFinal (st0 : State) (b : Block) (hf : Fits now T) : Arms now T st0 (st0.armFinal b now) := by
  unfold State.armFinal
  simp only [Id.run]
  split
  · rw [← Array.forIn_toList]
    refine forIn_value (fun s => Arms now T st0 s) _ _ _ ?_ (arms_refl _)
    intro h s hs
    split
    · exact arms_trans hs (arms_parentReady _ _ _ hf)
    · exact hs
  · exact arms_refl _

theorem arms_settle (st0 : State) (b : Block) (hf : Fits now T) : Arms now T st0 (st0.settle b now) := by
  unfold State.settle
  dsimp only
  split
  · exact arms_trans (arms_tryRoot _) (arms_armFinal _ _ hf)
  · exact arms_tryRoot _

theorem arms_finalized (st0 : State) (b : Block) (hf : Fits now T) : Arms now T st0 (st0.finalized b now) := by
  unfold State.finalized
  dsimp only
  have h0 : Arms now T st0 (if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0) := by
    split
    · exact arms_eq rfl rfl
    · exact arms_refl _
  generalize (if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0) = st at h0 ⊢
  split
  · exact h0
  · split
    · exact arms_trans h0 (arms_settle _ _ hf)
    · have e1 : Arms now T st ({ st with final := st.final.push b } : State) := arms_eq rfl rfl
      have e2 := arms_wants (now := now) (T := T) ({ st with final := st.final.push b } : State) b
      have e3 := arms_settle (({ st with final := st.final.push b } : State).wants b) b hf
      exact arms_trans h0 (arms_trans (arms_trans e1 e2) e3)

theorem arms_spread (st0 : State) (from_ : UInt64) (parents : Array Block) (hf : Fits now T) :
    Arms now T st0 (st0.spread from_ parents now) := by
  rw [spread_flat]
  refine forIn_value (fun p : State × UInt64 => Arms now T st0 p.1) _ (st0, from_) _ ?_ (arms_refl _)
  intro _ p hp
  dsimp only [spreadStep]
  rw [← Array.forIn_toList]
  have inner := forIn_value (fun s => Arms now T st0 s) parents.toList p.1
    (fun q s => if (!among (s.about p.2).ready q) = true then
        pure (ForInStep.yield (if (p.2 % 4 == 0) = true then s.parentReady p.2 q now
          else s.put { s.about p.2 with ready := (s.about p.2).ready.push q }))
      else pure (ForInStep.yield s))
    (by
      intro q s hs
      split
      · show Arms now T st0 (if (p.2 % 4 == 0) = true then s.parentReady p.2 q now
          else s.put { s.about p.2 with ready := (s.about p.2).ready.push q })
        split
        · exact arms_trans hs (arms_parentReady _ _ _ hf)
        · exact arms_trans hs (arms_put _ _)
      · exact hs) hp
  generalize forIn (m := Id) parents.toList p.1 _ = res at inner ⊢
  show Arms now T st0 ((if (!(res.about p.2).skipCert) = true then pure (ForInStep.done (res, p.2)) else pure (ForInStep.yield (res, p.2 + 1)) : Id _).value).1
  split
  · exact inner
  · exact inner

theorem arms_certifiedAbove (st : State) (b : Block) (floor : UInt64) (hf : Fits now T) :
    Arms now T st (st.certifiedAbove b now floor) := by
  unfold State.certifiedAbove
  dsimp only
  split
  · exact arms_refl _
  · have h1 := arms_trans (arms_put (now := now) (T := T) st { st.about b.slot with certified := (st.about b.slot).certified.push b })
      (arms_spread _ (b.slot + 1) ((Array.emptyWithCapacity 1 : Array Block).push b) hf)
    generalize (st.put { st.about b.slot with certified := (st.about b.slot).certified.push b }).spread (b.slot + 1) ((Array.emptyWithCapacity 1 : Array Block).push b) now = s at h1 ⊢
    split
    · exact arms_trans h1 (arms_trySafe _)
    · exact h1

theorem arms_certifiedBlock (st : State) (b : Block) (hf : Fits now T) : Arms now T st (st.certifiedBlock b now) :=
  arms_certifiedAbove _ _ _ hf

theorem arms_certificate (st0 : State) (kind : UInt8) (slot : UInt64) (id : ByteArray) (hf : Fits now T) :
    Arms now T st0 (st0.certificate kind slot id now) := by
  unfold State.certificate
  simp only [Id.run]
  split
  · exact arms_refl _
  · split
    · split
      · exact arms_trans (arms_wants _ _) (arms_certifiedBlock _ _ hf)
      · exact arms_certifiedBlock _ _ hf
    · split
      · split
        · exact arms_refl _
        · have h1 : Arms now T st0 ((((st0.put { st0.about slot with notarized := (st0.about slot).notarized.push ⟨slot, id⟩ }).tryFinal ⟨slot, id⟩).wants ⟨slot, id⟩).certifiedBlock ⟨slot, id⟩ now) :=
            arms_trans (arms_trans (arms_trans (arms_put _ _) (arms_tryFinal _ _)) (arms_wants _ _)) (arms_certifiedBlock _ _ hf)
          split
          · exact arms_trans h1 (arms_finalized _ _ hf)
          · exact h1
      · split
        · split
          · exact arms_refl _
          · rw [← Array.forIn_toList]
            refine forIn_value (fun s => Arms now T st0 s) _ _ _ ?_ (arms_put _ _)
            intro x s hs
            exact arms_trans hs (arms_finalized _ _ hf)
        · split
          · exact arms_trans (arms_finalized _ _ hf) (arms_certifiedAbove _ _ _ hf)
          · split
            · exact arms_trans (arms_put _ _) (arms_spread _ _ _ hf)
            · exact arms_refl _

theorem arms_withSafe (st : State) (slot : UInt64) (safe : Array Block) : Arms now T st (st.withSafe slot safe) := by
  unfold State.withSafe; dsimp only; split
  · exact arms_trans (arms_put _ _) (arms_trySafe _)
  · exact arms_refl _

theorem arms_weigh (st : State) (slot : UInt64) (notar : Array (ByteArray × UInt64)) (skip total : UInt64) :
    Arms now T st (st.weigh slot notar skip total) := by
  unfold State.weigh; dsimp only; split
  · exact arms_refl _
  · split
    · exact arms_trans (arms_withSafe _ _ _) (arms_skipFallbackVote _ _)
    · exact arms_withSafe _ _ _

theorem arms_notarizeHeld (st : State) (b p : Block) : Arms now T st (st.notarizeHeld b p) := by
  unfold State.notarizeHeld; dsimp only; split
  · exact arms_trans (arms_tryNotarize _ _ _) (arms_tryWaiting _)
  · exact arms_tryNotarize _ _ _

theorem arms_safeAgain (st : State) : Arms now T st st.safeAgain := by
  unfold State.safeAgain; split
  · exact arms_trySafe _
  · exact arms_refl _

theorem arms_block (st : State) (b p : Block) (hf : Fits now T) : Arms now T st (st.block b p now) := by
  unfold State.block; split
  · exact arms_refl _
  · exact arms_trans (arms_trans (arms_trans (arms_hold _ _ _) (arms_notarizeHeld _ _ _)) (arms_safeAgain _))
      (arms_settle _ _ hf)

theorem tick_slotTime (st : State) (x : UInt64) : (st.tick x).slotTime = st.slotTime := by
  rw [tick_eq]
  refine forIn_value (fun s : State => s.slotTime = st.slotTime) _ _ _ ?_ rfl
  intro t s hs
  show (tickStep x t s).value.slotTime = st.slotTime
  unfold tickStep
  split
  · show (s.skipWindow t.slot).slotTime = _; rw [skipWindow_slotTime]; exact hs
  · exact hs

theorem arms_tick (st : State) (x : UInt64) : Arms now T st (st.tick x) :=
  fun h => ⟨by rw [tick_slotTime]; exact h, fun t ht => Or.inl (Dl.tick_timers_sub st x t ht)⟩

end

/-- No deadline is `Late` for the last time a `UInt64` tells. -/
theorem not_late_max (T : UInt64) (t : Timer) : ¬ Late 18446744073709551615 T t := by
  unfold Late
  have := t.at_.toNat_lt
  have h : (18446744073709551615 : UInt64).toNat = 18446744073709551615 := rfl
  rw [h]; omega

/-- **One event.** Every deadline after it was there before, or the event tells a time `now` and the deadline
falls no earlier than `now + 400 + (k - k0 + 1) · slotTime`. The slot time stays. -/
theorem arms_apply (st : State) (e : Event) (hf : ∀ now, clockOf e = some now → Fits now st.slotTime) :
    (e.apply st).slotTime = st.slotTime ∧ ∀ t ∈ (e.apply st).timers.toList,
      t ∈ st.timers.toList ∨ ∃ now, clockOf e = some now ∧ Late now st.slotTime t := by
  have timed : ∀ now, clockOf e = some now → Arms now st.slotTime st (e.apply st) →
      (e.apply st).slotTime = st.slotTime ∧ ∀ t ∈ (e.apply st).timers.toList, t ∈ st.timers.toList ∨
        ∃ now, clockOf e = some now ∧ Late now st.slotTime t := fun now hc h => by
    obtain ⟨hs, k⟩ := h rfl
    exact ⟨hs, fun t ht => (k t ht).imp id (fun l => ⟨now, hc, l⟩)⟩
  have untimed : Arms 18446744073709551615 st.slotTime st (e.apply st) →
      (e.apply st).slotTime = st.slotTime ∧ ∀ t ∈ (e.apply st).timers.toList, t ∈ st.timers.toList ∨
        ∃ now, clockOf e = some now ∧ Late now st.slotTime t := fun h => by
    obtain ⟨hs, k⟩ := h rfl
    exact ⟨hs, fun t ht => (k t ht).imp id (fun l => absurd l (not_late_max _ _))⟩
  cases e with
  | block b p now => exact timed now rfl (arms_block _ _ _ (hf now rfl))
  | certificate k s id now => exact timed now rfl (arms_certificate _ _ _ _ (hf now rfl))
  | weigh s notar skip total => exact untimed (arms_weigh _ _ _ _ _)
  | stall f => exact untimed (arms_stall _ _)
  | tick now => exact untimed (arms_tick _ _)

theorem arms_from (st0 : State) (slot : UInt64) (p : Block) {now T : UInt64} (hf : Fits now T)
    (h0 : st0.slotTime = T) (he : ∀ t, t ∉ st0.timers.toList) :
    (st0.parentReady slot p now).slotTime = T ∧ ∀ t ∈ (st0.parentReady slot p now).timers.toList, Late now T t := by
  obtain ⟨hs, k⟩ := arms_parentReady (now := now) (T := T) st0 slot p hf h0
  refine ⟨hs, fun t ht => ?_⟩
  rcases k t ht with h | h
  · exact absurd h (he t)
  · exact h

/-- `start`'s deadlines are `Late` for its time. -/
theorem arms_start (r0 : Block) (T now : UInt64) (hf : Fits now T) :
    (start r0 T now).slotTime = T ∧ ∀ t ∈ (start r0 T now).timers.toList, Late now T t := by
  unfold start
  exact arms_from _ _ _ hf (by rfl) (by simp)

/-! ## A run -/

theorem st_start (R : Run) : R.st 0 = start R.r0 R.T R.now := rfl

/-- Every time an event tells, and the run's first, fit (`Fits`). -/
def Run.Fit (R : Run) : Prop := Fits R.now R.T ∧ ∀ j now, clockOf (R.ev j) = some now → Fits now R.T

/-- **Where a deadline comes from.** Every deadline among the timers at boundary `j` was among them at a
boundary `i ≤ j` at which it was new: the first (`start`, at `R.now`), or the one after an event `i'` that told
a time `now`. It falls no earlier than that time plus `400 + (k - k0 + 1) · slotTime`. The slot time is
`R.T` throughout. -/
theorem timer_origin (R : Run) (hfit : R.Fit) :
    ∀ j, (R.st j).slotTime = R.T ∧ ∀ t ∈ (R.st j).timers.toList, ∃ i, i ≤ j ∧ t ∈ (R.st i).timers.toList ∧
      ((i = 0 ∧ Late R.now R.T t) ∨ ∃ i' now, i = i' + 1 ∧ clockOf (R.ev i') = some now ∧ Late now R.T t) := by
  intro j
  induction j with
  | zero =>
    obtain ⟨hs, k⟩ := arms_start R.r0 R.T R.now hfit.1
    rw [st_start]
    exact ⟨hs, fun t ht => ⟨0, Nat.le_refl _, by rw [st_start]; exact ht, Or.inl ⟨rfl, k t ht⟩⟩⟩
  | succ j ih =>
    obtain ⟨hs, k⟩ := ih
    have a := arms_apply (R.st j) (R.ev j) (fun now hc => by rw [hs]; exact hfit.2 j now hc)
    rw [Run.st_succ]
    refine ⟨by rw [a.1, hs], fun t ht => ?_⟩
    rcases a.2 t ht with h | ⟨now, hc, hl⟩
    · obtain ⟨i, hi, hm, ho⟩ := k t h
      exact ⟨i, Nat.le_succ_of_le hi, hm, ho⟩
    · refine ⟨j + 1, Nat.le_refl _, by rw [Run.st_succ]; exact ht, Or.inr ⟨j, now, rfl, hc, ?_⟩⟩
      rw [hs] at hl; exact hl

/-- **What the clock must be**, the environment's part of `Fires`: every event that tells a time tells the
model's time at the boundary after it, the run starts at the model's time `τ 0`, the times fit (`Run.Fit`),
and the model's `Δt` and `Δb` are no more than 400 ms and the slot time. -/
structure Time (R : Run) (τ : Nat → Nat) (Δt Δb : Nat) : Prop where
  told : ∀ j now, clockOf (R.ev j) = some now → τ (j + 1) = now.toNat
  start : τ 0 = R.now.toNat
  fit : R.Fit
  dt : Δt ≤ 400
  db : Δb ≤ R.T.toNat

end Voter.Stream
