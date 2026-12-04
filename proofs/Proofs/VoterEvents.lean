import Proofs.VoterModel
import Proofs.AlpenglowLive

/-!
# The model's events are the ones `Voter` was told of

`voter_runs_model` finds events of the model's (`Alpenglow.Event`) on which the model casts exactly the
votes `Voter` casts. Here, checked by Lean's kernel: each of those events is one the Pool, Blokstor and the
clock report on what `Voter` was told up to and including the event it handles, given at the time and
in the model state it is applied to (`Just`):

* `Block(s, hash, parent)`: a block executed here and found valid, built on that parent (Blokstor);
* `BlockNotarized(s, hash)`: a notarization certificate for the block;
* `ParentReady(s, hash)`, at the time of the event: Definition 15 (the parent certified, or the block
  this validator started from, and every slot between certified skipped), or the departure for a final
  block's window (`ByFinal`), with `s` the first slot of a window;
* `Timeout(s)`, at the time of a tick: a deadline of `s` has passed (Definition 17's deadlines as
  `Voter` sets them: for a window found ready, for its slots from the ready one on); and, in a timed run
  (`Timed`: the model's Δtimeout at most 400 ms and Δblock at most `Voter`'s slot time, no event's time
  before an earlier one's, times far from the end of `UInt64`), when that deadline was set for a window
  found ready at its first slot, the model had scheduled `Timeout(s)` no later than that deadline: no skip
  of `Voter`'s comes before the model's;
* `SafeToNotar(s, hash)`: Definition 16: two fifths of the stake voted for the block, or one fifth with
  three fifths for it or to skip; this validator voted in `s`, but not for the block; and if `s` does not
  open its window, the block's parent is certified (or final, or the block this validator started from);
* `SafeToSkip(s)`: Definition 16: two fifths voted to skip `s` or for other blocks than the most voted for,
  and this validator voted for a block of `s`.

The events come in one block per event `Voter` is given (`voter_events`), each block justified by what
was told up to and including that event.

The times (`voter_timing`, the model with Δtimeout = 400 ms and Δblock = `Voter`'s slot time): when
`Voter` sets the deadlines of a window found ready at its first slot, the model's `ParentReady` there
schedules its timeouts, and each of `Voter`'s deadlines is the model's timeout of the slot plus the wait
of `State.delay` less 400 ms: exactly the model's when no stall is noted (`deadline_exact`), later while
nothing is final. A later deadline only puts a skip off. The departure: `Voter` also sets deadlines from a
parent ready in the middle of a window (the slot after the root at `start`, and the final block's rule,
`ByFinal`; slot 1, the first window's first slot, is never after a root past genesis), where the model sets
none; those are the deadlines this says nothing of.
-/

namespace Voter.Events
open Voter Voter.Model

/-! ## In the model, a window with a skip or fallback vote has every slot voted in -/

/-- Every slot of a window in which the model cast a skip or fallback vote is voted in. -/
def BW (m : MState) : Prop :=
  ∀ x, (m.slots x).badWindow = true → ∀ n, n - n % 4 = x - x % 4 → (m.slots n).voted = true

theorem bw_congr {a b : MState} (hb : BW a) (h : b.slots = a.slots) : BW b := by
  intro x hx n hn; rw [h] at hx ⊢; exact hb x hx n hn

theorem bw_set {m : MState} (hb : BW m) (s : Nat) (r : Alpenglow.SlotState Block)
    (hv : (m.slots s).voted = true → r.voted = true)
    (hbw : r.badWindow = true → (m.slots s).badWindow = true ∨ ∀ n, n - n % 4 = s - s % 4 → (m.slots n).voted = true) :
    BW (m.set s r) := by
  have up : ∀ n, (m.slots n).voted = true → ((m.set s r).slots n).voted = true := by
    intro n hn
    simp only [Alpenglow.set_slots]
    by_cases e : n = s
    · rw [ite_t e]; exact hv (e ▸ hn)
    · rw [ite_f e]; exact hn
  intro x hx n hn
  simp only [Alpenglow.set_slots] at hx
  by_cases e : x = s
  · rw [ite_t e] at hx
    subst e
    rcases hbw hx with ho | hall
    · exact up n (hb x ho n hn)
    · exact up n (hall n hn)
  · rw [ite_f e] at hx
    exact up n (hb x hx n hn)

theorem bw_tryFinal {m : MState} (hb : BW m) (s : Nat) (h : Block) : BW (Alpenglow.tryFinal m s h) := by
  unfold Alpenglow.tryFinal; dsimp only
  split
  · exact bw_set (bw_congr hb rfl) s _ (fun hv => hv) (fun hx => Or.inl hx)
  · exact hb

theorem bw_tryNotar (P : Alpenglow.Params) {m : MState} (hb : BW m) (B : Alpenglow.Block Block) :
    BW (Alpenglow.tryNotar P m B).2 := by
  unfold Alpenglow.tryNotar; dsimp only
  split
  · exact hb
  split
  · apply bw_tryFinal
    exact bw_congr (bw_set (m := m.send (.notar B.slot B.hash)) (bw_congr hb rfl) B.slot
      { m.slots B.slot with voted := true, votedNotar := (m.slots B.slot).votedNotar ++ [B.hash] }
      (fun _ => rfl) (fun hx => Or.inl hx)) rfl
  · exact hb

theorem bw_checkPending (P : Alpenglow.Params) {m : MState} (hb : BW m) : BW (Alpenglow.checkPending P m) := by
  unfold Alpenglow.checkPending
  generalize List.range m.horizon = l
  induction l generalizing m with
  | nil => exact hb
  | cons k rest ih =>
    simp only [List.foldl_cons]
    apply ih
    unfold Alpenglow.checkOne
    split
    · exact bw_tryNotar P hb _
    · exact hb

theorem skipOne_bad (m : MState) (k y : Nat) :
    ((Alpenglow.skipOne m k).slots y).badWindow = true → (m.slots y).badWindow = true ∨ y = k := by
  unfold Alpenglow.skipOne; dsimp only
  split
  · exact Or.inl
  · intro hx
    by_cases e : y = k
    · exact Or.inr e
    · left; simpa [Alpenglow.State.unpend, e] using hx

theorem foldl_bad (l : List Nat) (m : MState) (y : Nat) :
    ((l.foldl Alpenglow.skipOne m).slots y).badWindow = true → (m.slots y).badWindow = true ∨ y ∈ l := by
  induction l generalizing m with
  | nil => intro h; exact Or.inl h
  | cons k rest ih =>
    intro h
    simp only [List.foldl_cons] at h
    rcases ih _ h with h1 | h1
    · rcases skipOne_bad m k y h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (by simp [h2])
    · exact Or.inr (by simp [h1])

/-- After a skip of the window of `s`, every slot of it is voted in. -/
theorem skipWindow_voted (P : Alpenglow.Params) (hw : P.window = 4) (m : MState) (s n : Nat)
    (hn : n - n % 4 = s - s % 4) : ((Alpenglow.trySkipWindow P m s).slots n).voted = true := by
  unfold Alpenglow.trySkipWindow
  rw [(foldl_skip (P.windowSlots s) m n).1]
  have : n ∈ P.windowSlots s := (mem_window P hw s n).mpr hn
  simp [this]

theorem bw_skipWindow (P : Alpenglow.Params) (hw : P.window = 4) {m : MState} (hb : BW m) (s : Nat) :
    BW (Alpenglow.trySkipWindow P m s) := by
  intro x hx n hn
  have hx' := hx
  unfold Alpenglow.trySkipWindow at hx'
  rcases foldl_bad _ m x hx' with h1 | h1
  · unfold Alpenglow.trySkipWindow
    rw [(foldl_skip (P.windowSlots s) m n).1, hb x h1 n hn]; rfl
  · exact skipWindow_voted P hw m s n (by rw [mem_window P hw] at h1; omega)

theorem bw_step (P : Alpenglow.Params) (hw : P.window = 4) {m : MState} (hb : BW m) (e : Alpenglow.Event Block) :
    BW (Alpenglow.step P m e) := by
  cases e with
  | block B =>
    simp only [Alpenglow.step]
    have h1 := bw_tryNotar P hb B
    generalize Alpenglow.tryNotar P m B = res at h1 ⊢
    obtain ⟨ok, st1⟩ := res
    dsimp only
    split
    · exact bw_checkPending P h1
    split
    · exact bw_congr (a := st1) h1 rfl
    · exact h1
  | timeout s =>
    simp only [Alpenglow.step]
    split
    · exact bw_skipWindow P hw hb s
    · exact hb
  | blockNotarized s h =>
    simp only [Alpenglow.step]
    exact bw_tryFinal (bw_set hb s { m.slots s with blockNotarized := (m.slots s).blockNotarized ++ [h] }
      (fun hv => hv) (fun hx => Or.inl hx)) s h
  | parentReady s h now =>
    simp only [Alpenglow.step]
    have h1 := bw_checkPending P (bw_set hb s { m.slots s with parentReady := (m.slots s).parentReady ++ [h] }
      (fun hv => hv) (fun hx => Or.inl hx))
    split
    · exact bw_congr h1 rfl
    · exact h1
  | safeToNotar s h =>
    simp only [Alpenglow.step]
    have h1 := bw_skipWindow P hw hb s
    have h2 := skipWindow_voted P hw m s
    generalize Alpenglow.trySkipWindow P m s = st1 at h1 h2 ⊢
    split
    · exact bw_set (bw_congr h1 rfl) s _ (fun hv => hv) (fun _ => Or.inr (fun n hn => h2 n hn))
    · exact h1
  | safeToSkip s =>
    simp only [Alpenglow.step]
    have h1 := bw_skipWindow P hw hb s
    have h2 := skipWindow_voted P hw m s
    generalize Alpenglow.trySkipWindow P m s = st1 at h1 h2 ⊢
    split
    · exact bw_set (bw_congr h1 rfl) s _ (fun hv => hv) (fun _ => Or.inr (fun n hn => h2 n hn))
    · exact h1

theorem bw_run (P : Alpenglow.Params) (hw : P.window = 4) {m : MState} (hb : BW m)
    (evs : List (Alpenglow.Event Block)) : BW (Alpenglow.run P m evs) := by
  unfold Alpenglow.run
  induction evs generalizing m with
  | nil => exact hb
  | cons e rest ih => exact ih (bw_step P hw hb e)

theorem bw_initAt (R : UInt64) : BW (initAt R) := by
  intro x hx
  simp only [initAt] at hx
  split at hx <;> simp [Alpenglow.SlotState.empty] at hx

/-- A skip of a window again, and the model's `SafeToNotar` and `SafeToSkip` after one, change nothing. -/
theorem trySkip_idem (P : Alpenglow.Params) (hw : P.window = 4) (m : MState) (s : Nat) :
    Alpenglow.trySkipWindow P (Alpenglow.trySkipWindow P m s) s = Alpenglow.trySkipWindow P m s :=
  trySkipWindow_noop P _ s (fun n hn => skipWindow_voted P hw m s n ((mem_window P hw s n).mp hn))

theorem run_safeToNotar_idem (P : Alpenglow.Params) (hw : P.window = 4) (m : MState) (s : Nat) (h : Block) :
    Alpenglow.run P (Alpenglow.trySkipWindow P m s) [.safeToNotar s h] = Alpenglow.run P m [.safeToNotar s h] := by
  show Alpenglow.step P (Alpenglow.trySkipWindow P m s) (.safeToNotar s h) = Alpenglow.step P m (.safeToNotar s h)
  simp only [Alpenglow.step, trySkip_idem P hw m s]

theorem run_safeToSkip_idem (P : Alpenglow.Params) (hw : P.window = 4) (m : MState) (s : Nat) :
    Alpenglow.run P (Alpenglow.trySkipWindow P m s) [.safeToSkip s] = Alpenglow.run P m [.safeToSkip s] := by
  show Alpenglow.step P (Alpenglow.trySkipWindow P m s) (.safeToSkip s) = Alpenglow.step P m (.safeToSkip s)
  simp only [Alpenglow.step, trySkip_idem P hw m s]

/-! ## `Voter`'s skips, against the model's -/

/-- A skip of the window of a slot after the root is the model's skip of that window. -/
theorem core_trySkip {P : Alpenglow.Params} (hw : P.window = 4) {st : State} {m : MState} (h : Core st m)
    (s : UInt64) (hs : st.root < s) : Core (st.skipWindow s) (Alpenglow.trySkipWindow P m s.toNat) := by
  have hi : (s % 4).toNat ≤ 3 := by rw [mod4]; omega
  have c := core_window h s (s % 4) hi (by rw [first_add]; exact hs)
  have e : Alpenglow.trySkipWindow P m s.toNat = Alpenglow.skipOne (Alpenglow.skipOne (Alpenglow.skipOne
      (Alpenglow.skipOne m (first s).toNat) ((first s).toNat + 1)) ((first s).toNat + 2)) ((first s).toNat + 3) := by
    unfold Alpenglow.trySkipWindow; rw [window_four hw, first_toNat]; simp
  rw [e]; exact c

theorem skip_about_fb (st : State) (x y : UInt64) :
    ((st.skip x).about y).fallbacks = (st.about y).fallbacks ∧
      ((st.skip x).about y).skipFallback = (st.about y).skipFallback := by
  unfold State.skip; dsimp only
  split
  · rw [does_about]
    by_cases hxy : y = x
    · subst hxy
      rw [put_about_at (r := { st.about y with skipped := true }) _ _ (about_slot st y)]; exact ⟨rfl, rfl⟩
    · rw [put_about_other _ _ _ (by rw [about_slot]; exact hxy)]; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem skipWindow_about_fb (st : State) (s y : UInt64) :
    ((st.skipWindow s).about y).fallbacks = (st.about y).fallbacks ∧
      ((st.skipWindow s).about y).skipFallback = (st.about y).skipFallback := by
  unfold State.skipWindow; dsimp only
  obtain ⟨a1, b1⟩ := skip_about_fb st (first s) y
  obtain ⟨a2, b2⟩ := skip_about_fb (st.skip (first s)) (first s + 1) y
  obtain ⟨a3, b3⟩ := skip_about_fb ((st.skip (first s)).skip (first s + 1)) (first s + 2) y
  obtain ⟨a4, b4⟩ := skip_about_fb (((st.skip (first s)).skip (first s + 1)).skip (first s + 2)) (first s + 3) y
  exact ⟨by rw [a4, a3, a2, a1], by rw [b4, b3, b2, b1]⟩

/-- A window with a skip or fallback vote after the root has nothing left to skip. -/
theorem window_noop {st : State} {m : MState} (h : Core st m) (hb : BW m) (x : UInt64) (hx : st.root < x)
    (hbad : (st.about x).bad = true) : st.skipWindow x = st := by
  have hmb : (m.slots x.toNat).badWindow = true := by rw [h.bad x hx]; exact hbad
  have hall := hb _ hmb
  have nv : ∀ k : UInt64, k.toNat ≤ 3 → ¬ (st.root < first x + k ∧ (st.about (first x + k)).any = false) := by
    intro k hk ⟨hl, ha⟩
    have e := h.voted _ hl
    rw [hall _ (by rw [first_add_toNat x k hk, first_toNat]; omega), ha] at e
    exact absurd e (by simp)
  unfold State.skipWindow; dsimp only
  have n0 : ¬ (st.root < first x ∧ (st.about (first x)).any = false) := by
    have := nv 0 (by decide); simpa using this
  rw [skip_noop _ _ n0, skip_noop _ _ (nv 1 (by decide)), skip_noop _ _ (nv 2 (by decide)),
    skip_noop _ _ (nv 3 (by decide))]

theorem size_of_has {ids : Array ByteArray} {id : ByteArray} (h : has ids id = true) : ids.size ≠ 0 := by
  rw [has_eq, List.any_eq_true] at h
  obtain ⟨x, hx, _⟩ := h
  have h1 := List.length_pos_of_mem hx
  rw [Array.length_toList] at h1
  omega

/-! ## What `Voter`'s steps do to its deadlines -/

/-- From `a` to `b`: no deadline added, the root not gone back, the slot time kept. -/
def Frame (a b : State) : Prop :=
  (∀ t ∈ b.timers.toList, t ∈ a.timers.toList) ∧ a.root ≤ b.root ∧ b.slotTime = a.slotTime

theorem frame_eq {a b : State} (ht : b.timers = a.timers) (hr : b.root = a.root) (hs : b.slotTime = a.slotTime) :
    Frame a b :=
  ⟨fun t h => by rw [ht] at h; exact h, by rw [hr]; exact UInt64.le_refl _, hs⟩

theorem put_slotTime (st : State) (r : Slot) : (st.put r).slotTime = st.slotTime := by
  unfold State.put; simp only [Id.run]
  generalize forIn (m := Id) st.slots _ _ = res
  rcases res with ⟨a, b⟩
  cases b <;> rfl

theorem does_slotTime (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) : (st.does k s id).slotTime = st.slotTime := by
  unfold State.does; split <;> rfl

theorem skip_slotTime (st : State) (x : UInt64) : (st.skip x).slotTime = st.slotTime := by
  unfold State.skip; dsimp only; split
  · rw [does_slotTime, put_slotTime]
  · rfl

theorem skipWindow_slotTime (st : State) (s : UInt64) : (st.skipWindow s).slotTime = st.slotTime := by
  simp [State.skipWindow, skip_slotTime]

theorem tryFinal_slotTime (st : State) (b : Block) : (st.tryFinal b).slotTime = st.slotTime := by
  unfold State.tryFinal; dsimp only; split
  · rfl
  · rw [does_slotTime, put_slotTime]

theorem tryNotarize_slotTime (st : State) (b p : Block) : (st.tryNotarize b p).1.slotTime = st.slotTime := by
  unfold State.tryNotarize
  simp only [Id.run]
  split
  · rfl
  · split
    · split
      · rfl
      · exact (tryFinal_slotTime _ _).trans ((does_slotTime _ _ _ _).trans (put_slotTime _ _))
    · split
      · rfl
      · exact (tryFinal_slotTime _ _).trans ((does_slotTime _ _ _ _).trans (put_slotTime _ _))

theorem tryRoot_slotTime (st : State) : st.tryRoot.slotTime = st.slotTime := by
  unfold State.tryRoot
  simp only [Id.run]
  by_cases h : st.best.slot ≤ st.root
  · simp only [h, ite_true]; rfl
  · simp only [h, ite_false]
    exact does_slotTime _ _ _ _

theorem put_frame (st : State) (r : Slot) : Frame st (st.put r) :=
  frame_eq (put_timers _ _) (put_root _ _) (put_slotTime _ _)

theorem skipWindow_frame (st : State) (s : UInt64) : Frame st (st.skipWindow s) :=
  frame_eq (skipWindow_timers _ _) (skipWindow_root _ _) (skipWindow_slotTime _ _)

theorem tryRoot_frame (st : State) : Frame st st.tryRoot := by
  refine ⟨?_, tryRoot_root st, tryRoot_slotTime st⟩
  intro t ht
  rcases tryRoot_timers st with h | ⟨_, h2⟩
  · rw [h] at ht; exact ht
  · rw [h2] at ht; exact (List.mem_filter.mp ht).1

theorem wants_root (st : State) (b : Block) : (st.wants b).root = st.root := by
  unfold State.wants; split
  · rfl
  · exact does_root _ _ _ _

theorem wants_frame (st : State) (b : Block) : Frame st (st.wants b) := by
  unfold State.wants; split
  · exact frame_eq rfl rfl rfl
  · exact frame_eq (does_timers _ _ _ _) (does_root _ _ _ _) (does_slotTime _ _ _ _)

theorem hold_frame (st : State) (b p : Block) : Frame st (st.hold b p) := by
  unfold State.hold; dsimp only; split
  · exact frame_eq rfl rfl rfl
  · exact put_frame _ _

theorem stall_frame (st : State) (f : UInt64) : Frame st (st.stall f) := by
  unfold State.stall; split <;> exact frame_eq rfl rfl rfl

theorem notarFallback_frame (st : State) (b : Block) : Frame st (st.notarFallback b) := by
  unfold State.notarFallback
  split
  · exact frame_eq rfl rfl rfl
  · dsimp only
    split
    · exact skipWindow_frame _ _
    · exact frame_eq (by rw [does_timers, put_timers, skipWindow_timers]) (by rw [does_root, put_root, skipWindow_root])
        (by rw [does_slotTime, put_slotTime, skipWindow_slotTime])

theorem skipFallbackVote_frame (st : State) (s : UInt64) : Frame st (st.skipFallbackVote s) := by
  unfold State.skipFallbackVote; dsimp only
  split
  · exact skipWindow_frame _ _
  · exact frame_eq (by rw [does_timers, put_timers, skipWindow_timers]) (by rw [does_root, put_root, skipWindow_root])
      (by rw [does_slotTime, put_slotTime, skipWindow_slotTime])

theorem put_ready (st : State) (r : Slot) (x : UInt64) (hr : r.ready = (st.about r.slot).ready) :
    ((st.put r).about x).ready = (st.about x).ready := by
  by_cases hx : x = r.slot
  · rw [hx, put_about_same]; exact hr
  · rw [put_about_other _ _ _ hx]

theorem tryFinal_ready (st : State) (b : Block) (x : UInt64) : ((st.tryFinal b).about x).ready = (st.about x).ready := by
  unfold State.tryFinal; dsimp only; split
  · rfl
  · rw [does_about]
    exact put_ready _ _ _ (by show (st.about b.slot).ready = (st.about (st.about b.slot).slot).ready; rw [about_slot])

theorem tryNotarize_ready (st : State) (b p : Block) (x : UInt64) :
    ((st.tryNotarize b p).1.about x).ready = (st.about x).ready := by
  unfold State.tryNotarize
  simp only [Id.run]
  split
  · rfl
  · split
    · split
      · rfl
      · refine (tryFinal_ready _ b x).trans ?_
        rw [does_about]
        exact put_ready _ _ _ (by show (st.about b.slot).ready = (st.about (st.about b.slot).slot).ready; rw [about_slot])
    · split
      · rfl
      · refine (tryFinal_ready _ b x).trans ?_
        rw [does_about]
        exact put_ready _ _ _ (by show (st.about b.slot).ready = (st.about (st.about b.slot).slot).ready; rw [about_slot])

theorem tryWaiting_ready (st : State) (x : UInt64) : ((st.tryWaiting).about x).ready = (st.about x).ready := by
  unfold State.tryWaiting
  simp only [Id.run]
  rw [← Array.forIn_toList]
  apply forIn_keeps (fun s : State => (s.about x).ready = (st.about x).ready)
  · intro r b hb
    refine ⟨_, rfl, ?_⟩
    rw [← Array.forIn_toList]
    apply forIn_keeps (fun s : State => (s.about x).ready = (st.about x).ready)
    · intro h c hc
      exact ⟨_, rfl, by rw [tryNotarize_ready]; exact hc⟩
    · exact hb
  · rfl

theorem mem_ite_push {c : Prop} [Decidable c] (a : Array Timer) (x t : Timer) (h : t ∈ (if c then a.push x else a).toList) :
    t ∈ a.toList ∨ t = x := by
  split at h
  · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h; exact h
  · exact Or.inl h

/-- The deadlines `arm` adds: of the ready slot and the three after it, at one to four slot times. -/
theorem mem_arm (ts : Array Timer) (slot start T : UInt64) (t : Timer) (ht : t ∈ (arm ts slot start T).toList) :
    t ∈ ts.toList ∨ t = ⟨slot, slot, start + T⟩ ∨ t = ⟨slot, slot + 1, start + 2 * T⟩ ∨
      t = ⟨slot, slot + 2, start + 3 * T⟩ ∨ t = ⟨slot, slot + 3, start + 4 * T⟩ := by
  unfold arm at ht; dsimp only at ht
  rcases mem_ite_push _ _ _ ht with h3 | h3
  · rcases mem_ite_push _ _ _ h3 with h2 | h2
    · rcases mem_ite_push _ _ _ h2 with h1 | h1
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h1
        rcases h1 with h0 | h0
        · exact Or.inl h0
        · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))

/-! ## The wait: at least 400 ms -/

/-- The wait in units of 2⁻⁴⁰ ms only grows, from 400 ms, and stays below 9 × 2⁶⁰ (so nothing overflows). -/
theorem grow_loop (l : List Nat) (w : UInt64) (h1 : 439804651110400 ≤ w.toNat)
    (h2 : w.toNat < 10376293541461622784) :
    439804651110400 ≤ (forIn (m := Id) l w (fun _ s =>
        pure (ForInStep.yield (if s > 0x7000000000000000 then s else s + s / 20)))).toNat ∧
      (forIn (m := Id) l w (fun _ s =>
        pure (ForInStep.yield (if s > 0x7000000000000000 then s else s + s / 20)))).toNat
        < 10376293541461622784 := by
  induction l generalizing w with
  | nil => exact ⟨h1, h2⟩
  | cons x rest ih =>
    rw [List.forIn_cons]
    show 439804651110400 ≤ (forIn (m := Id) rest (if w > 0x7000000000000000 then w else w + w / 20)
        (fun _ s => pure (ForInStep.yield (if s > 0x7000000000000000 then s else s + s / 20)))).toNat ∧
      (forIn (m := Id) rest (if w > 0x7000000000000000 then w else w + w / 20)
        (fun _ s => pure (ForInStep.yield (if s > 0x7000000000000000 then s else s + s / 20)))).toNat
        < 10376293541461622784
    by_cases hb : w > 0x7000000000000000
    · simp only [hb, ↓reduceIte]
      exact ih w h1 h2
    · simp only [hb, ↓reduceIte]
      have hle : w.toNat ≤ 8070450532247928832 := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hb)
      have e : (w + w / 20).toNat = w.toNat + w.toNat / 20 := by
        rw [UInt64.toNat_add, UInt64.toNat_div]
        show (w.toNat + w.toNat / 20) % 18446744073709551616 = w.toNat + w.toNat / 20
        exact Nat.mod_eq_of_lt (by omega)
      apply ih
      · rw [e]; omega
      · rw [e]; omega

/-- Rounded up to the millisecond, a wait of at least 400 ms is at least 400 ms. -/
theorem round_ge (w : UInt64) (h1 : 439804651110400 ≤ w.toNat) (h2 : w.toNat < 10376293541461622784) :
    400 ≤ ((w + 0xFFFFFFFFFF) >>> 40).toNat := by
  have e : (w + 0xFFFFFFFFFF).toNat = w.toNat + 1099511627775 := by
    rw [UInt64.toNat_add]
    show (w.toNat + 1099511627775) % 18446744073709551616 = w.toNat + 1099511627775
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_shiftRight, e]
  show 400 ≤ (w.toNat + 1099511627775) >>> (40 % 64)
  rw [Nat.shiftRight_eq_div_pow]
  show 400 ≤ (w.toNat + 1099511627775) / 1099511627776
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)

theorem cap_ge (w : UInt64) (h : 400 ≤ w.toNat) : 400 ≤ (if w > 3600000 then 3600000 else w).toNat := by
  split
  · decide
  · exact h

theorem grown_bounds (n : UInt64) :
    439804651110400 ≤ (grown n).toNat ∧ (grown n).toNat < 10376293541461622784 := by
  unfold grown
  simp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact grow_loop _ 439804651110400 (by decide) (by decide)

theorem grown_zero : grown 0 = 439804651110400 := by
  unfold grown
  simp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

theorem roundUp_ge (w : UInt64) (h1 : 439804651110400 ≤ w.toNat) (h2 : w.toNat < 10376293541461622784) :
    400 ≤ (roundUp w).toNat := by
  unfold roundUp
  exact cap_ge _ (round_ge w h1 h2)

/-- `Voter` waits at least 400 ms past a window's readiness, besides the slot times. -/
theorem delay_ge (st : State) (slot : UInt64) : 400 ≤ (st.delay slot).toNat := by
  unfold State.delay
  exact roundUp_ge _ (grown_bounds _).1 (grown_bounds _).2

/-- And exactly 400 ms unless a stall was noted before the slot. -/
theorem delay_calm (st : State) (slot : UInt64) (h : ¬ (st.stalled = true ∧ st.standstill < slot)) :
    st.delay slot = 400 := by
  unfold State.delay
  have : (st.stalled && decide (slot > st.standstill)) = false := by
    cases hs : st.stalled <;> simp_all
  simp only [this, Bool.false_eq_true, ↓reduceIte]
  show roundUp (grown 0) = 400
  rw [grown_zero]
  decide

/-! ## Justified events -/

/-- A run of the model's events, each satisfying `J` in the state it is applied to. -/
inductive Follows (P : Alpenglow.Params) (J : MState → Alpenglow.Event Block → Prop) :
    MState → List (Alpenglow.Event Block) → Prop
  | nil (m : MState) : Follows P J m []
  | cons (m : MState) (e : Alpenglow.Event Block) (es : List (Alpenglow.Event Block)) :
      J m e → Follows P J (Alpenglow.step P m e) es → Follows P J m (e :: es)

theorem Follows.append {P : Alpenglow.Params} {J : MState → Alpenglow.Event Block → Prop} {m : MState}
    {a b : List (Alpenglow.Event Block)} (ha : Follows P J m a) (hb : Follows P J (Alpenglow.run P m a) b) :
    Follows P J m (a ++ b) := by
  induction ha with
  | nil m => exact hb
  | cons m e es he _ ih => exact .cons m e (es ++ b) he (ih hb)

theorem Follows.one {P : Alpenglow.Params} {J : MState → Alpenglow.Event Block → Prop} {m : MState}
    {e : Alpenglow.Event Block} (h : J m e) : Follows P J m [e] := .cons m e [] h (.nil _)

theorem Follows.mono {P : Alpenglow.Params} {J J' : MState → Alpenglow.Event Block → Prop} {m : MState}
    {evs : List (Alpenglow.Event Block)} (h : Follows P J m evs) (hJ : ∀ m e, J m e → J' m e) : Follows P J' m evs := by
  induction h with
  | nil m => exact .nil m
  | cons m e es he _ ih => exact .cons m e es (hJ m e he) ih

/-- What the Pool, Blokstor and the clock report, on what `Voter` was told (`sn`), at the time `clock` of
the event it handles, given the model's state `m` (see the top of this file); and, if `ok` (a timed run),
that a `Timeout` of a window found ready at its first slot is due in the model by `Voter`'s deadline. -/
def Just (ok : Prop) (r0 : Block) (sn : Seen) (clock : Option UInt64) (m : MState) : Alpenglow.Event Block → Prop
  | .block B => B.slot = B.hash.slot.toNat ∧ (⟨B.hash, B.parent⟩ : Held) ∈ sn.held
  | .blockNotarized s h => s = h.slot.toNat ∧ (9, h.slot, h.id) ∈ sn.certs
  | .parentReady s h n => s % 4 = 0 ∧ (∃ now, clock = some now ∧ n = now.toNat) ∧
      ∃ x : UInt64, x.toNat = s ∧ ReadyAt r0 sn x h
  | .timeout k => ∃ now, clock = some now ∧ ∃ t, Deadline r0 sn t ∧ t.slot.toNat = k ∧ t.at_ ≤ now ∧
      (ok → t.ready.toNat % 4 = 0 → ∃ T, (k, T) ∈ m.timeouts ∧ T ≤ t.at_.toNat)
  | .safeToNotar s h => s = h.slot.toNat ∧ (∃ rep ∈ sn.reports, rep.slot = h.slot ∧ notarStake rep h.id) ∧
      (opens h.slot ∨ ∃ p, (⟨h, p⟩ : Held) ∈ sn.held ∧ ParentOk r0 sn p) ∧
      (m.slots s).voted = true ∧ h ∉ (m.slots s).votedNotar
  | .safeToSkip s => (∃ rep ∈ sn.reports, rep.slot.toNat = s ∧ skipStake rep) ∧ ∃ h, h ∈ (m.slots s).votedNotar

section
variable {ok : Prop} {r0 : Block} {sn : Seen} {clock : Option UInt64} {m : MState}

theorem just_block {s : Nat} {b p : Block} (h1 : s = b.slot.toNat) (h2 : (⟨b, p⟩ : Held) ∈ sn.held) :
    Just ok r0 sn clock m (.block ⟨s, b, p⟩) := by
  simp only [Just]; exact ⟨h1, h2⟩

theorem just_notarized {s : Nat} {h : Block} (h1 : s = h.slot.toNat) (h2 : (9, h.slot, h.id) ∈ sn.certs) :
    Just ok r0 sn clock m (.blockNotarized s h) := by
  simp only [Just]; exact ⟨h1, h2⟩

theorem just_ready {s : Nat} {p : Block} {n : Nat} {now x : UInt64} (h0 : s % 4 = 0) (hc : clock = some now)
    (hn : n = now.toNat) (hx : x.toNat = s) (hr : ReadyAt r0 sn x p) : Just ok r0 sn clock m (.parentReady s p n) := by
  simp only [Just]; exact ⟨h0, ⟨now, hc, hn⟩, x, hx, hr⟩

theorem just_timeout {k : Nat} {now : UInt64} {t : Timer} (hc : clock = some now) (hd : Deadline r0 sn t)
    (hk : t.slot.toNat = k) (ha : t.at_ ≤ now)
    (hT : ok → t.ready.toNat % 4 = 0 → ∃ T, (k, T) ∈ m.timeouts ∧ T ≤ t.at_.toNat) :
    Just ok r0 sn clock m (.timeout k) := by
  simp only [Just]; exact ⟨now, hc, t, hd, hk, ha, hT⟩

theorem just_mono {ok' : Prop} (h : ok' → ok) {e : Alpenglow.Event Block} (hj : Just ok r0 sn clock m e) :
    Just ok' r0 sn clock m e := by
  cases e with
  | timeout k =>
    simp only [Just] at hj ⊢
    obtain ⟨now, hc, t, hd, hk, ha, ht⟩ := hj
    exact ⟨now, hc, t, hd, hk, ha, fun ho => ht (h ho)⟩
  | _ => exact hj

theorem just_safeToNotar {s : Nat} {h : Block} (h1 : s = h.slot.toNat)
    (h2 : ∃ rep ∈ sn.reports, rep.slot = h.slot ∧ notarStake rep h.id)
    (h3 : opens h.slot ∨ ∃ p, (⟨h, p⟩ : Held) ∈ sn.held ∧ ParentOk r0 sn p)
    (h4 : (m.slots s).voted = true) (h5 : h ∉ (m.slots s).votedNotar) : Just ok r0 sn clock m (.safeToNotar s h) := by
  simp only [Just]; exact ⟨h1, h2, h3, h4, h5⟩

theorem just_safeToSkip {s : Nat} (h1 : ∃ rep ∈ sn.reports, rep.slot.toNat = s ∧ skipStake rep)
    (h2 : ∃ h, h ∈ (m.slots s).votedNotar) : Just ok r0 sn clock m (.safeToSkip s) := by
  simp only [Just]; exact ⟨h1, h2⟩

end

/-! ## Steps the model follows with justified events -/

/-- What is fixed while `Voter` handles one event: the model's parameters, the block it started from, what
it was told, the event (for `Good`) and its time. -/
structure Cx where
  P : Alpenglow.Params
  r0 : Block
  sn : Seen
  c : Ctx
  clock : Option UInt64
  /-- `Voter`'s slot time -/
  T : UInt64
  /-- the latest time told -/
  latest : Nat
  /-- whether the run is timed (`Timed`) -/
  ok : Prop

/-- In the model, the timeouts of every window with a parent ready, each scheduled at a time no later
than `c` (Definition 17). -/
def Sched (P : Alpenglow.Params) (c : Nat) (m : MState) : Prop :=
  ∀ x, (m.slots x).parentReady ≠ [] → ∀ i ∈ P.windowSlots x,
    ∃ n ≤ c, (i, n + P.timeout + (i - x + 1) * P.block) ∈ m.timeouts

/-- Each deadline `Voter` holds, of a slot after the root not voted in, set for a window found ready at its
first slot: the model has `Timeout` of the slot scheduled no later. -/
def Due (st : State) (m : MState) : Prop :=
  ∀ t ∈ st.timers.toList, t.ready.toNat % 4 = 0 → st.root < t.slot → (m.slots t.slot.toNat).voted = false →
    ∃ T, (t.slot.toNat, T) ∈ m.timeouts ∧ T ≤ t.at_.toNat

/-- The event of a timed run: the model's delays at most `Voter`'s, the event's time the latest told, and
an hour and four slot times from the end of `UInt64`. -/
def CxOk (X : Cx) : Prop :=
  X.P.timeout ≤ 400 ∧ X.P.block ≤ X.T.toNat ∧ X.latest + 3600000 + 4 * X.T.toNat < 18446744073709551616 ∧
    ∀ now, X.clock = some now → now.toNat = X.latest

/-- What a timed run keeps of the deadlines. -/
def TI (X : Cx) (st : State) (m : MState) : Prop :=
  X.ok → CxOk X ∧ st.slotTime = X.T ∧ Sched X.P X.latest m ∧ Due st m

theorem sched_step {P : Alpenglow.Params} {c : Nat} {m : MState} (hs : Sched P c m) (e : Alpenglow.Event Block)
    (he : ∀ s h n, e = .parentReady s h n → n ≤ c) : Sched P c (Alpenglow.step P m e) := by
  obtain ⟨l, hl⟩ := (Alpenglow.grows_step P m e).timeouts
  by_cases hr : ∃ s h n, e = .parentReady s h n
  · obtain ⟨s, h, n, rfl⟩ := hr
    obtain ⟨_, r2, _⟩ := Alpenglow.step_ready P m s h n
    intro x hx i hi
    by_cases hxs : x = s
    · subst hxs
      by_cases h0 : (m.slots x).parentReady = []
      · exact ⟨n, he x h n rfl, Alpenglow.first_ready_timeouts P m x h n h0 i hi⟩
      · obtain ⟨n0, hn0, hT⟩ := hs x h0 i hi
        exact ⟨n0, hn0, by rw [hl]; exact List.mem_append_left _ hT⟩
    · rw [r2 x hxs] at hx
      obtain ⟨n0, hn0, hT⟩ := hs x hx i hi
      exact ⟨n0, hn0, by rw [hl]; exact List.mem_append_left _ hT⟩
  · have hsm := Alpenglow.same_step P m e (fun s h n h' => hr ⟨s, h, n, h'⟩)
    intro x hx i hi
    rw [hsm.ready x] at hx
    rw [hsm.timeouts]
    exact hs x hx i hi

theorem sched_follows {P : Alpenglow.Params} {c : Nat} {J : MState → Alpenglow.Event Block → Prop} {m : MState}
    {evs : List (Alpenglow.Event Block)} (hf : Follows P J m evs) (hJ : ∀ m s h n, J m (.parentReady s h n) → n ≤ c) :
    Sched P c m → Sched P c (Alpenglow.run P m evs) := by
  induction hf with
  | nil m => exact id
  | cons m e es he _ ih =>
    intro hs
    exact ih (sched_step hs e (fun s h n hx => by subst hx; exact hJ m s h n he))

theorem due_frame {a b : State} {m m' : MState} (hd : Due a m) (hf : Frame a b) (hg : Alpenglow.Grows m m') :
    Due b m' := by
  intro t ht h4 hlt hv
  have hv0 : (m.slots t.slot.toNat).voted = false := by
    cases h : (m.slots t.slot.toNat).voted
    · rfl
    · rw [(hg.slots _).voted h] at hv; exact absurd hv (by simp)
  have hlt0 : a.root < t.slot := by
    have h1 := UInt64.le_iff_toNat_le.mp hf.2.1
    have h2 := UInt64.lt_iff_toNat_lt.mp hlt
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  obtain ⟨T, hT, hle⟩ := hd t (hf.1 t ht) h4 hlt0 hv0
  obtain ⟨l, hl⟩ := hg.timeouts
  exact ⟨T, by rw [hl]; exact List.mem_append_left _ hT, hle⟩

theorem ti_frame {X : Cx} {a b : State} {m : MState} {evs : List (Alpenglow.Event Block)} (hT : TI X a m)
    (hf : Frame a b) (hfo : Follows X.P (Just X.ok X.r0 X.sn X.clock) m evs) : TI X b (Alpenglow.run X.P m evs) := by
  intro hok
  obtain ⟨hc, hs, hsc, hd⟩ := hT hok
  refine ⟨hc, by rw [hf.2.2]; exact hs, sched_follows hfo (fun _ s h n hj => ?_) hsc,
    due_frame hd hf (Alpenglow.grows_run _ _ _)⟩
  simp only [Just] at hj
  obtain ⟨_, ⟨now, hk, hn⟩, _⟩ := hj
  rw [hn, hc.2.2.2 now hk]
  exact Nat.le_refl _

theorem ti_cx {X Y : Cx} {st : State} {m : MState} (h : TI X st m) (hok : Y.ok → X.ok) (hc : Y.ok → CxOk Y)
    (hP : Y.P = X.P) (hT : Y.T = X.T) (hl : Y.ok → X.latest ≤ Y.latest) : TI Y st m := by
  intro hy
  obtain ⟨_, hs, hsc, hd⟩ := h (hok hy)
  refine ⟨hc hy, by rw [hT]; exact hs, ?_, hd⟩
  intro x hx i hi
  rw [hP] at hi ⊢
  obtain ⟨n, hn, hm⟩ := hsc x hx i hi
  exact ⟨n, Nat.le_trans hn (hl hy), hm⟩

/-- From `a` to `b`, the model can follow with justified events (and, in a timed run, the deadlines keep
in step with the model's timeouts). -/
def Sim (X : Cx) (a b : State) : Prop :=
  ∀ m, Core a m → MInv m → BW m → TI X a m →
    ∃ evs, Core b (Alpenglow.run X.P m evs) ∧ TI X b (Alpenglow.run X.P m evs) ∧
      Follows X.P (Just X.ok X.r0 X.sn X.clock) m evs

/-- From `a` to `b`: Algorithm 1's guards hold (`Good`), and the model follows with justified events. -/
def GS (X : Cx) (a b : State) : Prop := Good X.r0 X.sn X.c a b ∧ Sim X a b

def JStep (X : Cx) (a b : State) : Prop := Inv X.r0 X.sn a → GS X a b

section
variable {X : Cx}

theorem sim_refl {a : State} : Sim X a a := fun m h _ _ ht => ⟨[], h, ht, .nil m⟩

theorem sim_trans (hw : X.P.window = 4) {a b d : State} (h1 : Sim X a b) (h2 : Sim X b d) : Sim X a d := by
  intro m hc hi hb ht
  obtain ⟨e1, c1, t1, f1⟩ := h1 m hc hi hb ht
  obtain ⟨e2, c2, t2, f2⟩ := h2 _ c1 (minv_run X.P hw hi e1) (bw_run X.P hw hb e1) t1
  exact ⟨e1 ++ e2, by rw [run_append]; exact c2, by rw [run_append]; exact t2, f1.append f2⟩

theorem sim_core {a b : State} (hf : Frame a b) (hc : ∀ m, Core a m → MInv m → Core b m) : Sim X a b :=
  fun m h hi _ ht => ⟨[], hc m h hi, ti_frame ht hf (.nil m), .nil m⟩

/-- A step that sets no deadline: the model follows as before, and the deadlines keep. -/
theorem sim_of {a b : State} (hf : Frame a b)
    (h : ∀ m, Core a m → MInv m → BW m →
      ∃ evs, Core b (Alpenglow.run X.P m evs) ∧ Follows X.P (Just X.ok X.r0 X.sn X.clock) m evs) : Sim X a b := by
  intro m hc hi hb ht
  obtain ⟨evs, c, f⟩ := h m hc hi hb
  exact ⟨evs, c, ti_frame ht hf f, f⟩

/-- Setting the deadlines of a window found ready at its first slot, in a timed run: each is no earlier
than the model's timeout of its slot. -/
theorem arm_due (hw : X.P.window = 4) (hcx : CxOk X) {m : MState} (hsc : Sched X.P X.latest m)
    (slot now d : UInt64) (hk : X.clock = some now) (hd : 400 ≤ d.toNat)
    (hpr : (m.slots slot.toNat).parentReady ≠ []) (h4 : slot.toNat % 4 = 0)
    (j : Nat) (hj : j ≤ 3) (sl at_ : UInt64) (hsl : sl.toNat = slot.toNat + j)
    (hat : at_.toNat = now.toNat + d.toNat + (j + 1) * X.T.toNat) :
    ∃ T, (sl.toNat, T) ∈ m.timeouts ∧ T ≤ at_.toNat := by
  obtain ⟨h1, h2, _, h5⟩ := hcx
  have hn := h5 now hk
  have hi : slot.toNat + j ∈ X.P.windowSlots slot.toNat := (mem_window X.P hw _ _).mpr (by omega)
  obtain ⟨n, hn0, hT⟩ := hsc _ hpr _ hi
  have e : slot.toNat + j - slot.toNat + 1 = j + 1 := by omega
  rw [e] at hT
  refine ⟨_, by rw [hsl]; exact hT, ?_⟩
  have hb : (j + 1) * X.P.block ≤ (j + 1) * X.T.toNat := Nat.mul_le_mul_left _ h2
  rw [hat]; omega

theorem gs_refl {a : State} (h : Inv X.r0 X.sn a) : GS X a a := ⟨good_refl h, sim_refl⟩

theorem both (hw : X.P.window = 4) {a b d : State} (h1 : GS X a b) (h2 : JStep X b d) : GS X a d :=
  let g := h2 h1.1.1
  ⟨good_trans h1.1 g.1, sim_trans hw h1.2 g.2⟩

/-! ## What the model does not see -/

theorem core_does_other {st : State} {m : MState} (h : Core st m) (k : UInt8) (s : UInt64) (id : ByteArray)
    (hk : 6 ≤ k) : Core (st.does k s id) m :=
  core_congr h (does_root _ _ _ _) (does_since _ _ _ _) (does_slots _ _ _ _)
    (by rw [does_push _ _ _ _ h.since, conv_push, conv_other ⟨k, s, id⟩ hk]; simp)

theorem core_wants {st : State} {m : MState} (h : Core st m) (b : Block) : Core (st.wants b) m := by
  unfold State.wants; split
  · exact h
  · exact core_does_other h _ _ _ (by decide)

theorem js_wants (st : State) (b : Block) : JStep X st (st.wants b) := fun h =>
  ⟨inv_wants _ _ h, sim_core (wants_frame _ _) (fun _ hc _ => core_wants hc b)⟩

/-- Deadlines set for a window found ready: in a timed run, each no earlier than the model's timeout. -/
theorem js_startTimers (hw : X.P.window = 4) (st : State) (slot now : UInt64) (hp : ∃ p, ReadyAt X.r0 X.sn slot p)
    (ho : Origin X.r0 X.sn slot) (hk : X.clock = some now) (hlt : st.root < slot) (hrd : ∃ q, among (st.about slot).ready q = true) :
    JStep X st (st.startTimers slot now) := fun h => by
  refine ⟨inv_startTimers _ _ _ h hp ho, fun m hc _ _ ht => ⟨[], ?_, ?_, .nil m⟩⟩
  · rw [startTimers_eq]; split
    · exact hc
    · exact core_congr hc rfl rfl rfl rfl
  show TI X (st.startTimers slot now) m
  intro hok
  obtain ⟨hcx, hs, hsc, hd⟩ := ht hok
  refine ⟨hcx, by rw [(startTimers_keeps st slot now).2.1]; exact hs, hsc, ?_⟩
  rw [startTimers_eq]; split
  · exact hd
  intro t ht' h4 hlt' hv
  rcases mem_arm _ _ _ _ t ht' with hold | hnew
  · exact hd t hold h4 hlt' hv
  have hb := hcx.2.2.1
  have hn := hcx.2.2.2 now hk
  have hdl := UInt64.le_iff_toNat_le.mp (delay_le st slot)
  have hdg := delay_ge st slot
  have hT : st.slotTime.toNat = X.T.toNat := by rw [hs]
  have h36 : (3600000 : UInt64).toNat = 3600000 := rfl
  have hready : t.ready = slot := by rcases hnew with rfl | rfl | rfl | rfl <;> rfl
  have h4' : slot.toNat % 4 = 0 := by rw [← hready]; exact h4
  obtain ⟨q, hq⟩ := hrd
  have hpr : (m.slots slot.toNat).parentReady ≠ [] := by
    have := (hc.ready slot hlt h4' q).mpr hq
    intro he; rw [he] at this; exact absurd this (by simp)
  have hsb : slot.toNat < 18446744073709551616 := slot.toNat_lt
  rcases hnew with rfl | rfl | rfl | rfl
  · exact arm_due hw hcx hsc slot now _ hk hdg hpr h4' 0 (by decide) _ _ (by simp)
      (by simp only [UInt64.toNat_add, hT]; omega)
  · exact arm_due hw hcx hsc slot now _ hk hdg hpr h4' 1 (by decide) _ _ (by simp [UInt64.toNat_add]; omega)
      (by simp only [UInt64.toNat_add, UInt64.toNat_mul, hT]; simp; omega)
  · exact arm_due hw hcx hsc slot now _ hk hdg hpr h4' 2 (by decide) _ _ (by simp [UInt64.toNat_add]; omega)
      (by simp only [UInt64.toNat_add, UInt64.toNat_mul, hT]; simp; omega)
  · exact arm_due hw hcx hsc slot now _ hk hdg hpr h4' 3 (by decide) _ _ (by simp [UInt64.toNat_add]; omega)
      (by simp only [UInt64.toNat_add, UInt64.toNat_mul, hT]; simp; omega)

theorem js_highest (st : State) (x : UInt64) : JStep X st { st with highest := x } := fun h =>
  ⟨good_frame _ _ h rfl rfl rfl rfl rfl rfl (fun t ht => h.timers t ht),
    sim_core (frame_eq rfl rfl rfl) (fun _ hc _ => core_congr hc rfl rfl rfl rfl)⟩

theorem js_tryRoot (st : State) : JStep X st st.tryRoot := fun h =>
  ⟨inv_tryRoot _ h, sim_core (tryRoot_frame st) (fun _ hc hi => core_tryRoot hc hi)⟩

theorem js_pushFinal (st : State) (b : Block) (hb : isFinal X.sn b) : JStep X st ({ st with final := st.final.push b } : State) :=
  fun h => ⟨inv_pushFinal _ _ h hb, sim_core (frame_eq rfl rfl rfl) (fun _ hc _ => core_congr hc rfl rfl rfl rfl)⟩

theorem js_hold (st : State) (b p : Block) (hb : (⟨b, p⟩ : Held) ∈ X.sn.held) : JStep X st (st.hold b p) := fun h =>
  ⟨inv_hold _ _ _ h hb, sim_core (hold_frame _ _ _) (fun _ hc _ => by
    unfold State.hold; dsimp only; split
    · exact hc
    · refine core_put_same hc _ b.slot (about_slot _ _) (fun y hy => ?_) rfl rfl rfl rfl rfl rfl (fun _ _ => rfl)
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact held_about hc b.slot y hy
      · exact h.ids _ hb)⟩

theorem js_stall (st : State) (f : UInt64) : JStep X st (st.stall f) := fun h =>
  ⟨inv_stall _ _ h, sim_core (stall_frame _ _) (fun _ hc _ => by
    unfold State.stall; split
    · exact hc
    · exact core_congr hc rfl rfl rfl rfl)⟩

/-! ## Votes to notarize: Blokstor's `Block` -/

theorem js_tryNotarize (hw : X.P.window = 4) (st : State) (b p : Block) (hb : (⟨b, p⟩ : Held) ∈ X.sn.held) :
    JStep X st (st.tryNotarize b p).1 := fun h =>
  ⟨inv_tryNotarize st b p h hb, sim_of (frame_eq (tryNotarize_timers _ _ _) (tryNotarize_root _ _ _)
    (tryNotarize_slotTime _ _ _)) fun m hc hi _ => by
    obtain ⟨evs, he, c⟩ := core_tryNotarize hw hc hi b p (h.ids _ hb)
    refine ⟨evs, c, ?_⟩
    rcases he with rfl | rfl
    · exact .nil m
    · exact Follows.one (just_block rfl hb)⟩

theorem js_tryWaiting (hw : X.P.window = 4) (st0 : State) : JStep X st0 st0.tryWaiting := by
  intro h
  unfold State.tryWaiting
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s => GS X st0 s) _ _ _ ?_ (gs_refl h)
  intro r hr s hs
  show GS X st0 (forIn (m := Id) r.held s _)
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s => GS X st0 s) _ _ _ ?_ hs
  intro hh hm s hs
  exact both hw hs (js_tryNotarize hw _ _ _ ((h.recs r hr).held hh hm))

/-! ## Parents ready: the Pool's `ParentReady` -/

theorem js_parentReady (hw : X.P.window = 4) (st : State) (slot : UInt64) (p : Block) (now : UInt64)
    (hp : st.root < slot → ReadyAt X.r0 X.sn slot p) (ho : st.root < slot → Origin X.r0 X.sn slot)
    (hk : X.clock = some now) : JStep X st (st.parentReady slot p now) := by
  intro h
  unfold State.parentReady
  split
  · exact gs_refl h
  · rename_i hn
    have hlt : st.root < slot := UInt64.not_le.mp hn
    dsimp only
    have s1 : GS X st (if among (st.about slot).ready p then st
        else st.put { st.about slot with ready := (st.about slot).ready.push p }) := by
      split
      · exact gs_refl h
      · refine ⟨?_, sim_of (put_frame _ _) (fun m hc _ _ => ⟨_, core_ready hc slot p now hlt, ?_⟩)⟩
        · have hr := h.about slot
          refine inv_put _ _ h { hr with ready := fun q hq => ?_ }
            (mono_at st slot _ (about_slot _ _) (mono_same rfl rfl rfl rfl rfl))
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
          show ReadyAt X.r0 X.sn (st.about slot).slot q
          rw [about_slot]
          rcases hq with hq | rfl
          · have := hr.ready q hq; rwa [about_slot] at this
          · exact hp hlt
        · split
          · rename_i hm
            exact Follows.one (just_ready hm hk rfl rfl (hp hlt))
          · exact .nil m
    have hr1 : among ((if among (st.about slot).ready p then st
        else st.put { st.about slot with ready := (st.about slot).ready.push p }).about slot).ready p = true := by
      split
      · assumption
      · have e := put_about_at st { st.about slot with ready := (st.about slot).ready.push p } slot (about_slot st slot)
        rw [e, among_iff]; simp
    have hrt : (if among (st.about slot).ready p then st
        else st.put { st.about slot with ready := (st.about slot).ready.push p }).root = st.root := by
      split
      · rfl
      · exact put_root _ _
    have s2 := both hw s1 (js_tryWaiting hw _)
    have s3 := both hw s2 (js_startTimers hw _ slot now ⟨p, hp hlt⟩ (ho hlt) hk
      (by rw [(tryWaiting_keeps _).2, hrt]; exact hlt) ⟨p, by rw [tryWaiting_ready]; exact hr1⟩)
    generalize ((if among (st.about slot).ready p then st
      else st.put { st.about slot with ready := (st.about slot).ready.push p }).tryWaiting).startTimers slot now = s at s3 ⊢
    exact both hw s3 (js_highest _ _)

/-! ## Fallback votes: the Pool's `SafeToNotar` and `SafeToSkip` -/

theorem notarFallback_root (st : State) (b : Block) : (st.notarFallback b).root = st.root := by
  unfold State.notarFallback
  split
  · rfl
  · dsimp only
    split
    · exact skipWindow_root _ _
    · rw [does_root, put_root, skipWindow_root]

theorem trySafe_root (st0 : State) : st0.trySafe.root = st0.root := by
  unfold State.trySafe
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s : State => s.root = st0.root) _ _ _ ?_ rfl
  intro r _ s hs
  show (forIn (m := Id) r.safe s _).root = st0.root
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s : State => s.root = st0.root) _ _ _ ?_ hs
  intro b _ s hs
  split
  · exact (notarFallback_root s b).trans hs
  split
  · rw [← Array.forIn_toList]
    have inner := forIn_mem (fun p : State × Bool => p.1.root = st0.root) r.held.toList (s, false)
      (fun h p => if h.block.same b = true then
          if p.fst.certifiedParent h.parent = true then pure (ForInStep.yield (p.fst.notarFallback b, true))
          else pure (ForInStep.yield (p.fst, true))
        else pure (ForInStep.yield (p.fst, p.snd)))
      (by
        intro hh _ p hp
        split
        · split
          · exact (notarFallback_root p.fst b).trans hp
          · exact hp
        · exact hp) hs
    generalize forIn (m := Id) r.held.toList (s, false) _ = res at inner ⊢
    show (if (!res.snd) = true then pure (ForInStep.yield (res.fst.wants b)) else pure (ForInStep.yield res.fst) : Id _).value.root = st0.root
    split
    · exact (wants_root res.fst b).trans inner
    · exact inner
  · exact hs

theorem withSafe_root (st : State) (slot : UInt64) (safe : Array Block) : (st.withSafe slot safe).root = st.root := by
  unfold State.withSafe; dsimp only; split
  · rw [trySafe_root, put_root]
  · rfl

theorem js_notarFallback (hw : X.P.window = 4) (st : State) (b : Block) (hs : SafeNotar X.sn st.acts.toList b)
    (hp : ¬ opens b.slot → ∃ p, (⟨b, p⟩ : Held) ∈ X.sn.held ∧ ParentOk X.r0 X.sn p) :
    JStep X st (st.notarFallback b) := by
  intro h
  refine ⟨inv_notarFallback st b h hs hp, sim_of (notarFallback_frame st b) ?_⟩
  intro m hc hi hb
  unfold State.notarFallback
  split
  · exact ⟨[], hc, .nil m⟩
  rename_i hroot
  have hlt : st.root < b.slot := UInt64.not_le.mp hroot
  dsimp only
  have hJ : Just X.ok X.r0 X.sn X.clock m (.safeToNotar b.slot.toNat b) := by
    refine just_safeToNotar rfl hs.1 ?_ ?_ ?_
    · by_cases ho : opens b.slot
      · exact Or.inl ho
      · exact Or.inr (hp ho)
    · obtain ⟨v, hv, hvs, hk⟩ := hs.2.1
      rw [hc.voted b.slot hlt]
      exact (h.unmarked hlt hv hvs).any hk
    · intro hin
      obtain ⟨hsz, heq⟩ := (hc.notar b.slot (UInt64.le_of_lt hlt) b).mp hin
      apply hs.2.2
      have hv := (h.about b.slot).voted hsz
      rw [about_slot] at hv
      have hid : b.id = (st.about b.slot).voted := congrArg Block.id heq
      rw [hid]; exact hv
  have c1 := core_trySkip hw hc b.slot hlt
  have hlt1 : (st.skipWindow b.slot).root < b.slot := by rw [skipWindow_root]; exact hlt
  split
  · rename_i hcond
    by_cases hov : ((st.skipWindow b.slot).about b.slot).over = true
    · -- the slot's final vote was cast: the model skips the window and casts nothing
      refine ⟨[.safeToNotar b.slot.toNat b], ?_, Follows.one hJ⟩
      have e : Alpenglow.run X.P m [.safeToNotar b.slot.toNat b] = Alpenglow.trySkipWindow X.P m b.slot.toNat := by
        show Alpenglow.step X.P m (.safeToNotar b.slot.toNat b) = _
        simp only [Alpenglow.step]
        rw [ite_f (by rw [c1.over b.slot hlt1, hov]; simp)]
      rw [e]; exact c1
    · -- a fallback vote for `b` was cast before: its window was skipped then
      have hany := skipWindow_self st b.slot hlt
      have hhas : has ((st.skipWindow b.slot).about b.slot).fallbacks b.id = true := by
        cases e : has ((st.skipWindow b.slot).about b.slot).fallbacks b.id
        · simp [hov, hany, e] at hcond
        · rfl
      rw [(skipWindow_about_fb st b.slot b.slot).1] at hhas
      have hbad : (st.about b.slot).bad = true := by
        have := size_of_has hhas; simp [Slot.bad, this]
      rw [window_noop hc hb b.slot hlt hbad]
      exact ⟨[], hc, .nil m⟩
  · rename_i hn
    refine ⟨[.safeToNotar b.slot.toNat b], ?_, Follows.one hJ⟩
    rw [← run_safeToNotar_idem X.P hw m b.slot.toNat b]
    exact core_nfCast hw c1 b hlt1 (skipWindow_all st b.slot) hn

theorem js_skipFallbackVote (hw : X.P.window = 4) (st : State) (s : UInt64) (hs : SafeSkip X.sn st.acts.toList s)
    (hlt : st.root < s) : JStep X st (st.skipFallbackVote s) := by
  intro h
  refine ⟨inv_skipFallbackVote st s h hs, sim_of (skipFallbackVote_frame st s) ?_⟩
  intro m hc hi hb
  unfold State.skipFallbackVote; dsimp only
  have hJ : Just X.ok X.r0 X.sn X.clock m (.safeToSkip s.toNat) := by
    obtain ⟨⟨rep, hr, hrs, hst⟩, id, hid⟩ := hs
    have mk := (h.unmarked hlt hid rfl).voted rfl
    refine just_safeToSkip ⟨rep, hr, by rw [hrs], hst⟩ ⟨⟨s, id⟩, ?_⟩
    exact (hc.notar s (UInt64.le_of_lt hlt) _).mpr ⟨by rw [mk.1]; exact mk.2, by rw [mk.1]⟩
  have c1 := core_trySkip hw hc s hlt
  have hlt1 : (st.skipWindow s).root < s := by rw [skipWindow_root]; exact hlt
  split
  · rename_i hcond
    by_cases hov : ((st.skipWindow s).about s).over = true
    · refine ⟨[.safeToSkip s.toNat], ?_, Follows.one hJ⟩
      have e : Alpenglow.run X.P m [.safeToSkip s.toNat] = Alpenglow.trySkipWindow X.P m s.toNat := by
        show Alpenglow.step X.P m (.safeToSkip s.toNat) = _
        simp only [Alpenglow.step]
        rw [ite_f (by rw [c1.over s hlt1, hov]; simp)]
      rw [e]; exact c1
    · have hany := skipWindow_self st s hlt
      have hsf : ((st.skipWindow s).about s).skipFallback = true := by
        cases e : ((st.skipWindow s).about s).skipFallback
        · simp [hov, hany, e, UInt64.not_le.mpr hlt1] at hcond
        · rfl
      rw [(skipWindow_about_fb st s s).2] at hsf
      have hbad : (st.about s).bad = true := by simp [Slot.bad, hsf]
      rw [window_noop hc hb s hlt hbad]
      exact ⟨[], hc, .nil m⟩
  · rename_i hn
    refine ⟨[.safeToSkip s.toNat], ?_, Follows.one hJ⟩
    rw [← run_safeToSkip_idem X.P hw m s.toNat]
    exact core_sfCast hw c1 s (skipWindow_all st s) hn

theorem js_trySafe (hw : X.P.window = 4) (st0 : State) : JStep X st0 st0.trySafe := by
  intro h
  unfold State.trySafe
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s => GS X st0 s) _ _ _ ?_ (gs_refl h)
  intro r hr s hs
  show GS X st0 (forIn (m := Id) r.safe s _)
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s => GS X st0 s) _ _ _ ?_ hs
  intro b hb s hs
  have hrec := h.recs r hr
  have hsafe0 := (hrec.safe b hb).2
  split
  · rename_i hop
    exact both hw hs (js_notarFallback hw _ _ (safeNotar_grow hsafe0 (good_grows hs.1))
      (fun hn => absurd (opens_of hop) hn))
  split
  · rw [← Array.forIn_toList]
    have inner := forIn_mem (fun p : State × Bool => GS X st0 p.1) r.held.toList (s, false)
      (fun h p => if h.block.same b = true then
          if p.fst.certifiedParent h.parent = true then pure (ForInStep.yield (p.fst.notarFallback b, true))
          else pure (ForInStep.yield (p.fst, true))
        else pure (ForInStep.yield (p.fst, p.snd)))
      (by
        intro hh hm p hp
        split
        · rename_i hsame
          split
          · rename_i hcp
            have e := same_eq hsame
            have hheld : (⟨b, hh.parent⟩ : Held) ∈ X.sn.held := by rw [← e]; exact hrec.held hh hm
            exact both hw hp (js_notarFallback hw _ _ (safeNotar_grow hsafe0 (good_grows hp.1))
              (fun _ => ⟨hh.parent, hheld, parentOk_of _ hp.1.1 _ hcp⟩))
          · exact hp
        · exact hp) hs
    generalize forIn (m := Id) r.held.toList (s, false) _ = res at inner ⊢
    show GS X st0 (if (!res.snd) = true then pure (ForInStep.yield (res.fst.wants b)) else pure (ForInStep.yield res.fst) : Id _).value
    split
    · exact both hw inner (js_wants _ _)
    · exact inner
  · exact hs

theorem js_withSafe (hw : X.P.window = 4) (st : State) (slot : UInt64) (safe : Array Block)
    (hs : ∀ b ∈ safe.toList, b.slot = slot ∧ SafeNotar X.sn st.acts.toList b) : JStep X st (st.withSafe slot safe) := by
  intro h
  unfold State.withSafe; dsimp only; split
  · have hr := h.about slot
    have hsx : ∀ b ∈ safe.toList, b.slot = (st.about slot).slot ∧ SafeNotar X.sn st.acts.toList b := by
      intro b hb; rw [about_slot]; exact hs b hb
    have g := inv_put (c := X.c) st { st.about slot with safe := safe } h { hr with safe := hsx }
      (mono_at st slot _ (about_slot _ _) (mono_same rfl rfl rfl rfl rfl))
    have s1 : GS X st (st.put { st.about slot with safe := safe }) := ⟨g, sim_core (put_frame _ _) (fun _ hc _ =>
      core_put_same hc _ slot (about_slot _ _) (held_about hc slot) rfl rfl rfl rfl rfl rfl (fun _ _ => rfl))⟩
    exact both hw s1 (js_trySafe hw _)
  · exact gs_refl h

theorem js_weigh (hw : X.P.window = 4) (st : State) (slot : UInt64) (notar : Array (ByteArray × UInt64))
    (skip total : UInt64) (hrep : (⟨slot, notar.toList, skip, total⟩ : Report) ∈ X.sn.reports) :
    JStep X st (st.weigh slot notar skip total) := by
  intro h
  unfold State.weigh; dsimp only; split
  · exact gs_refl h
  · rename_i hn
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq, not_or] at hn
    obtain ⟨⟨⟨hle, hany⟩, hT0⟩, hTmax⟩ := hn
    have hlt : st.root < slot := UInt64.not_le.mp hle
    have hany' : (st.about slot).any = true := by simpa using hany
    have hT : total.toNat < 1152921504606846976 := by
      have := UInt64.not_lt.mp hTmax; rw [UInt64.le_iff_toNat_le] at this; simp at this; omega
    obtain ⟨_, _, hnew⟩ := sb_loop (st.about slot) slot skip total hT notar.toList (0, 0, (st.about slot).safe) (by simp)
    rw [← safeBlocks_eq] at hnew
    have hvoted := h.voted_of slot hany'
    have hsafe : ∀ b ∈ (safeBlocks (st.about slot) slot notar skip total).2.2.toList, b.slot = slot ∧ SafeNotar X.sn st.acts.toList b := by
      intro b hb
      rcases hnew b hb with hold | ⟨x, hx, rfl, hv, hst⟩
      · have := (h.about slot).safe b hold; rwa [about_slot] at this
      · refine ⟨rfl, ⟨_, hrep, rfl, hT0, x, hx, rfl, hst⟩, hvoted, fun hin => ?_⟩
        have := ((h.unmarked hlt hin rfl).voted rfl).1
        exact hv this
    split
    · rename_i hsp
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hsp
      have g := js_withSafe hw st slot _ hsafe h
      have hss : SafeSkip X.sn st.acts.toList slot := by
        refine ⟨⟨_, hrep, rfl, skipStake_of slot notar skip total _ hT hT0 hsp.2⟩, (st.about slot).voted, ?_⟩
        have := (h.about slot).voted hsp.1
        rwa [about_slot] at this
      exact both hw g (js_skipFallbackVote hw _ _ (safeSkip_grow hss (good_grows g.1))
        (by rw [withSafe_root]; exact hlt))
    · exact js_withSafe hw _ _ _ hsafe h

/-! ## Finality -/

theorem js_armFinal (hw : X.P.window = 4) (st0 : State) (b : Block) (now : UInt64) (hb : isFinal X.sn b)
    (hk : X.clock = some now) : JStep X st0 (st0.armFinal b now) := by
  intro h
  unfold State.armFinal
  simp only [Id.run]
  split
  · rw [← Array.forIn_toList]
    refine forIn_mem (fun s => GS X st0 s) _ _ _ ?_ (gs_refl h)
    intro hh hm s hs
    split
    · rename_i hsame
      have e := same_eq hsame
      have hheld : (⟨b, hh.parent⟩ : Held) ∈ X.sn.held := by
        rw [← e]; exact (h.about b.slot).held hh hm
      exact both hw hs (js_parentReady hw _ _ _ _ (fun _ => Or.inr
        ⟨b, hb, hheld, UInt64.le_refl _, fun x h1 h2 => absurd h2 (UInt64.not_lt.mpr h1)⟩)
        (fun _ => Or.inr (Or.inl ⟨b, _, hb, hheld, rfl⟩)) hk)
    · exact hs
  · exact gs_refl h

theorem js_settle (hw : X.P.window = 4) (st0 : State) (b : Block) (now : UInt64) (hk : X.clock = some now) :
    JStep X st0 (st0.settle b now) := by
  intro h
  unfold State.settle
  dsimp only
  have g := js_tryRoot st0 h
  split
  · rename_i hm
    exact both hw g (js_armFinal hw _ _ _ (final_of_among _ _ g.1.1 hm) hk)
  · exact g

theorem js_finalized (hw : X.P.window = 4) (st0 : State) (b : Block) (now : UInt64) (hb : isFinal X.sn b)
    (hk : X.clock = some now) : JStep X st0 (st0.finalized b now) := by
  intro h
  unfold State.finalized
  dsimp only
  have h0 : GS X st0 (if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0) := by
    split
    · exact ⟨good_frame _ _ h rfl rfl rfl rfl rfl rfl (fun t ht => h.timers t ht),
        sim_core (frame_eq rfl rfl rfl) (fun _ hc _ => core_congr hc rfl rfl rfl rfl)⟩
    · exact gs_refl h
  generalize (if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0) = st at h0 ⊢
  split
  · exact h0
  · split
    · exact both hw h0 (js_settle hw _ _ _ hk)
    · exact both hw (both hw (both hw h0 (js_pushFinal st b hb)) (js_wants _ b)) (js_settle hw _ _ _ hk)

/-! ## Certificates: the Pool's `BlockNotarized` -/

theorem js_spread (hw : X.P.window = 4) (st0 : State) (from_ : UInt64) (parents : Array Block) (now : UInt64)
    (hp : ∀ q ∈ parents.toList, ReadyAt X.r0 X.sn from_ q ∨ from_ = 0) (hk : X.clock = some now) :
    JStep X st0 (st0.spread from_ parents now) := by
  intro h
  rw [spread_flat]
  refine (forIn_value (fun p : State × UInt64 => GS X st0 p.1 ∧ ∀ q ∈ parents.toList, ReadyAt X.r0 X.sn p.2 q ∨ p.2 = 0)
    _ (st0, from_) _ ?_ ⟨gs_refl h, hp⟩).1
  intro _ p hp
  dsimp only [spreadStep]
  rw [← Array.forIn_toList]
  have inner := forIn_mem (fun s => GS X st0 s) parents.toList p.1
    (fun q s => if (!among (s.about p.2).ready q) = true then
        pure (ForInStep.yield (if (p.2 % 4 == 0) = true then s.parentReady p.2 q now
          else s.put { s.about p.2 with ready := (s.about p.2).ready.push q }))
      else pure (ForInStep.yield s))
    (by
      intro q hq s hs
      split
      · show GS X st0 (if (p.2 % 4 == 0) = true then s.parentReady p.2 q now
          else s.put { s.about p.2 with ready := (s.about p.2).ready.push q })
        split
        · rename_i h4
          refine both hw hs (js_parentReady hw _ _ _ _ (fun hlt => ?_) (fun _ => Or.inl (by simpa using h4)) hk)
          rcases hp.2 q hq with hr | hz
          · exact hr
          · rw [hz] at hlt; exact absurd hlt (by simp [UInt64.lt_iff_toNat_lt])
        · rename_i h4
          have hr := hs.1.1.about p.2
          refine both hw hs (fun hi => ⟨inv_put _ _ hi { (hi.about p.2) with ready := fun x hx => ?_ }
            (mono_at s p.2 _ (about_slot _ _) (mono_same rfl rfl rfl rfl rfl)),
            sim_core (put_frame _ _) (fun _ hc _ => core_put_same hc _ p.2 (about_slot _ _) (held_about hc _)
              rfl rfl rfl rfl rfl rfl (fun _ hm => ?_))⟩)
          · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
            show ReadyAt X.r0 X.sn (s.about p.2).slot x
            rw [about_slot]
            rcases hx with hx | rfl
            · have := (hi.about p.2).ready x hx; rwa [about_slot] at this
            · rcases hp.2 x hq with hr' | hz
              · exact hr'
              · rw [hz] at h4; exact absurd rfl h4
          · exfalso; apply h4
            have : p.2 % 4 = 0 := UInt64.toNat_inj.mp (by rw [mod4, hm]; rfl)
            simp [this]
      · exact hs) hp.1
  generalize forIn (m := Id) parents.toList p.1 _ = res at inner ⊢
  show (fun p : State × UInt64 => GS X st0 p.1 ∧ ∀ q ∈ parents.toList, ReadyAt X.r0 X.sn p.2 q ∨ p.2 = 0)
    ((if (!(res.about p.2).skipCert) = true then pure (ForInStep.done (res, p.2)) else pure (ForInStep.yield (res, p.2 + 1)) : Id _).value)
  split
  · exact ⟨inner, hp.2⟩
  · rename_i hsc
    have hsk : (res.about p.2).skipCert = true := by simpa using hsc
    have hrec := (inner.1.1.about p.2).skipCert hsk
    rw [about_slot] at hrec
    refine ⟨inner, fun q hq => ?_⟩
    by_cases hz : p.2 + 1 = 0
    · right; exact hz
    · left
      rcases hp.2 q hq with hr | h0
      · exact readyAt_step hr hrec.1 hz
      · exact absurd h0 hrec.2

theorem js_certifiedAbove (hw : X.P.window = 4) (st : State) (b : Block) (now floor : UInt64)
    (hb : isCertified X.sn b) (hk : X.clock = some now) : JStep X st (st.certifiedAbove b now floor) := by
  intro h
  unfold State.certifiedAbove
  dsimp only
  split
  · exact gs_refl h
  · have hr := h.about b.slot
    have hcx : ∀ x ∈ ((st.about b.slot).certified.push b).toList, isCertified X.sn x := by
      intro x hx
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hr.certified x hx
      · exact hb
    have g1 : GS X st (st.put { st.about b.slot with certified := (st.about b.slot).certified.push b }) :=
      ⟨inv_put (c := X.c) st _ h { hr with certified := hcx }
        (mono_at st b.slot _ (about_slot _ _) (mono_same rfl rfl rfl rfl rfl)),
       sim_core (put_frame _ _) (fun _ hc _ => core_put_same hc _ b.slot (about_slot _ _) (held_about hc _) rfl rfl rfl rfl rfl rfl
        (fun _ _ => rfl))⟩
    have g2 := both hw g1 (js_spread hw _ (b.slot + 1) ((Array.emptyWithCapacity 1 : Array Block).push b) now (by
      intro q hq
      simp at hq
      subst hq
      by_cases hz : q.slot + 1 = 0
      · right; exact hz
      · left; left
        exact ⟨Or.inl hb, lt_succ _ hz, fun x h1 h2 =>
          absurd h1 (UInt64.not_lt.mpr (le_of_lt_succ _ _ hz h2))⟩) hk)
    generalize (st.put { st.about b.slot with certified := (st.about b.slot).certified.push b }).spread (b.slot + 1) ((Array.emptyWithCapacity 1 : Array Block).push b) now = s at g2 ⊢
    split
    · exact both hw g2 (js_trySafe hw _)
    · exact g2

theorem js_certifiedBlock (hw : X.P.window = 4) (st : State) (b : Block) (now : UInt64) (hb : isCertified X.sn b)
    (hk : X.clock = some now) : JStep X st (st.certifiedBlock b now) := js_certifiedAbove hw _ _ _ _ hb hk

theorem js_certificate (hw : X.P.window = 4) (st0 : State) (kind : UInt8) (slot : UInt64) (id : ByteArray)
    (now : UInt64) (hc : (kind, slot, id) ∈ X.sn.certs) (hk : X.clock = some now) :
    JStep X st0 (st0.certificate kind slot id now) := by
  intro h
  unfold State.certificate
  simp only [Id.run]
  have hr := h.about slot
  have q1 := hr.ready
  have q3 := hr.notarized
  have q4 := hr.finalCert
  rw [about_slot] at q1 q4
  split
  · exact gs_refl h
  · rename_i hroot
    have hlt : st0.root < slot := UInt64.not_le.mp hroot
    split
    · -- 10
      rename_i hk10
      have hk10 : kind = 10 := by simpa using hk10
      subst hk10
      have hcert : isCertified X.sn ⟨slot, id⟩ := Or.inr (Or.inr hc)
      split
      · exact both hw (js_wants st0 ⟨slot, id⟩ h) (js_certifiedBlock hw _ _ _ hcert hk)
      · exact js_certifiedBlock hw _ _ _ hcert hk h
    · split
      · -- 9
        rename_i _ hk9
        have hk9 : kind = 9 := by simpa using hk9
        subst hk9
        split
        · exact gs_refl h
        · rename_i hnm
          have hnx : ∀ x ∈ ((st0.about slot).notarized.push ⟨slot, id⟩).toList,
              x.slot = (st0.about slot).slot ∧ (9, x.slot, x.id) ∈ X.sn.certs := by
            intro x hx
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
            rw [about_slot]
            rcases hx with hx | rfl
            · have := q3 x hx; rw [about_slot] at this; exact this
            · exact ⟨rfl, hc⟩
          have g1 := inv_put (c := X.c) st0 { st0.about slot with notarized := (st0.about slot).notarized.push ⟨slot, id⟩ } h
            { hr with notarized := hnx }
            (mono_at st0 slot _ (about_slot _ _) (mono_same rfl rfl rfl rfl rfl))
          have g2 := inv_tryFinal (c := X.c) _ ⟨slot, id⟩ g1.1 (by rw [put_root]; exact hlt)
          have s1 : GS X st0 ((st0.put { st0.about slot with notarized := (st0.about slot).notarized.push ⟨slot, id⟩ }).tryFinal ⟨slot, id⟩) :=
            ⟨good_trans g1 g2, sim_of (frame_eq (by rw [tryFinal_timers, put_timers]) (by rw [tryFinal_root, put_root])
              (by rw [tryFinal_slotTime, put_slotTime])) fun m hcm hi _ => ⟨_, core_notarized hcm hi slot id (h.cids _ hc rfl) hlt hnm,
              Follows.one (just_notarized (h := ⟨slot, id⟩) rfl hc)⟩⟩
          have s2 := both hw s1 (js_wants _ ⟨slot, id⟩)
          have s3 := both hw s2 (js_certifiedBlock hw _ ⟨slot, id⟩ now (Or.inr (Or.inl hc)) hk)
          split
          · rename_i hfc
            exact both hw s3 (js_finalized hw _ _ _ (Or.inr ⟨q4 hfc, hc⟩) hk)
          · exact s3
      · split
        · -- 7
          rename_i _ _ hk7
          have hk7 : kind = 7 := by simpa using hk7
          subst hk7
          split
          · exact gs_refl h
          · rw [← Array.forIn_toList]
            have g0 : GS X st0 (st0.put { st0.about slot with finalCert := true }) :=
              ⟨inv_put (c := X.c) st0 _ h
                { hr with finalCert := fun _ => (by show ∃ i, (7, (st0.about slot).slot, i) ∈ X.sn.certs; rw [about_slot]; exact ⟨id, hc⟩) }
                (mono_at st0 slot _ (about_slot _ _) (mono_same rfl rfl rfl rfl rfl)),
               sim_core (put_frame _ _) (fun _ hcm _ => core_put_same hcm _ slot (about_slot _ _) (held_about hcm _) rfl rfl rfl rfl rfl rfl
                (fun _ _ => rfl))⟩
            refine forIn_mem (fun s => GS X st0 s) _ _ _ ?_ g0
            intro x hx s hs
            obtain ⟨e, h9⟩ := q3 x hx
            rw [about_slot] at e
            exact both hw hs (js_finalized hw _ _ _ (Or.inr ⟨⟨id, by rw [e]; exact hc⟩, h9⟩) hk)
        · split
          · -- 8
            rename_i _ _ _ hk8
            have hk8 : kind = 8 := by simpa using hk8
            subst hk8
            have g := js_finalized hw st0 ⟨slot, id⟩ now (Or.inl hc) hk h
            exact both hw g (js_certifiedAbove hw _ _ _ _ (Or.inl hc) hk)
          · split
            · -- 11
              rename_i _ _ _ _ hk11
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hk11
              obtain ⟨⟨hk11, _⟩, hgt⟩ := hk11
              subst hk11
              have hsk : isSkipped X.sn slot := ⟨id, hc⟩
              have hnz : slot ≠ 0 := by
                intro hz; rw [hz] at hgt; exact absurd hgt (by simp [UInt64.lt_iff_toNat_lt])
              have g1 : GS X st0 (st0.put { st0.about slot with skipCert := true }) :=
                ⟨inv_put (c := X.c) st0 _ h
                  { hr with skipCert := fun _ => by show isSkipped X.sn (st0.about slot).slot ∧ (st0.about slot).slot ≠ 0; rw [about_slot]; exact ⟨hsk, hnz⟩ }
                  (mono_at st0 slot _ (about_slot _ _) (mono_same rfl rfl rfl rfl rfl)),
                 sim_core (put_frame _ _) (fun _ hcm _ => core_put_same hcm _ slot (about_slot _ _) (held_about hcm _) rfl rfl rfl rfl rfl rfl
                  (fun _ _ => rfl))⟩
              refine both hw g1 (js_spread hw _ _ _ _ (fun q hq => ?_) hk)
              by_cases hz : slot + 1 = 0
              · right; exact hz
              · left; exact readyAt_step (q1 q hq) hsk hz
            · exact gs_refl h

/-! ## The other events -/

theorem js_notarizeHeld (hw : X.P.window = 4) (st : State) (b p : Block) (hb : (⟨b, p⟩ : Held) ∈ X.sn.held) :
    JStep X st (st.notarizeHeld b p) := by
  intro h
  unfold State.notarizeHeld; dsimp only; split
  · exact both hw (js_tryNotarize hw st b p hb h) (js_tryWaiting hw _)
  · exact js_tryNotarize hw st b p hb h

theorem js_safeAgain (hw : X.P.window = 4) (st : State) : JStep X st st.safeAgain := by
  intro h
  unfold State.safeAgain; split
  · exact js_trySafe hw _ h
  · exact gs_refl h

theorem js_block (hw : X.P.window = 4) (st : State) (b p : Block) (now : UInt64) (hb : (⟨b, p⟩ : Held) ∈ X.sn.held)
    (hk : X.clock = some now) : JStep X st (st.block b p now) := by
  intro h
  unfold State.block; split
  · exact gs_refl h
  · exact both hw (both hw (both hw (js_hold st b p hb h) (js_notarizeHeld hw _ b p hb)) (js_safeAgain hw _))
      (js_settle hw _ b now hk)

/-- What a tick keeps, timer by timer: the root, and the model following, the deadlines held at the start
still due in the model. -/
def TickQ (X : Cx) (st s : State) : Prop :=
  s.root = st.root ∧ ∀ m, Core st m → MInv m → BW m → TI X st m →
    ∃ evs, Core s (Alpenglow.run X.P m evs) ∧ TI X s (Alpenglow.run X.P m evs) ∧
      (X.ok → Due st (Alpenglow.run X.P m evs)) ∧ Follows X.P (Just X.ok X.r0 X.sn X.clock) m evs

/-- A tick: each window skipped is the clock's `Timeout` of the slot whose deadline passed (in a timed run,
due in the model by then). -/
theorem js_tick (hw : X.P.window = 4) (st : State) (now : UInt64) (hk : X.clock = some now)
    (hc : X.c.tick = some now) (ha : X.c.acts0 = st.acts.toList) (htm : X.c.timers0 = st.timers.toList)
    (hr0 : X.c.root0 = st.root) : JStep X st (st.tick now) := by
  intro h
  refine ⟨inv_tick st now h hc ha htm hr0, ?_⟩
  rw [tick_eq]
  have hlater := later_timers now st.timers.toList (Array.emptyWithCapacity st.timers.size)
  rw [Array.forIn_toList] at hlater
  generalize forIn (m := Id) st.timers (Array.emptyWithCapacity st.timers.size) (laterStep now) = later at hlater ⊢
  have hsub : ∀ t ∈ later.toList, t ∈ st.timers.toList := by
    intro t ht; rw [hlater] at ht; simp at ht; simpa using ht.1
  have base : TickQ X st { st with timers := later } := ⟨rfl, fun m hcm _ _ ht =>
    ⟨[], core_congr hcm rfl rfl rfl rfl, ti_frame ht ⟨hsub, UInt64.le_refl _, rfl⟩ (.nil m),
      fun hok => (ht hok).2.2.2, .nil m⟩⟩
  have hQ : TickQ X st (forIn (m := Id) st.timers.toList { st with timers := later } (tickStep now)) := by
    refine forIn_mem (fun s => TickQ X st s) _ _ _ ?_ base
    intro t ht s hs
    show TickQ X st (tickStep now t s).value
    unfold tickStep
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      obtain ⟨⟨hdue, hlt⟩, hna⟩ := hcond
      show TickQ X st (s.skipWindow t.slot)
      refine ⟨by rw [skipWindow_root]; exact hs.1, fun m hcm hi hb ht0 => ?_⟩
      obtain ⟨evs, c1, t1, d1, f1⟩ := hs.2 m hcm hi hb ht0
      have hv : ((Alpenglow.run X.P m evs).slots t.slot.toNat).voted = false := by rw [c1.voted _ hlt]; exact hna
      have hlt0 : st.root < t.slot := by rw [← hs.1]; exact hlt
      have hJ : Just X.ok X.r0 X.sn X.clock (Alpenglow.run X.P m evs) (.timeout t.slot.toNat) :=
        just_timeout hk (h.timers t ht) rfl hdue (fun hok h4 => d1 hok t ht h4 hlt0 hv)
      have e : Alpenglow.run X.P (Alpenglow.run X.P m evs) [.timeout t.slot.toNat] =
          Alpenglow.trySkipWindow X.P (Alpenglow.run X.P m evs) t.slot.toNat := by
        show Alpenglow.step X.P _ (.timeout t.slot.toNat) = _
        simp [Alpenglow.step, hv]
      have c2 : Core (s.skipWindow t.slot) (Alpenglow.run X.P (Alpenglow.run X.P m evs) [.timeout t.slot.toNat]) := by
        rw [e]; exact core_trySkip hw c1 t.slot hlt
      refine ⟨evs ++ [.timeout t.slot.toNat], by rw [run_append]; exact c2,
        by rw [run_append]; exact ti_frame t1 (skipWindow_frame _ _) (Follows.one hJ), fun hok => ?_,
        f1.append (Follows.one hJ)⟩
      rw [run_append]
      exact due_frame (d1 hok) (frame_eq rfl rfl rfl) (Alpenglow.grows_run _ _ _)
    · exact hs
  intro m hcm hi hb ht
  obtain ⟨evs, c, t, _, f⟩ := hQ.2 m hcm hi hb ht
  exact ⟨evs, c, t, f⟩

end

/-! ## Any run of events -/

/-- The time an event of `Voter`'s gives. -/
def clockOf : Event → Option UInt64
  | .block _ _ now => some now
  | .certificate _ _ _ now => some now
  | .tick now => some now
  | _ => none

theorem js_apply {P : Alpenglow.Params} (hw : P.window = 4) (r0 : Block) (sn : Seen) (st : State) (e : Event)
    (T : UInt64) (latest : Nat) (ok : Prop) :
    JStep ⟨P, r0, sn.add e, e.ctx st, clockOf e, T, latest, ok⟩ st (e.apply st) := by
  cases e with
  | block b p now => exact js_block hw _ _ _ _ (by simp [Seen.add]) rfl
  | certificate k s id now => exact js_certificate hw _ _ _ _ _ (by simp [Seen.add]) rfl
  | weigh s notar skip total => exact js_weigh hw _ _ _ _ _ (by simp [Seen.add])
  | stall f => exact js_stall _ _
  | tick now => exact js_tick hw _ _ rfl rfl rfl rfl rfl

/-- The latest time told: `now` at the start, then each event's own (a block's, a certificate's, a tick's). -/
def latestOf (now : Nat) (es : List Event) : Nat :=
  es.foldl (fun c e => match clockOf e with | some t => t.toNat | none => c) now

/-- A timed run: the model's Δtimeout at most 400 ms and Δblock at most `Voter`'s slot time `T`; no event's
time before an earlier one's; every time an hour and four slot times from the end of `UInt64`. -/
def Timed (P : Alpenglow.Params) (T now : UInt64) (es : List Event) : Prop :=
  P.timeout ≤ 400 ∧ P.block ≤ T.toNat ∧ now.toNat + 3600000 + 4 * T.toNat < 18446744073709551616 ∧
    ∀ i (hi : i < es.length), ∀ t, clockOf es[i] = some t →
      latestOf now.toNat (es.take i) ≤ t.toNat ∧ t.toNat + 3600000 + 4 * T.toNat < 18446744073709551616

theorem latest_snoc (n : Nat) (es : List Event) (e : Event) :
    latestOf n (es ++ [e]) = (match clockOf e with | some t => t.toNat | none => latestOf n es) := by
  simp only [latestOf, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem timed_snoc {P : Alpenglow.Params} {T now : UInt64} {es : List Event} {e : Event}
    (h : Timed P T now (es ++ [e])) : Timed P T now es := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun i hi t hc => ?_⟩
  have hi' : i < (es ++ [e]).length := by simp; omega
  have e1 : (es ++ [e])[i] = es[i] := List.getElem_append_left hi
  have e2 : (es ++ [e]).take i = es.take i := List.take_append_of_le_length (by omega)
  have := h.2.2.2 i hi' t (by rw [e1]; exact hc)
  rw [e2] at this; exact this

theorem timed_last {P : Alpenglow.Params} {T now : UInt64} {es : List Event} {e : Event}
    (h : Timed P T now (es ++ [e])) {t : UInt64} (hc : clockOf e = some t) :
    latestOf now.toNat es ≤ t.toNat ∧ t.toNat + 3600000 + 4 * T.toNat < 18446744073709551616 := by
  have := h.2.2.2 es.length (by simp) t (by simpa using hc)
  simpa using this

theorem latest_bound {P : Alpenglow.Params} {T now : UInt64} (es : List Event) :
    Timed P T now es → latestOf now.toNat es + 3600000 + 4 * T.toNat < 18446744073709551616 := by
  refine Voter.Ask.snoc_ind (P := fun es => Timed P T now es →
    latestOf now.toNat es + 3600000 + 4 * T.toNat < 18446744073709551616) ?_ ?_ es
  · intro h; exact h.2.2.1
  · intro es e ih h
    rw [latest_snoc]
    cases hc : clockOf e with
    | none => exact ih (timed_snoc h)
    | some t => exact (timed_last h hc).2

theorem latest_mono {P : Alpenglow.Params} {T now : UInt64} {es : List Event} {e : Event}
    (h : Timed P T now (es ++ [e])) : latestOf now.toNat es ≤ latestOf now.toNat (es ++ [e]) := by
  rw [latest_snoc]
  cases hc : clockOf e with
  | none => exact Nat.le_refl _
  | some t => exact (timed_last h hc).1

/-- What holds after `start` and any events: the model agrees, after events each justified in its turn; and,
in a timed run, the deadlines keep in step with the model's timeouts. -/
theorem runs_justified (P : Alpenglow.Params) (hw : P.window = 4) (root : Block) (T now : UInt64)
    (h1 : 1 ≤ root.slot.toNat) (es : List Event) (hids : ∀ e ∈ es, e.ids) :
    ∃ (ev0 : List (Alpenglow.Event Block)) (evss : List (List (Alpenglow.Event Block))), evss.length = es.length ∧
      Follows P (Just (Timed P T now es) root Seen.none (some now)) (initAt root.slot) ev0 ∧
      (∀ i (hi : i < es.length), Follows P (Just (Timed P T now es) root (seenOf (es.take (i + 1))) (clockOf es[i]))
        (Alpenglow.run P (initAt root.slot) (ev0 ++ (evss.take i).flatten)) (evss.getD i [])) ∧
      Core (run (start root T now) es) (Alpenglow.run P (initAt root.slot) (ev0 ++ evss.flatten)) ∧
      Inv root (seenOf es) (run (start root T now) es) ∧
      (Timed P T now es → (run (start root T now) es).slotTime = T ∧
        Sched P (latestOf now.toNat es) (Alpenglow.run P (initAt root.slot) (ev0 ++ evss.flatten)) ∧
        Due (run (start root T now) es) (Alpenglow.run P (initAt root.slot) (ev0 ++ evss.flatten))) := by
  revert hids
  refine Voter.Ask.snoc_ind (P := fun es => (∀ e ∈ es, e.ids) → ∃ (ev0 : List (Alpenglow.Event Block)) (evss : List (List (Alpenglow.Event Block))), evss.length = es.length ∧
      Follows P (Just (Timed P T now es) root Seen.none (some now)) (initAt root.slot) ev0 ∧
      (∀ i (hi : i < es.length), Follows P (Just (Timed P T now es) root (seenOf (es.take (i + 1))) (clockOf es[i]))
        (Alpenglow.run P (initAt root.slot) (ev0 ++ (evss.take i).flatten)) (evss.getD i [])) ∧
      Core (run (start root T now) es) (Alpenglow.run P (initAt root.slot) (ev0 ++ evss.flatten)) ∧
      Inv root (seenOf es) (run (start root T now) es) ∧
      (Timed P T now es → (run (start root T now) es).slotTime = T ∧
        Sched P (latestOf now.toNat es) (Alpenglow.run P (initAt root.slot) (ev0 ++ evss.flatten)) ∧
        Due (run (start root T now) es) (Alpenglow.run P (initAt root.slot) (ev0 ++ evss.flatten)))) ?_ ?_ es
  · intro _
    let st0 : State := ⟨root.slot, Array.emptyWithCapacity 64, Array.emptyWithCapacity 4, Array.emptyWithCapacity 24,
      0, T, 0, Array.emptyWithCapacity 8, false, 0, root.id⟩
    have h0 : Inv root Seen.none st0 :=
      { ids := (by simp [Seen.none]), cids := (by simp [Seen.none]), since := rfl, recs := (by simp [st0]),
        final := (by simp [st0]), marks := (by simp [st0]), timers := (by simp [st0]), root := Or.inl rfl }
    let X0 : Cx := ⟨P, root, Seen.none, ⟨none, [], [], 0⟩, some now, T, now.toNat, Timed P T now []⟩
    have g := js_parentReady (X := X0) hw st0 (root.slot + 1) root now (start_ready root) (fun _ => Or.inr (Or.inr rfl)) rfl h0
    have t0 : TI X0 st0 (initAt root.slot) := by
      intro hok
      refine ⟨⟨hok.1, hok.2.1, hok.2.2.1, fun n hn => by cases hn; rfl⟩, rfl, ?_, ?_⟩
      · intro x hx
        exfalso; apply hx
        simp only [initAt]; split <;> rfl
      · intro t ht; simp [st0] at ht
    obtain ⟨ev0, c, t1, f⟩ := g.2 _ (core_start root T h1) (minv_initAt root.slot) (bw_initAt root.slot) t0
    refine ⟨ev0, [], rfl, f, fun i hi => absurd hi (by simp), by simp only [List.flatten_nil, List.append_nil]; exact c,
      g.1.1, fun hok => ?_⟩
    obtain ⟨_, hs, hsc, hd⟩ := t1 hok
    simp only [List.flatten_nil, List.append_nil]
    exact ⟨hs, hsc, hd⟩
  · intro es e ih hids
    obtain ⟨ev0, evss, hl, f0, fi, c, hinv, hte⟩ := ih (fun x hx => hids x (by simp [hx]))
    have he := hids e (by simp)
    have h1' : Inv root ((seenOf es).add e) (run (start root T now) es) :=
      inv_seen hinv (le_add _ e) (ids_add _ e hinv.ids he) (cids_add _ e hinv.cids he)
    have g := js_apply hw root (seenOf es) (run (start root T now) es) e T (latestOf now.toNat (es ++ [e]))
      (Timed P T now (es ++ [e])) h1'
    have tI : TI ⟨P, root, (seenOf es).add e, e.ctx (run (start root T now) es), clockOf e, T,
        latestOf now.toNat (es ++ [e]), Timed P T now (es ++ [e])⟩ (run (start root T now) es)
        (Alpenglow.run P (initAt root.slot) (ev0 ++ evss.flatten)) := by
      intro hok
      obtain ⟨hs, hsc, hd⟩ := hte (timed_snoc hok)
      refine ⟨⟨hok.1, hok.2.1, latest_bound _ hok, fun n hn => by dsimp only at hn ⊢; rw [latest_snoc, hn]⟩, hs, ?_, hd⟩
      intro x hx i hi
      obtain ⟨n, hn, hm⟩ := hsc x hx i hi
      exact ⟨n, Nat.le_trans hn (latest_mono hok), hm⟩
    obtain ⟨evs, c', t', f'⟩ := g.2 _ c (minv_run P hw (minv_initAt root.slot) _) (bw_run P hw (bw_initAt root.slot) _) tI
    have hs : seenOf (es ++ [e]) = (seenOf es).add e := Voter.Paper.seenOf_snoc es e
    refine ⟨ev0, evss ++ [evs], by simp [hl], f0.mono (fun _ _ j => just_mono timed_snoc j), fun i hi => ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < es.length
      · have e1 : (es ++ [e]).take (i + 1) = es.take (i + 1) := List.take_append_of_le_length (by omega)
        have e2 : (es ++ [e])[i] = es[i] := List.getElem_append_left hlt
        have e3 : (evss ++ [evs]).take i = evss.take i := List.take_append_of_le_length (by omega)
        have e4 : (evss ++ [evs]).getD i [] = evss.getD i [] := by
          simp [List.getD, List.getElem?_append_left (show i < evss.length by omega)]
        rw [e1, e2, e3, e4]; exact (fi i hlt).mono (fun _ _ j => just_mono timed_snoc j)
      · have hi' : i = es.length := by omega
        subst hi'
        have e1 : (es ++ [e]).take (es.length + 1) = es ++ [e] := List.take_of_length_le (by simp)
        have e2 : (es ++ [e])[es.length] = e := by simp
        have e3 : (evss ++ [evs]).take es.length = evss := by rw [← hl]; simp
        have e4 : (evss ++ [evs]).getD es.length [] = evs := by rw [← hl]; simp [List.getD]
        rw [e1, e2, e3, e4, hs]; exact f'
    · rw [Voter.Ask.run_snoc, List.flatten_append, List.flatten_singleton, ← List.append_assoc, run_append]; exact c'
    · rw [Voter.Ask.run_snoc, hs]; exact g.1.1
    · intro hok
      obtain ⟨_, h2, h3, h4⟩ := t' hok
      rw [Voter.Ask.run_snoc, List.flatten_append, List.flatten_singleton, ← List.append_assoc, run_append]
      exact ⟨h2, h3, h4⟩

/-- **The model's events are the ones `Voter` was told of.** Whatever events `Voter` is given from `start`
(block ids, and the block ids of notarization certificates, not empty; a root past genesis), the model,
starting as a validator that has voted in every slot up to that root, casts exactly the votes `Voter`
casts, in the same order, on events that come in one block for `start` and one for each event `Voter` is
given: each a report of the Pool, Blokstor or the clock on what `Voter` was told up to and including its
event, at that event's time, in the model's state it is applied to (`Just`; in a timed run, `Timed`, with
each `Timeout` of a window found ready at its first slot due in the model by `Voter`'s deadline). -/
theorem voter_events (P : Alpenglow.Params) (hw : P.window = 4) (root : Block) (T now : UInt64)
    (es : List Event) (h1 : 1 ≤ root.slot.toNat) (hids : ∀ e ∈ es, e.ids) :
    ∃ (ev0 : List (Alpenglow.Event Block)) (evss : List (List (Alpenglow.Event Block))), evss.length = es.length ∧
      Follows P (Just (Timed P T now es) root Seen.none (some now)) (initAt root.slot) ev0 ∧
      (∀ i (hi : i < es.length), Follows P (Just (Timed P T now es) root (seenOf (es.take (i + 1))) (clockOf es[i]))
        (Alpenglow.run P (initAt root.slot) (ev0 ++ (evss.take i).flatten)) (evss.getD i [])) ∧
      (Alpenglow.run P (initAt root.slot) (ev0 ++ evss.flatten)).sent =
        (run (start root T now) es).acts.toList.filterMap conv := by
  obtain ⟨ev0, evss, hl, f0, fi, c, _⟩ := runs_justified P hw root T now h1 es hids
  exact ⟨ev0, evss, hl, f0, fi, c.sent⟩

/-! ## The times -/

/-- **`Voter`'s skips come no earlier than the model's.** The model with Δtimeout = 400 ms and Δblock =
`Voter`'s slot time `T`; the times told never going back, and an hour and four slot times from the end of
`UInt64`. Whatever events `Voter` is given from `start`, the events of `voter_events` are justified as
there, and each `Timeout(k)` among them that a deadline of a window found ready at its first slot gave
(`Just True`) is due in the model, in the state it is applied to, no later than that deadline: the model
had scheduled `Timeout(k)` at a time at most the deadline's, which is at most the tick's. -/
theorem voter_timing (root : Block) (T now : UInt64) (es : List Event) (h1 : 1 ≤ root.slot.toNat)
    (hids : ∀ e ∈ es, e.ids)
    (hmono : ∀ i (hi : i < es.length), ∀ t, clockOf es[i] = some t → latestOf now.toNat (es.take i) ≤ t.toNat)
    (hbig : ∀ t : UInt64, (t = now ∨ ∃ e ∈ es, clockOf e = some t) →
      t.toNat + 3600000 + 4 * T.toNat < 18446744073709551616) :
    ∃ (ev0 : List (Alpenglow.Event Block)) (evss : List (List (Alpenglow.Event Block))), evss.length = es.length ∧
      Follows ⟨4, 400, T.toNat⟩ (Just True root Seen.none (some now)) (initAt root.slot) ev0 ∧
      (∀ i (hi : i < es.length), Follows ⟨4, 400, T.toNat⟩ (Just True root (seenOf (es.take (i + 1))) (clockOf es[i]))
        (Alpenglow.run ⟨4, 400, T.toNat⟩ (initAt root.slot) (ev0 ++ (evss.take i).flatten)) (evss.getD i [])) ∧
      (Alpenglow.run ⟨4, 400, T.toNat⟩ (initAt root.slot) (ev0 ++ evss.flatten)).sent =
        (run (start root T now) es).acts.toList.filterMap conv := by
  have ht : Timed ⟨4, 400, T.toNat⟩ T now es :=
    ⟨Nat.le_refl _, Nat.le_refl _, hbig now (Or.inl rfl),
      fun i hi t hc => ⟨hmono i hi t hc, hbig t (Or.inr ⟨es[i], List.getElem_mem hi, hc⟩)⟩⟩
  obtain ⟨ev0, evss, hl, f0, fi, c, _⟩ := runs_justified ⟨4, 400, T.toNat⟩ rfl root T now h1 es hids
  exact ⟨ev0, evss, hl, f0.mono (fun _ _ j => just_mono (fun _ => ht) j),
    fun i hi => (fi i hi).mono (fun _ _ j => just_mono (fun _ => ht) j), c.sent⟩

/-- **A deadline is the model's timeout, plus the wait over 400 ms.** When `Voter` sets the deadlines of a
window found ready at its first slot `slot`, at `now`, the model with Δtimeout = 400 ms and Δblock = the
slot time, on the window's first `ParentReady` at `now`, schedules `Timeout(slot + j)` at
`now + 400 + (j + 1)·slotTime` for each slot of the window (Definition 17), and `Voter`'s deadline of the
same slot is that time plus the wait of `State.delay` less 400 ms. The wait is at least 400 ms, and exactly
400 ms unless a stall was noted before the slot: so the same time while blocks are being made final, later
while they are not. -/
theorem deadline_exact (st : State) (slot now : UInt64) (m : MState) (p : Block) (hs : slot.toNat % 4 = 0)
    (hb : now.toNat + 3600000 + 4 * st.slotTime.toNat < 18446744073709551616)
    (hfirst : (m.slots slot.toNat).parentReady = []) :
    400 ≤ (st.delay slot).toNat ∧ (¬ (st.stalled = true ∧ st.standstill < slot) → st.delay slot = 400) ∧
    ∀ j : Nat, j ≤ 3 → ∃ t ∈ (arm st.timers slot (now + st.delay slot) st.slotTime).toList,
      t.ready = slot ∧ t.slot.toNat = slot.toNat + j ∧
      (slot.toNat + j, now.toNat + 400 + (j + 1) * st.slotTime.toNat) ∈
        (Alpenglow.step ⟨4, 400, st.slotTime.toNat⟩ m (.parentReady slot.toNat p now.toNat)).timeouts ∧
      t.at_.toNat = now.toNat + 400 + (j + 1) * st.slotTime.toNat + ((st.delay slot).toNat - 400) := by
  refine ⟨delay_ge _ _, delay_calm _ _, ?_⟩
  intro j hj
  have hs' : slot % 4 = 0 := UInt64.toNat_inj.mp (by rw [mod4, hs]; rfl)
  have ad := arm_deadlines st.timers slot (now + st.delay slot) st.slotTime
  have hdl := UInt64.le_iff_toNat_le.mp (delay_le st slot)
  have hdg := delay_ge st slot
  have h36 : (3600000 : UInt64).toNat = 3600000 := rfl
  have hsb : slot.toNat < 18446744073709551616 := slot.toNat_lt
  have entry : ∀ j, j ≤ 3 → (slot.toNat + j, now.toNat + 400 + (j + 1) * st.slotTime.toNat) ∈
      (Alpenglow.step ⟨4, 400, st.slotTime.toNat⟩ m (.parentReady slot.toNat p now.toNat)).timeouts := by
    intro j hj
    have := Alpenglow.first_ready_timeouts ⟨4, 400, st.slotTime.toNat⟩ m slot.toNat p now.toNat hfirst (slot.toNat + j)
      ((mem_window _ rfl _ _).mpr (by omega))
    have e : slot.toNat + j - slot.toNat + 1 = j + 1 := by omega
    rw [e] at this; exact this
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · exact ⟨_, ad.2.1, rfl, by simp, entry 0 (by decide), by simp only [UInt64.toNat_add]; omega⟩
  · exact ⟨_, ad.2.2.1 (by rw [hs']; decide), rfl, by simp [UInt64.toNat_add]; omega, entry 1 (by decide),
      by simp only [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega⟩
  · exact ⟨_, ad.2.2.2.1 (by rw [hs']; decide), rfl, by simp [UInt64.toNat_add]; omega, entry 2 (by decide),
      by simp only [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega⟩
  · exact ⟨_, ad.2.2.2.2 hs', rfl, by simp [UInt64.toNat_add]; omega, entry 3 (by decide),
      by simp only [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega⟩

end Voter.Events
