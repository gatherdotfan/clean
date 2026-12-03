import Proofs.VoterLive

/-!
# The fallback rules on an endless run

`LHonest` asks a correct node for two rules on what its Pool sees in a slot it voted in:

* `sfire`: when the stake to skip the slot, or for blocks other than the most voted for, is two fifths, the
  node votes to skip it (`skip`, or `skipFallback`), or has voted to finalize it, or holds a block final at
  it or later;
* `nfire`: when a block has the stake Definition 16 asks for (and, in a later slot of its window, its
  parent has a certificate), the node votes for it (`notar` or `notarFallback`), or has voted to finalize
  the slot, or holds a block final at it or later.

Here both are proven of `Voter`'s code, in `Voter`'s own terms, on a run that does not end (`Run`):
`skip_fire`, `notar_fire_first` and `notar_fire_later`.

What they rest on, proven of every function the rules are made of (`Step`): what a slot's record says was
voted is among the acts (`Back`), and a block found safe to vote for as a fallback has had its vote, unless
it is in a later slot of its window and is still waiting for itself or its parent's certificate (`SW`).
-/

namespace Voter.Stream

open Voter

/-! ## Small facts -/

theorem among_iff' (bs : Array Block) (b : Block) : among bs b = true ↔ b ∈ bs.toList := by
  constructor
  · intro h; obtain ⟨x, hx, rfl⟩ := among_mem _ _ h; exact hx
  · intro h; rw [among_eq, List.any_eq_true]; exact ⟨b, h, by simp [Block.same]⟩

theorem has_push_cases (ids : Array ByteArray) (x id : ByteArray) (h : has (ids.push x) id = true) :
    has ids id = true ∨ x = id := by
  rw [has_eq] at h; rw [has_eq]
  simp only [Array.toList_push, List.any_append, Bool.or_eq_true, List.any_cons, List.any_nil,
    Bool.or_false] at h
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (beq_iff_eq.mp h)

theorem about_about (st : State) (x : UInt64) : st.about (st.about x).slot = st.about x := by
  rw [about_slot]

theorem does_since (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) : (st.does k s id).since = st.since := by
  unfold State.does; split <;> rfl

theorem does_final (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) : (st.does k s id).final = st.final := by
  unfold State.does; split <;> rfl

theorem does_rootId (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) : (st.does k s id).rootId = st.rootId := by
  unfold State.does; split <;> rfl

theorem does_acts (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) :
    ∀ v ∈ st.acts.toList, v ∈ (st.does k s id).acts.toList := by
  unfold State.does; split
  · exact fun _ h => h
  · intro v h; simp [h]

theorem lt_ne {a b : UInt64} (h : a < b) : a ≠ b := fun e => by rw [e] at h; exact UInt64.lt_irrefl _ h

/-! ## The highest slot known final -/

def topStep (b : Block) (t : UInt64) : Id (ForInStep UInt64) :=
  if b.slot > t then pure (ForInStep.yield b.slot) else pure (ForInStep.yield t)

theorem finalTop_eq (st : State) : st.finalTop = Id.run (forIn (m := Id) st.final.toList st.root topStep) := by
  unfold State.finalTop; simp only [Id.run]; rw [← Array.forIn_toList]; rfl

theorem top_le (l : List Block) (init y : UInt64) :
    Id.run (forIn (m := Id) l init topStep) ≤ y ↔ init ≤ y ∧ ∀ b ∈ l, b.slot ≤ y := by
  induction l generalizing init with
  | nil =>
    show init ≤ y ↔ _
    exact ⟨fun h => ⟨h, fun _ hb => absurd hb (by simp)⟩, fun h => h.1⟩
  | cons b rest ih =>
    rw [List.forIn_cons]
    by_cases hb : b.slot > init
    · have : topStep b init = pure (ForInStep.yield b.slot) := by simp [topStep, hb]
      rw [this]
      show Id.run (forIn rest b.slot topStep) ≤ y ↔ _
      rw [ih]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨UInt64.le_trans (UInt64.le_of_lt hb) h1, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact h1
        · exact h2 c hc
      · rintro ⟨_, h2⟩; exact ⟨h2 b (by simp), fun c hc => h2 c (by simp [hc])⟩
    · have : topStep b init = pure (ForInStep.yield init) := by simp [topStep, hb]
      rw [this]
      show Id.run (forIn rest init topStep) ≤ y ↔ _
      rw [ih]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact UInt64.le_trans (UInt64.not_lt.mp hb) h1
        · exact h2 c hc
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun c hc => h2 c (by simp [hc])⟩

theorem top_cases (l : List Block) (init : UInt64) :
    Id.run (forIn (m := Id) l init topStep) = init ∨ ∃ b ∈ l, b.slot = Id.run (forIn (m := Id) l init topStep) := by
  induction l generalizing init with
  | nil => left; rfl
  | cons b rest ih =>
    rw [List.forIn_cons]
    by_cases hb : b.slot > init
    · have : topStep b init = pure (ForInStep.yield b.slot) := by simp [topStep, hb]
      rw [this]
      show Id.run (forIn rest b.slot topStep) = init ∨ ∃ c ∈ b :: rest, c.slot = Id.run (forIn rest b.slot topStep)
      rcases ih b.slot with e | ⟨c, hc, e⟩
      · right; exact ⟨b, by simp, e.symm⟩
      · right; exact ⟨c, by simp [hc], e⟩
    · have : topStep b init = pure (ForInStep.yield init) := by simp [topStep, hb]
      rw [this]
      show Id.run (forIn rest init topStep) = init ∨ ∃ c ∈ b :: rest, c.slot = Id.run (forIn rest init topStep)
      rcases ih init with e | ⟨c, hc, e⟩
      · left; exact e
      · right; exact ⟨c, by simp [hc], e⟩

theorem finalTop_le_iff (st : State) (y : UInt64) :
    st.finalTop ≤ y ↔ st.root ≤ y ∧ ∀ b ∈ st.final.toList, b.slot ≤ y := by
  rw [finalTop_eq]; exact top_le _ _ _

theorem root_le_finalTop (st : State) : st.root ≤ st.finalTop :=
  ((finalTop_le_iff st _).mp (UInt64.le_refl _)).1

theorem final_le_finalTop (st : State) (b : Block) (hb : b ∈ st.final.toList) : b.slot ≤ st.finalTop :=
  ((finalTop_le_iff st _).mp (UInt64.le_refl _)).2 b hb

theorem finalTop_cases (st : State) : st.finalTop = st.root ∨ ∃ b ∈ st.final.toList, b.slot = st.finalTop := by
  rw [finalTop_eq]; exact top_cases _ _

theorem finalTop_congr {a b : State} (hr : b.root = a.root) (hf : b.final = a.final) : b.finalTop = a.finalTop := by
  rw [finalTop_eq, finalTop_eq, hr, hf]

/-! ## What every function keeps -/

/-- What a slot's record keeps: a vote noted, a final vote noted, a fallback vote noted, a block found safe,
a block held, a certificate seen. -/
structure Fwd (r r' : Slot) : Prop where
  any : r.any = true → r'.any = true
  over : r.over = true → r'.over = true
  fb : ∀ id, has r.fallbacks id = true → has r'.fallbacks id = true
  safe : ∀ b ∈ r.safe.toList, b ∈ r'.safe.toList
  held : ∀ h ∈ r.held.toList, h ∈ r'.held.toList
  cert : ∀ b ∈ r.certified.toList, b ∈ r'.certified.toList

/-- A final, fallback or skip-fallback vote newly noted in slot `x`'s record is among the acts. -/
structure Bwd (acts : List Act) (x : UInt64) (r r' : Slot) : Prop where
  over : r'.over = true → r.over = true ∨ (⟨2, x, ByteArray.empty⟩ : Act) ∈ acts
  fb : ∀ id, has r'.fallbacks id = true → has r.fallbacks id = true ∨ (⟨4, x, id⟩ : Act) ∈ acts
  sf : r'.skipFallback = true → r.skipFallback = true ∨ (⟨5, x, ByteArray.empty⟩ : Act) ∈ acts

/-- No block newly found safe. -/
def NoSafe (r r' : Slot) : Prop := ∀ b ∈ r'.safe.toList, b ∈ r.safe.toList

/-- No block newly held, no certificate newly seen. -/
def NoOther (r r' : Slot) : Prop :=
  (∀ h ∈ r'.held.toList, h ∈ r.held.toList) ∧ ∀ b ∈ r'.certified.toList, b ∈ r.certified.toList

/-- From `a` to `b`: the root never back (and its block the same while it stays), the acts kept, the highest
slot known final never back; and the records of the slots from the root on as `Fwd` and `Bwd` say, with
no block newly found safe (unless `aS`) and none newly held or certified (unless `aO`). -/
def Step (aS aO : Bool) (a b : State) : Prop :=
  a.root ≤ b.root ∧ (a.root = b.root → b.rootId = a.rootId) ∧ b.since = a.since ∧
  (∀ v ∈ a.acts.toList, v ∈ b.acts.toList) ∧ a.finalTop ≤ b.finalTop ∧
  ∀ x, b.root ≤ x → Fwd (a.about x) (b.about x) ∧ Bwd b.acts.toList x (a.about x) (b.about x) ∧
    (aS = false → NoSafe (a.about x) (b.about x)) ∧ (aO = false → NoOther (a.about x) (b.about x))

theorem fwd_refl (r : Slot) : Fwd r r :=
  ⟨fun h => h, fun h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem fwd_trans {a b c : Slot} (h1 : Fwd a b) (h2 : Fwd b c) : Fwd a c :=
  ⟨fun h => h2.any (h1.any h), fun h => h2.over (h1.over h), fun i h => h2.fb i (h1.fb i h),
    fun x h => h2.safe x (h1.safe x h), fun x h => h2.held x (h1.held x h), fun x h => h2.cert x (h1.cert x h)⟩

theorem bwd_refl (A : List Act) (x : UInt64) (r : Slot) : Bwd A x r r :=
  ⟨Or.inl, fun _ => Or.inl, Or.inl⟩

theorem bwd_mono {A B : List Act} {x : UInt64} {a b : Slot} (hAB : ∀ v ∈ A, v ∈ B) (h : Bwd A x a b) : Bwd B x a b :=
  ⟨fun e => (h.over e).elim Or.inl (fun m => Or.inr (hAB _ m)),
    fun i e => (h.fb i e).elim Or.inl (fun m => Or.inr (hAB _ m)),
    fun e => (h.sf e).elim Or.inl (fun m => Or.inr (hAB _ m))⟩

theorem bwd_trans {A B : List Act} {x : UInt64} {a b c : Slot} (hAB : ∀ v ∈ A, v ∈ B) (h1 : Bwd A x a b)
    (h2 : Bwd B x b c) : Bwd B x a c :=
  let h1' := bwd_mono hAB h1
  ⟨fun e => (h2.over e).elim h1'.over Or.inr, fun i e => (h2.fb i e).elim (h1'.fb i) Or.inr,
    fun e => (h2.sf e).elim h1'.sf Or.inr⟩

theorem step_refl (aS aO : Bool) (a : State) : Step aS aO a a :=
  ⟨UInt64.le_refl _, fun _ => rfl, rfl, fun _ h => h, UInt64.le_refl _,
    fun _ _ => ⟨fwd_refl _, bwd_refl _ _ _, fun _ _ h => h, fun _ => ⟨fun _ h => h, fun _ h => h⟩⟩⟩

theorem step_trans {aS aO : Bool} {a b c : State} (h1 : Step aS aO a b) (h2 : Step aS aO b c) : Step aS aO a c := by
  obtain ⟨r1, i1, s1, a1, f1, x1⟩ := h1
  obtain ⟨r2, i2, s2, a2, f2, x2⟩ := h2
  refine ⟨UInt64.le_trans r1 r2, fun e => ?_, s2.trans s1, fun v h => a2 v (a1 v h), UInt64.le_trans f1 f2,
    fun x hx => ?_⟩
  · have e1 : a.root = b.root := UInt64.le_antisymm r1 (by rw [e]; exact r2)
    have e2 : b.root = c.root := by rw [← e1]; exact e
    exact (i2 e2).trans (i1 e1)
  · obtain ⟨F1, B1, S1, O1⟩ := x1 x (UInt64.le_trans r2 hx)
    obtain ⟨F2, B2, S2, O2⟩ := x2 x hx
    exact ⟨fwd_trans F1 F2, bwd_trans a2 B1 B2, fun h y hy => S1 h y (S2 h y hy),
      fun h => ⟨fun y hy => (O1 h).1 y ((O2 h).1 y hy), fun y hy => (O1 h).2 y ((O2 h).2 y hy)⟩⟩

theorem step_mono {aS aO bS bO : Bool} {a b : State} (h : Step aS aO a b) (hS : bS = false → aS = false)
    (hO : bO = false → aO = false) : Step bS bO a b := by
  obtain ⟨r, i, s, ac, f, x⟩ := h
  exact ⟨r, i, s, ac, f, fun y hy => let ⟨F, B, S, O⟩ := x y hy; ⟨F, B, fun e => S (hS e), fun e => O (hO e)⟩⟩

theorem step_up {aS aO : Bool} {a b : State} (h : Step false false a b) : Step aS aO a b :=
  step_mono h (fun _ => rfl) (fun _ => rfl)

theorem step_tt {aS aO : Bool} {a b : State} (h : Step aS aO a b) : Step true true a b :=
  step_mono h (fun e => absurd e (by simp)) (fun e => absurd e (by simp))

theorem step_since {aS aO : Bool} {a b : State} (h : Step aS aO a b) (hs : a.since = 0) : b.since = 0 :=
  h.2.2.1.trans hs

theorem step_frame (a b : State) (hr : b.root = a.root) (hid : b.rootId = a.rootId) (hs : b.since = a.since)
    (ha : ∀ v ∈ a.acts.toList, v ∈ b.acts.toList) (hf : b.final = a.final) (hsl : b.slots = a.slots) :
    Step false false a b := by
  refine ⟨by rw [hr]; exact UInt64.le_refl _, fun _ => hid, hs, ha,
    by rw [finalTop_congr hr hf]; exact UInt64.le_refl _, fun x _ => ?_⟩
  rw [about_of_slots hsl]
  exact ⟨fwd_refl _, bwd_mono ha (bwd_refl _ _ _), fun _ _ h => h, fun _ => ⟨fun _ h => h, fun _ h => h⟩⟩

theorem step_does (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) : Step false false st (st.does k s id) :=
  step_frame _ _ (does_root _ _ _ _) (does_rootId _ _ _ _) (does_since _ _ _ _) (does_acts _ _ _ _)
    (does_final _ _ _ _) (does_slots _ _ _ _)

theorem step_put (st : State) (r : Slot) {aS aO : Bool} (hF : Fwd (st.about r.slot) r)
    (hB : Bwd st.acts.toList r.slot (st.about r.slot) r)
    (hS : aS = false → NoSafe (st.about r.slot) r) (hO : aO = false → NoOther (st.about r.slot) r) :
    Step aS aO st (st.put r) := by
  refine ⟨by rw [put_root]; exact UInt64.le_refl _, fun _ => put_rootId _ _, put_since _ _,
    fun v h => by rw [put_acts]; exact h,
    by rw [finalTop_congr (put_root _ _) (put_final _ _)]; exact UInt64.le_refl _, fun x _ => ?_⟩
  by_cases hx : x = r.slot
  · subst hx; rw [put_about_same, put_acts]; exact ⟨hF, hB, hS, hO⟩
  · rw [put_about_other _ _ _ hx]
    exact ⟨fwd_refl _, bwd_refl _ _ _, fun _ _ h => h, fun _ => ⟨fun _ h => h, fun _ h => h⟩⟩

/-- A record put in that changes none of the fields `Step` follows (but may note a vote). -/
theorem step_put_same (st : State) (r o : Slot) (hro : st.about r.slot = o) (hany : o.any = true → r.any = true)
    (ho : r.over = o.over) (hf : r.fallbacks = o.fallbacks) (hsf : r.skipFallback = o.skipFallback)
    (hsa : r.safe = o.safe) (hh : r.held = o.held) (hc : r.certified = o.certified) :
    Step false false st (st.put r) := by
  apply step_put st r
  · rw [hro]
    exact ⟨hany, fun h => by rw [ho]; exact h, fun _ h => by rw [hf]; exact h, fun _ h => by rw [hsa]; exact h,
      fun _ h => by rw [hh]; exact h, fun _ h => by rw [hc]; exact h⟩
  · rw [hro]
    exact ⟨fun h => Or.inl (by rw [← ho]; exact h), fun _ h => Or.inl (by rw [← hf]; exact h),
      fun h => Or.inl (by rw [← hsf]; exact h)⟩
  · intro _; rw [hro]; intro b h; rw [← hsa]; exact h
  · intro _; rw [hro]; exact ⟨fun _ h => by rw [← hh]; exact h, fun _ h => by rw [← hc]; exact h⟩

/-- A record put in that notes a vote, and the vote among the acts. -/
theorem step_put_does (st : State) (r o : Slot) (k : UInt8) (x : UInt64) (id : ByteArray) (hs : st.since = 0)
    (hx : r.slot = x) (hro : st.about r.slot = o) (hF : Fwd o r) (hB : Bwd [⟨k, x, id⟩] x o r)
    (hN : NoSafe o r ∧ NoOther o r) : Step false false st ((st.put r).does k x id) := by
  subst hx
  have e := does_push (st.put r) k r.slot id (by rw [put_since]; exact hs)
  rw [e]
  refine ⟨?_, fun _ => put_rootId _ _, put_since _ _, ?_, ?_, fun y _ => ?_⟩
  · show st.root ≤ (st.put r).root; rw [put_root]; exact UInt64.le_refl _
  · intro v h; show v ∈ ((st.put r).acts.push _).toList; rw [put_acts]; simp [h]
  · rw [finalTop_congr (b := ({ st.put r with acts := (st.put r).acts.push ⟨k, r.slot, id⟩ } : State)) (a := st)
      (put_root _ _) (put_final _ _)]
    exact UInt64.le_refl _
  · rw [about_of_slots (b := ({ st.put r with acts := (st.put r).acts.push ⟨k, r.slot, id⟩ } : State))
      (a := st.put r) rfl]
    have hacts : ∀ v ∈ st.acts.toList ++ [⟨k, r.slot, id⟩],
        v ∈ ({ st.put r with acts := (st.put r).acts.push ⟨k, r.slot, id⟩ } : State).acts.toList := by
      intro v hv; show v ∈ ((st.put r).acts.push _).toList; rw [put_acts]; simpa using hv
    by_cases hy : y = r.slot
    · subst hy; rw [put_about_same, hro]
      exact ⟨hF, bwd_mono (fun v hv => hacts v (by simp at hv; simp [hv])) hB, fun _ => hN.1, fun _ => hN.2⟩
    · rw [put_about_other _ _ _ hy]
      exact ⟨fwd_refl _, bwd_refl _ _ _, fun _ _ h => h, fun _ => ⟨fun _ h => h, fun _ h => h⟩⟩

/-! ## Each function -/

theorem step_skip (st : State) (x : UInt64) : Step false false st (st.skip x) := by
  unfold State.skip; dsimp only; split
  · exact step_trans (step_put_same st { st.about x with skipped := true } (st.about x) (about_about st x)
      (fun _ => by simp [Slot.any]) rfl rfl rfl rfl rfl rfl) (step_does _ _ _ _)
  · exact step_refl _ _ _

theorem step_skipWindow (st : State) (s : UInt64) : Step false false st (st.skipWindow s) := by
  unfold State.skipWindow
  exact step_trans (step_trans (step_trans (step_skip _ _) (step_skip _ _)) (step_skip _ _)) (step_skip _ _)

theorem step_wants (st : State) (b : Block) : Step false false st (st.wants b) := by
  unfold State.wants; split
  · exact step_refl _ _ _
  · exact step_does _ _ _ _

theorem step_tryFinal (st : State) (b : Block) (hs : st.since = 0) : Step false false st (st.tryFinal b) := by
  unfold State.tryFinal; dsimp only; split
  · exact step_refl _ _ _
  · exact step_put_does st { st.about b.slot with over := true } (st.about b.slot) 2 b.slot ByteArray.empty hs
      (about_slot _ _) (about_about _ _) ⟨fun h => h, fun _ => rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
      ⟨fun _ => Or.inr (by simp), fun _ h => Or.inl h, fun h => Or.inl h⟩
      ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem step_tryNotarize (st : State) (b p : Block) (hs : st.since = 0) : Step false false st (st.tryNotarize b p).1 := by
  unfold State.tryNotarize
  simp only [Id.run]
  split
  · exact step_refl _ _ _
  · rename_i hn
    have hna : (st.about b.slot).any = false := by simp at hn; simpa using hn.1
    have h1 : Step false false st (st.put { st.about b.slot with voted := b.id }) :=
      step_put_same st _ (st.about b.slot) (about_about _ _) (by intro h; rw [hna] at h; cases h)
        rfl rfl rfl rfl rfl rfl
    have h2 := step_trans h1 (step_does _ 1 b.slot b.id)
    have hp : Step false false st (((st.put { st.about b.slot with voted := b.id }).does 1 b.slot b.id).tryFinal b) :=
      step_trans h2 (step_tryFinal _ _ (step_since h2 hs))
    split
    · split
      · exact step_refl _ _ _
      · exact hp
    · split
      · exact step_refl _ _ _
      · exact hp

theorem step_tryWaiting (st0 : State) (hs : st0.since = 0) : Step false false st0 st0.tryWaiting := by
  unfold State.tryWaiting
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_value (fun s => Step false false st0 s) _ _ _ ?_ (step_refl _ _ _)
  intro r s hs1
  show Step false false st0 (forIn (m := Id) r.held s _)
  rw [← Array.forIn_toList]
  refine forIn_value (fun s => Step false false st0 s) _ _ _ ?_ hs1
  intro h s hs2
  exact step_trans hs2 (step_tryNotarize _ _ _ (step_since hs2 hs))

theorem step_startTimers (st : State) (slot now : UInt64) : Step false false st (st.startTimers slot now) := by
  rw [startTimers_eq]; split
  · exact step_refl _ _ _
  · exact step_frame _ _ rfl rfl rfl (fun _ h => h) rfl rfl

theorem step_parentReady (st : State) (slot : UInt64) (p : Block) (now : UInt64) (hs : st.since = 0) :
    Step false false st (st.parentReady slot p now) := by
  unfold State.parentReady
  split
  · exact step_refl _ _ _
  · dsimp only
    have h1 : Step false false st (if among (st.about slot).ready p then st
        else st.put { st.about slot with ready := (st.about slot).ready.push p }) := by
      split
      · exact step_refl _ _ _
      · exact step_put_same _ _ _ (about_about _ _) (fun h => h) rfl rfl rfl rfl rfl rfl
    have h2 := step_trans h1 (step_tryWaiting _ (step_since h1 hs))
    have h3 := step_trans h2 (step_startTimers _ slot now)
    generalize ((if among (st.about slot).ready p then st
      else st.put { st.about slot with ready := (st.about slot).ready.push p }).tryWaiting).startTimers slot now = s at h3 ⊢
    exact step_trans h3 (step_frame _ _ rfl rfl rfl (fun _ h => h) rfl rfl)

theorem step_notarFallback (st : State) (b : Block) (hs : st.since = 0) : Step false false st (st.notarFallback b) := by
  unfold State.notarFallback
  split
  · exact step_refl _ _ _
  dsimp only
  have h1 := step_skipWindow st b.slot
  refine step_trans h1 ?_
  split
  · exact step_refl _ _ _
  · exact step_put_does _ { (st.skipWindow b.slot).about b.slot with
        fallbacks := ((st.skipWindow b.slot).about b.slot).fallbacks.push b.id }
      ((st.skipWindow b.slot).about b.slot) 4 b.slot b.id (step_since h1 hs) (about_slot _ _) (about_about _ _)
      ⟨fun h => h, fun h => h, fun _ h => has_push_of _ _ _ h, fun _ h => h, fun _ h => h, fun _ h => h⟩
      ⟨fun h => Or.inl h,
        fun i h => (has_push_cases _ _ _ h).elim Or.inl (fun e => Or.inr (by subst e; simp)),
        fun h => Or.inl h⟩
      ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem step_skipFallbackVote (st : State) (s : UInt64) (hs : st.since = 0) :
    Step false false st (st.skipFallbackVote s) := by
  unfold State.skipFallbackVote; dsimp only
  have h1 := step_skipWindow st s
  refine step_trans h1 ?_
  split
  · exact step_refl _ _ _
  · exact step_put_does _ { (st.skipWindow s).about s with skipFallback := true } ((st.skipWindow s).about s)
      5 s ByteArray.empty (step_since h1 hs) (about_slot _ _) (about_about _ _)
      ⟨fun h => h, fun h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
      ⟨fun h => Or.inl h, fun _ h => Or.inl h, fun _ => Or.inr (by simp)⟩
      ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem step_trySafe (st0 : State) (hs : st0.since = 0) : Step false false st0 st0.trySafe := by
  unfold State.trySafe
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_value (fun s => Step false false st0 s) _ _ _ ?_ (step_refl _ _ _)
  intro r s hs1
  show Step false false st0 (forIn (m := Id) r.safe s _)
  rw [← Array.forIn_toList]
  refine forIn_value (fun s => Step false false st0 s) _ _ _ ?_ hs1
  intro b s hs2
  split
  · exact step_trans hs2 (step_notarFallback _ _ (step_since hs2 hs))
  split
  · rw [← Array.forIn_toList]
    have inner := forIn_value (fun p : State × Bool => Step false false st0 p.1) r.held.toList (s, false)
      (fun h p => if h.block.same b = true then
          if p.fst.certifiedParent h.parent = true then pure (ForInStep.yield (p.fst.notarFallback b, true))
          else pure (ForInStep.yield (p.fst, true))
        else pure (ForInStep.yield (p.fst, p.snd)))
      (by
        intro h p hp
        split
        · split
          · exact step_trans hp (step_notarFallback _ _ (step_since hp hs))
          · exact hp
        · exact hp) hs2
    generalize forIn (m := Id) r.held.toList (s, false) _ = res at inner ⊢
    show Step false false st0 (if (!res.snd) = true then pure (ForInStep.yield (res.fst.wants b))
      else pure (ForInStep.yield res.fst) : Id _).value
    split
    · exact step_trans inner (step_wants _ _)
    · exact inner
  · exact hs2

theorem step_tryRoot (st : State) : Step false false st st.tryRoot := by
  by_cases hb : st.best.slot ≤ st.root
  · have : st.tryRoot = st := by unfold State.tryRoot; simp only [Id.run, hb, ite_true]; rfl
    rw [this]; exact step_refl _ _ _
  · have hlt : st.root < st.best.slot := UInt64.not_le.mp hb
    rw [tryRoot_eq st hb]
    refine step_trans ?_ (step_does _ _ _ _)
    generalize hS : forIn (m := Id) st.slots (Array.emptyWithCapacity st.slots.size) (keepStep st.best.slot) = S
    generalize hF : forIn (m := Id) st.final (Array.emptyWithCapacity 4) (keepFinal st.best.slot) = F
    generalize forIn (m := Id) st.timers (Array.emptyWithCapacity st.timers.size) (keepTimer st.best.slot) = T
    have hS' : S.toList = st.slots.toList.filter (fun s => decide (s.slot ≥ st.best.slot)) := by
      rw [← hS, ← Array.forIn_toList, keep_slots]; simp
    have hF' : F.toList = st.final.toList.filter (fun b => decide (b.slot > st.best.slot)) := by
      rw [← hF, ← Array.forIn_toList, keep_final]; simp
    refine ⟨UInt64.le_of_lt hlt, fun e => absurd e (lt_ne hlt), rfl, fun _ h => h, ?_, fun x hx => ?_⟩
    · refine (finalTop_le_iff st _).mpr ⟨UInt64.le_trans (UInt64.le_of_lt hlt)
        (root_le_finalTop ({ st with root := st.best.slot, rootId := st.best.id, slots := S, final := F, timers := T } : State)), fun f hf => ?_⟩
      by_cases hgt : f.slot > st.best.slot
      · exact final_le_finalTop _ f (by show f ∈ F.toList; rw [hF']; exact List.mem_filter.mpr ⟨hf, by simpa using hgt⟩)
      · exact UInt64.le_trans (UInt64.not_lt.mp hgt)
          (root_le_finalTop ({ st with root := st.best.slot, rootId := st.best.id, slots := S, final := F, timers := T } : State))
    · have hx' : st.best.slot ≤ x := hx
      have e : ({ st with root := st.best.slot, rootId := st.best.id, slots := S, final := F, timers := T } : State).about x
          = st.about x := by
        rw [about_eq, about_eq]; show (S.toList.find? _).getD _ = _; rw [hS', find_keep _ _ _ hx']
      rw [e]
      exact ⟨fwd_refl _, bwd_refl _ _ _, fun _ _ h => h, fun _ => ⟨fun _ h => h, fun _ h => h⟩⟩

theorem step_armFinal (st0 : State) (b : Block) (now : UInt64) (hs : st0.since = 0) :
    Step false false st0 (st0.armFinal b now) := by
  unfold State.armFinal
  simp only [Id.run]
  split
  · rw [← Array.forIn_toList]
    refine forIn_value (fun s => Step false false st0 s) _ _ _ ?_ (step_refl _ _ _)
    intro h s hs1
    split
    · exact step_trans hs1 (step_parentReady _ _ _ _ (step_since hs1 hs))
    · exact hs1
  · exact step_refl _ _ _

theorem step_settle (st0 : State) (b : Block) (now : UInt64) (hs : st0.since = 0) :
    Step false false st0 (st0.settle b now) := by
  unfold State.settle
  dsimp only
  have h1 := step_tryRoot st0
  split
  · exact step_trans h1 (step_armFinal _ _ _ (step_since h1 hs))
  · exact h1

theorem step_pushFinal (st : State) (b : Block) : Step false false st ({ st with final := st.final.push b } : State) := by
  refine ⟨UInt64.le_refl _, fun _ => rfl, rfl, fun _ h => h, ?_, fun x _ => ?_⟩
  · refine (finalTop_le_iff st _).mpr ⟨root_le_finalTop ({ st with final := st.final.push b } : State), fun f hf => ?_⟩
    exact final_le_finalTop _ f (by show f ∈ (st.final.push b).toList; simp [hf])
  · exact ⟨fwd_refl _, bwd_refl _ _ _, fun _ _ h => h, fun _ => ⟨fun _ h => h, fun _ h => h⟩⟩

theorem step_finalized (st0 : State) (b : Block) (now : UInt64) (hs : st0.since = 0) :
    Step false false st0 (st0.finalized b now) := by
  unfold State.finalized
  dsimp only
  have h0 : Step false false st0 (if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0) := by
    split
    · exact step_frame _ _ rfl rfl rfl (fun _ h => h) rfl rfl
    · exact step_refl _ _ _
  have hs0 := step_since h0 hs
  generalize (if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0) = st at h0 hs0 ⊢
  split
  · exact h0
  · split
    · exact step_trans h0 (step_settle _ _ _ hs0)
    · have e1 := step_pushFinal st b
      have e2 := step_wants ({ st with final := st.final.push b } : State) b
      have e12 := step_trans e1 e2
      exact step_trans h0 (step_trans e12 (step_settle _ _ _ (step_since e12 hs0)))

theorem step_spread (st0 : State) (from_ : UInt64) (parents : Array Block) (now : UInt64) (hs : st0.since = 0) :
    Step false false st0 (st0.spread from_ parents now) := by
  unfold State.spread
  simp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine forIn_value (fun p : State × UInt64 => Step false false st0 p.1) _ (st0, from_) _ ?_ (step_refl _ _ _)
  intro _ p hp
  rw [← Array.forIn_toList]
  have inner := forIn_value (fun s => Step false false st0 s) parents.toList p.1
    (fun q s => if (!among (s.about p.2).ready q) = true then
        pure (ForInStep.yield (if (p.2 % 4 == 0) = true then s.parentReady p.2 q now
          else s.put { s.about p.2 with ready := (s.about p.2).ready.push q }))
      else pure (ForInStep.yield s))
    (by
      intro q s hs1
      split
      · show Step false false st0 (if (p.2 % 4 == 0) = true then s.parentReady p.2 q now
          else s.put { s.about p.2 with ready := (s.about p.2).ready.push q })
        split
        · exact step_trans hs1 (step_parentReady _ _ _ _ (step_since hs1 hs))
        · exact step_trans hs1 (step_put_same _ _ _ (about_about _ _) (fun h => h) rfl rfl rfl rfl rfl rfl)
      · exact hs1) hp
  generalize forIn (m := Id) parents.toList p.1 _ = res at inner ⊢
  show Step false false st0 ((if (!(res.about p.2).skipCert) = true then pure (ForInStep.done (res, p.2))
    else pure (ForInStep.yield (res, p.2 + 1)) : Id _).value).1
  split
  · exact inner
  · exact inner

/-- A block gets a certificate: noted (a certificate newly seen), what may be built on it spread, and the
fallback votes waiting for it tried. -/
theorem step_certifiedAbove (st : State) (b : Block) (now floor : UInt64) (hs : st.since = 0) :
    Step false true st (st.certifiedAbove b now floor) := by
  unfold State.certifiedAbove
  dsimp only
  split
  · exact step_refl _ _ _
  · have h0 : Step false true st (st.put { st.about b.slot with certified := (st.about b.slot).certified.push b }) := by
      apply step_put
      · rw [about_about]
        exact ⟨fun h => h, fun h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => by simp [h]⟩
      · rw [about_about]; exact ⟨Or.inl, fun _ => Or.inl, Or.inl⟩
      · intro _; rw [about_about]; exact fun _ h => h
      · intro e; cases e
    have h1 := step_trans h0 (step_up (step_spread _ (b.slot + 1)
      ((Array.emptyWithCapacity 1 : Array Block).push b) now (step_since h0 hs)))
    generalize (st.put { st.about b.slot with certified := (st.about b.slot).certified.push b }).spread (b.slot + 1)
      ((Array.emptyWithCapacity 1 : Array Block).push b) now = s at h1 ⊢
    split
    · exact step_trans h1 (step_up (step_trySafe _ (step_since h1 hs)))
    · exact h1

theorem step_certifiedBlock (st : State) (b : Block) (now : UInt64) (hs : st.since = 0) :
    Step false true st (st.certifiedBlock b now) :=
  step_certifiedAbove _ _ _ _ hs

theorem step_stall (st : State) (f : UInt64) : Step false false st (st.stall f) := by
  unfold State.stall; split
  · exact step_refl _ _ _
  · exact step_frame _ _ rfl rfl rfl (fun _ h => h) rfl rfl

theorem step_certificate (st0 : State) (kind : UInt8) (slot : UInt64) (bid : ByteArray) (now : UInt64)
    (hs : st0.since = 0) : Step false true st0 (st0.certificate kind slot bid now) := by
  unfold State.certificate
  simp only [Id.run]
  split
  · exact step_refl _ _ _
  · split
    · -- 10
      split
      · have h1 := step_wants st0 ⟨slot, bid⟩
        exact step_trans (step_up h1) (step_certifiedBlock _ _ _ (step_since h1 hs))
      · exact step_certifiedBlock _ _ _ hs
    · split
      · -- 9
        split
        · exact step_refl _ _ _
        · have h1 : Step false false st0 (st0.put { st0.about slot with
              notarized := (st0.about slot).notarized.push ⟨slot, bid⟩ }) :=
            step_put_same _ _ _ (about_about _ _) (fun h => h) rfl rfl rfl rfl rfl rfl
          have h2 := step_trans h1 (step_tryFinal _ ⟨slot, bid⟩ (step_since h1 hs))
          have h3 := step_trans h2 (step_wants _ ⟨slot, bid⟩)
          have h4 := step_trans (step_up h3) (step_certifiedBlock _ ⟨slot, bid⟩ now (step_since h3 hs))
          split
          · exact step_trans h4 (step_up (step_finalized _ _ _ (step_since h4 hs)))
          · exact h4
      · split
        · -- 7
          split
          · exact step_refl _ _ _
          · rw [← Array.forIn_toList]
            have h1 : Step false false st0 (st0.put { st0.about slot with finalCert := true }) :=
              step_put_same _ _ _ (about_about _ _) (fun h => h) rfl rfl rfl rfl rfl rfl
            refine step_up (forIn_value (fun s => Step false false st0 s) _ _ _ ?_ h1)
            intro x s hs1
            exact step_trans hs1 (step_finalized _ _ _ (step_since hs1 hs))
        · split
          · -- 8
            have h1 := step_finalized st0 ⟨slot, bid⟩ now hs
            exact step_trans (step_up h1) (step_certifiedAbove _ _ _ _ (step_since h1 hs))
          · split
            · have h1 : Step false false st0 (st0.put { st0.about slot with skipCert := true }) :=
                step_put_same _ _ _ (about_about _ _) (fun h => h) rfl rfl rfl rfl rfl rfl
              exact step_up (step_trans h1 (step_spread _ _ _ _ (step_since h1 hs)))
            · exact step_refl _ _ _

/-- Blocks found safe noted (only added to), and the fallback votes they allow cast. -/
theorem step_withSafe (st : State) (slot : UInt64) (safe : Array Block)
    (hsup : ∀ b ∈ (st.about slot).safe.toList, b ∈ safe.toList) (hs : st.since = 0) :
    Step true false st (st.withSafe slot safe) := by
  unfold State.withSafe; dsimp only; split
  · have h0 : Step true false st (st.put { st.about slot with safe := safe }) := by
      apply step_put
      · rw [about_about]
        exact ⟨fun h => h, fun h => h, fun _ h => h, hsup, fun _ h => h, fun _ h => h⟩
      · rw [about_about]; exact ⟨Or.inl, fun _ => Or.inl, Or.inl⟩
      · intro e; cases e
      · intro _; rw [about_about]; exact ⟨fun _ h => h, fun _ h => h⟩
    exact step_trans h0 (step_up (step_trySafe _ (step_since h0 hs)))
  · exact step_refl _ _ _

theorem step_hold (st : State) (b p : Block) : Step false true st (st.hold b p) := by
  unfold State.hold; dsimp only; split
  · exact step_refl _ _ _
  · apply step_put
    · rw [about_about]
      exact ⟨fun h => h, fun h => h, fun _ h => h, fun _ h => h, fun _ h => by simp [h], fun _ h => h⟩
    · rw [about_about]; exact ⟨Or.inl, fun _ => Or.inl, Or.inl⟩
    · intro _; rw [about_about]; exact fun _ h => h
    · intro e; cases e

theorem step_notarizeHeld (st : State) (b p : Block) (hs : st.since = 0) : Step false false st (st.notarizeHeld b p) := by
  unfold State.notarizeHeld; dsimp only; split
  · have h1 := step_tryNotarize st b p hs
    exact step_trans h1 (step_tryWaiting _ (step_since h1 hs))
  · exact step_tryNotarize _ _ _ hs

theorem step_safeAgain (st : State) (hs : st.since = 0) : Step false false st st.safeAgain := by
  unfold State.safeAgain; split
  · exact step_trySafe _ hs
  · exact step_refl _ _ _

theorem step_block (st : State) (b p : Block) (now : UInt64) (hs : st.since = 0) : Step false true st (st.block b p now) := by
  unfold State.block; split
  · exact step_refl _ _ _
  · have h1 := step_hold st b p
    have h2 := step_trans h1 (step_up (step_notarizeHeld _ b p (step_since h1 hs)))
    have h3 := step_trans h2 (step_up (step_safeAgain _ (step_since h2 hs)))
    exact step_trans h3 (step_up (step_settle _ _ _ (step_since h3 hs)))

theorem step_tick (st : State) (now : UInt64) : Step false false st (st.tick now) := by
  rw [tick_eq]
  generalize forIn (m := Id) st.timers (Array.emptyWithCapacity st.timers.size) (laterStep now) = later
  have h0 : Step false false st { st with timers := later } := step_frame _ _ rfl rfl rfl (fun _ h => h) rfl rfl
  refine forIn_value (fun s => Step false false st s) _ _ _ ?_ h0
  intro t s hs1
  show Step false false st (tickStep now t s).value
  unfold tickStep
  split
  · exact step_trans hs1 (step_skipWindow _ _)
  · exact hs1


/-! ## The stake weighed -/

/-- `safeBlocks`'s test of a block, but for its being found before. -/
def sbCond (r : Slot) (skip total : UInt64) (x : ByteArray × UInt64) : Bool :=
  r.voted != x.1 && (decide (5 * cap x.2 total ≥ 2 * total) || decide (5 * cap x.2 total ≥ total) &&
    decide (5 * cap (skip + cap x.2 total) total ≥ 3 * total))

/-- `safeBlocks` only adds to the blocks found before. -/
theorem sb_ext (r : Slot) (slot skip total : UInt64) (l : List (ByteArray × UInt64)) (acc : UInt64 × UInt64 × Array Block) :
    ∃ ex, (forIn (m := Id) l acc (sbStep r slot skip total)).2.2.toList = acc.2.2.toList ++ ex := by
  induction l generalizing acc with
  | nil => exact ⟨[], by simp; rfl⟩
  | cons x rest ih =>
    rw [List.forIn_cons]
    have hst : ∃ s2 : Array Block, sbStep r slot skip total x acc = pure (ForInStep.yield (cap (acc.1 + cap x.2 total) total,
        (if cap x.2 total > acc.2.1 then cap x.2 total else acc.2.1), s2)) ∧
        (s2 = acc.2.2 ∨ s2 = acc.2.2.push ⟨slot, x.1⟩) := by
      unfold sbStep; split
      · exact ⟨_, rfl, Or.inr rfl⟩
      · exact ⟨_, rfl, Or.inl rfl⟩
    obtain ⟨s2, e, hs2⟩ := hst
    rw [e, pure_bind]
    obtain ⟨ex, hex⟩ := ih (cap (acc.1 + cap x.2 total) total, (if cap x.2 total > acc.2.1 then cap x.2 total else acc.2.1), s2)
    rcases hs2 with rfl | rfl
    · exact ⟨ex, hex⟩
    · exact ⟨⟨slot, x.1⟩ :: ex, hex.trans (by simp)⟩

/-- A block that passes the test is among those found. -/
theorem sb_mem (r : Slot) (slot skip total : UInt64) (l : List (ByteArray × UInt64)) (acc : UInt64 × UInt64 × Array Block)
    (x : ByteArray × UInt64) (hx : x ∈ l) (hc : sbCond r skip total x = true) :
    (⟨slot, x.1⟩ : Block) ∈ (forIn (m := Id) l acc (sbStep r slot skip total)).2.2.toList := by
  induction l generalizing acc with
  | nil => exact absurd hx (by simp)
  | cons y rest ih =>
    rw [List.forIn_cons]
    have hst : ∃ s2 : Array Block, sbStep r slot skip total y acc = pure (ForInStep.yield (cap (acc.1 + cap y.2 total) total,
        (if cap y.2 total > acc.2.1 then cap y.2 total else acc.2.1), s2)) ∧
        (∀ b ∈ acc.2.2.toList, b ∈ s2.toList) ∧ (x = y → (⟨slot, x.1⟩ : Block) ∈ s2.toList) := by
      unfold sbStep; split
      · refine ⟨_, rfl, fun b hb => by simp [hb], fun e => by subst e; simp⟩
      · rename_i hn
        refine ⟨_, rfl, fun b hb => hb, fun e => ?_⟩
        subst e
        have hn' : ¬ (sbCond r skip total x && !among acc.2.2 ⟨slot, x.1⟩) = true := hn
        rw [hc, Bool.true_and] at hn'
        cases ha : among acc.2.2 ⟨slot, x.1⟩
        · rw [ha] at hn'; exact absurd rfl hn'
        · exact (among_iff' _ _).mp ha
    obtain ⟨s2, e, hsup, hself⟩ := hst
    rw [e, pure_bind]
    rcases List.mem_cons.mp hx with rfl | hx'
    · obtain ⟨ex, hex⟩ := sb_ext r slot skip total rest (cap (acc.1 + cap x.2 total) total,
        (if cap x.2 total > acc.2.1 then cap x.2 total else acc.2.1), s2)
      show (⟨slot, x.1⟩ : Block) ∈ (forIn rest (_, _, s2) (sbStep r slot skip total)).2.2.toList
      rw [hex]; exact List.mem_append_left _ (hself rfl)
    · exact ih _ hx'

theorem cond_of_enough (r : Slot) (skip total : UInt64) (x : ByteArray × UInt64) (hT : total.toNat < 1152921504606846976)
    (hsk : skip.toNat ≤ total.toNat) (hv : r.voted ≠ x.1) (he : enough skip total x) : sbCond r skip total x = true := by
  have hc := cap_toNat x.2 total
  have hadd : (skip + cap x.2 total).toNat = skip.toNat + (cap x.2 total).toNat := by
    rw [UInt64.toNat_add]; apply Nat.mod_eq_of_lt; rw [hc]; omega
  have hc2 := cap_toNat (skip + cap x.2 total) total
  have m1 := mul_small 5 (cap x.2 total) 5 rfl (by rw [hc]; omega)
  have m2 := mul_small 5 (cap (skip + cap x.2 total) total) 5 rfl (by rw [hc2]; omega)
  have m3 := mul_small 2 total 2 rfl (by omega)
  have m4 := mul_small 3 total 3 rfl (by omega)
  unfold sbCond
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, ge_iff_le,
    UInt64.le_iff_toNat_le, m1, m2, m3, m4, hc2, hadd, hc]
  unfold enough capped at he
  exact ⟨hv, by omega⟩

/-- Voter's arithmetic for the stake to skip, from Definition 16's, when the stakes reported add up to at
most the total. -/
theorem split_of (r : Slot) (slot : UInt64) (notar : Array (ByteArray × UInt64)) (skip total : UInt64)
    (hT : total.toNat < 1152921504606846976)
    (hsum : skip.toNat + (stakes ⟨slot, notar.toList, skip, total⟩).sum ≤ total.toNat)
    (hss : skipStake ⟨slot, notar.toList, skip, total⟩) :
    split (safeBlocks r slot notar skip total) skip total = true := by
  obtain ⟨e1, e2, _⟩ := sb_loop r slot skip total hT notar.toList (0, 0, r.safe) (by simp)
  rw [← safeBlocks_eq] at e1 e2
  generalize safeBlocks r slot notar skip total = f at e1 e2 ⊢
  simp only [UInt64.toNat_zero, Nat.zero_add] at e1 e2
  obtain ⟨_, hs⟩ := hss
  unfold stakes at hs hsum
  dsimp only at hs hsum
  generalize notar.toList.map (fun x => capped x.2 total) = L at e1 e2 hs hsum
  have hle : L.foldl max 0 ≤ L.sum := by have := fmax_le_sum L 0; omega
  have hsub : (f.1 - f.2.1).toNat = f.1.toNat - f.2.1.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e1, e2]; omega))
  have hadd : (skip + (f.1 - f.2.1)).toNat = skip.toNat + (f.1 - f.2.1).toNat := by
    rw [UInt64.toNat_add]; apply Nat.mod_eq_of_lt; rw [hsub, e1, e2]; omega
  unfold split; dsimp only
  have hng : ¬ (skip + (f.1 - f.2.1) > total) := by
    intro h; have := UInt64.lt_iff_toNat_lt.mp h; rw [hadd, hsub, e1, e2] at this; omega
  rw [if_neg hng]
  have m1 := mul_small 5 (skip + (f.1 - f.2.1)) 5 rfl (by rw [hadd, hsub, e1, e2]; omega)
  have m2 := mul_small 2 total 2 rfl (by omega)
  simp only [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, m1, m2]
  rw [hadd, hsub, e1, e2]; omega

theorem safe_sup (st : State) (s : UInt64) (notar : Array (ByteArray × UInt64)) (skip total : UInt64) :
    ∀ b ∈ (st.about s).safe.toList, b ∈ (safeBlocks (st.about s) s notar skip total).2.2.toList := by
  intro b hb
  obtain ⟨ex, hex⟩ := sb_ext (st.about s) s skip total notar.toList (0, 0, (st.about s).safe)
  rw [safeBlocks_eq, hex]; simp [hb]

theorem step_weigh (st : State) (s : UInt64) (notar : Array (ByteArray × UInt64)) (skip total : UInt64)
    (hs : st.since = 0) : Step true false st (st.weigh s notar skip total) := by
  unfold State.weigh; dsimp only; split
  · exact step_refl _ _ _
  · have h1 := step_withSafe st s _ (safe_sup st s notar skip total) hs
    split
    · exact step_trans h1 (step_up (step_skipFallbackVote _ _ (step_since h1 hs)))
    · exact h1

theorem weigh_eq (st : State) (s : UInt64) (notar : Array (ByteArray × UInt64)) (skip total : UInt64)
    (hlt : st.root < s) (hany : (st.about s).any = true) (hT0 : total ≠ 0) (hT : total.toNat < 1152921504606846976) :
    st.weigh s notar skip total =
      if ((st.about s).voted.size != 0 && split (safeBlocks (st.about s) s notar skip total) skip total) = true then
        (st.withSafe s (safeBlocks (st.about s) s notar skip total).2.2).skipFallbackVote s
      else st.withSafe s (safeBlocks (st.about s) s notar skip total).2.2 := by
  unfold State.weigh; dsimp only
  rw [if_neg]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq, not_or]
  refine ⟨⟨⟨UInt64.not_le.mpr hlt, by rw [hany]; simp⟩, hT0⟩, ?_⟩
  intro h; have := UInt64.lt_iff_toNat_lt.mp h; simp at this; omega

theorem step_apply (st : State) (e : Event) (hs : st.since = 0) : Step true true st (e.apply st) := by
  cases e with
  | block b p now => exact step_tt (step_block _ _ _ _ hs)
  | certificate k s id now => exact step_tt (step_certificate _ _ _ _ _ hs)
  | weigh s notar skip total => exact step_tt (step_weigh _ _ _ _ _ hs)
  | stall f => exact step_tt (step_stall _ _)
  | tick now => exact step_tt (step_tick _ _)

/-! ## Along the run -/

/-- The state `start` begins from. -/
def Run.base (R : Run) : State :=
  ⟨R.r0.slot, Array.emptyWithCapacity 64, Array.emptyWithCapacity 4, Array.emptyWithCapacity 24,
    0, R.T, 0, Array.emptyWithCapacity 8, false, 0, R.r0.id⟩

theorem Run.st_zero (R : Run) : R.st 0 = R.base.parentReady (R.r0.slot + 1) R.r0 R.now := rfl

theorem Run.base_about (R : Run) (x : UInt64) : R.base.about x = blank x := by
  rw [about_eq]; rfl

theorem Run.stp {R : Run} (hids : R.Ids) {i j : Nat} (h : i ≤ j) : Step true true (R.st i) (R.st j) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact step_refl _ _ _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with e | e
    · rw [e]; exact step_refl _ _ _
    · rw [Run.st_succ]; exact step_trans (ih (by omega)) (step_apply _ _ (Run.inv hids j).since)

theorem Run.from_base {R : Run} (hids : R.Ids) (i : Nat) : Step true true R.base (R.st i) := by
  have h0 : Step true true R.base (R.st 0) := by
    rw [Run.st_zero]; exact step_up (step_parentReady _ _ _ _ rfl)
  exact step_trans h0 (Run.stp hids (Nat.zero_le i))

theorem Run.r0_le {R : Run} (hids : R.Ids) (i : Nat) : R.r0.slot ≤ (R.st i).root := (Run.from_base hids i).1

/-- A root at or past a slot above the start block: a block final at it or later. -/
theorem root_final {R : Run} (hids : R.Ids) {i : Nat} {s : UInt64} (hg : R.r0.slot < s) (hle : s ≤ (R.st i).root) :
    ∃ b, isFinal (R.sn i) b ∧ s ≤ b.slot := by
  rcases (Run.inv hids i).root with h | h
  · have : (R.st i).root = R.r0.slot := by rw [← h]
    rw [this] at hle; exact absurd hg (UInt64.not_lt.mpr hle)
  · exact ⟨_, h, hle⟩

theorem Run.sn_succ (R : Run) (i : Nat) : R.sn (i + 1) = (R.sn i).add (R.ev i) := by
  simp only [Run.sn, seenOf, Run.pre_succ, List.foldl_append]; rfl

theorem Run.sn_le (R : Run) {i j : Nat} (h : i ≤ j) : (R.sn i).le (R.sn j) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with e | e
    · rw [e]; exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
    · rw [Run.sn_succ]
      have a := ih (by omega)
      have b := le_add (R.sn j) (R.ev j)
      exact ⟨fun c hc => b.1 _ (a.1 _ hc), fun c hc => b.2.1 _ (a.2.1 _ hc), fun c hc => b.2.2 _ (a.2.2 _ hc)⟩

/-- A block the rules hold came in a block event before. -/
theorem held_src (R : Run) {i : Nat} {b q : Block} (h : (⟨b, q⟩ : Held) ∈ (R.sn i).held) :
    ∃ i' < i, ∃ n, R.ev i' = .block b q n := by
  induction i with
  | zero => simp [Run.sn, Run.pre, seenOf, Seen.none] at h
  | succ i ih =>
    rw [Run.sn_succ] at h
    cases hev : R.ev i with
    | block b' q' n =>
      rw [hev] at h
      simp only [Seen.add, List.mem_cons] at h
      rcases h with h | h
      · cases h; exact ⟨i, by omega, n, hev⟩
      · obtain ⟨i', hi', n', e⟩ := ih h; exact ⟨i', by omega, n', e⟩
    | certificate => rw [hev] at h; obtain ⟨i', hi', n', e⟩ := ih h; exact ⟨i', by omega, n', e⟩
    | weigh => rw [hev] at h; obtain ⟨i', hi', n', e⟩ := ih h; exact ⟨i', by omega, n', e⟩
    | stall => rw [hev] at h; obtain ⟨i', hi', n', e⟩ := ih h; exact ⟨i', by omega, n', e⟩
    | tick => rw [hev] at h; obtain ⟨i', hi', n', e⟩ := ih h; exact ⟨i', by omega, n', e⟩

/-- A certificate the rules were told of came in a certificate event before. -/
theorem cert_src (R : Run) {i : Nat} {k : UInt8} {x : UInt64} {id : ByteArray} (h : (k, x, id) ∈ (R.sn i).certs) :
    ∃ i' < i, ∃ n, R.ev i' = .certificate k x id n := by
  induction i with
  | zero => simp [Run.sn, Run.pre, seenOf, Seen.none] at h
  | succ i ih =>
    rw [Run.sn_succ] at h
    cases hev : R.ev i with
    | certificate k' x' id' n =>
      rw [hev] at h
      simp only [Seen.add, List.mem_cons] at h
      rcases h with h | h
      · cases h; exact ⟨i, by omega, n, hev⟩
      · obtain ⟨i', hi', n', e⟩ := ih h; exact ⟨i', by omega, n', e⟩
    | block => rw [hev] at h; obtain ⟨i', hi', n', e⟩ := ih h; exact ⟨i', by omega, n', e⟩
    | weigh => rw [hev] at h; obtain ⟨i', hi', n', e⟩ := ih h; exact ⟨i', by omega, n', e⟩
    | stall => rw [hev] at h; obtain ⟨i', hi', n', e⟩ := ih h; exact ⟨i', by omega, n', e⟩
    | tick => rw [hev] at h; obtain ⟨i', hi', n', e⟩ := ih h; exact ⟨i', by omega, n', e⟩

/-! ## What a record says was voted is among the acts -/

/-- For each slot after the root: a final vote, a fallback vote or a skip-fallback vote its record notes is
among the acts. -/
def Back (st : State) : Prop := ∀ x, st.root < x →
  ((st.about x).over = true → (⟨2, x, ByteArray.empty⟩ : Act) ∈ st.acts.toList) ∧
  (∀ id, has (st.about x).fallbacks id = true → (⟨4, x, id⟩ : Act) ∈ st.acts.toList) ∧
  ((st.about x).skipFallback = true → (⟨5, x, ByteArray.empty⟩ : Act) ∈ st.acts.toList)

theorem back_step {aS aO : Bool} {a b : State} (h : Step aS aO a b) (ha : Back a) : Back b := by
  intro x hx
  have hax : a.root < x := UInt64.lt_of_le_of_lt h.1 hx
  obtain ⟨_, B, _, _⟩ := h.2.2.2.2.2 x (UInt64.le_of_lt hx)
  obtain ⟨o, f, s⟩ := ha x hax
  have hac := h.2.2.2.1
  exact ⟨fun e => (B.over e).elim (fun e' => hac _ (o e')) id, fun i e => (B.fb i e).elim (fun e' => hac _ (f i e')) id,
    fun e => (B.sf e).elim (fun e' => hac _ (s e')) id⟩

theorem Run.back {R : Run} (hids : R.Ids) (i : Nat) : Back (R.st i) := by
  refine back_step (Run.from_base hids i) ?_
  intro x _
  rw [Run.base_about]
  refine ⟨fun e => absurd e (by simp [blank]), fun id e => absurd e ?_, fun e => absurd e (by simp [blank])⟩
  rw [has_eq]; simp [blank]

/-! ## The skip-fallback rule -/

theorem sfv_done (w : State) (s : UInt64) (hany : (w.about s).any = true) :
    s ≤ (w.skipFallbackVote s).root ∨ ((w.skipFallbackVote s).about s).skipFallback = true ∨
      ((w.skipFallbackVote s).about s).over = true := by
  unfold State.skipFallbackVote; dsimp only
  have ha : ((w.skipWindow s).about s).any = true := skipWindow_keeps _ _ _ hany
  split
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    rcases hc with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · rw [ha] at h; cases h
    · exact Or.inr (Or.inl h)
  · right; left
    rw [does_about, put_about_at _ { (w.skipWindow s).about s with skipFallback := true } s (about_slot _ _)]

/-- **The skip-fallback rule** (`LHonest.sfire`). The stake reported for a slot above the start block, in a
slot the validator voted in: if what voted to skip it, or for blocks other than the most voted for, is two
fifths (and the stakes reported add up to at most the total, as one vote per validator makes them), then
once the report is weighed the validator has voted to skip the slot (a skip or a skip-fallback vote), or
to finalize it, or holds a block final at it or later. -/
theorem skip_fire {R : Run} (hids : R.Ids) {j : Nat} {s : UInt64} {notar : Array (ByteArray × UInt64)}
    {skip total : UInt64} (hev : R.ev j = .weigh s notar skip total) (hg : R.r0.slot < s)
    (hv : Voted s (R.st j).acts.toList) (hT : total.toNat < 1152921504606846976)
    (hsum : skip.toNat + (stakes ⟨s, notar.toList, skip, total⟩).sum ≤ total.toNat)
    (hss : skipStake ⟨s, notar.toList, skip, total⟩) :
    ((⟨3, s, ByteArray.empty⟩ : Act) ∈ (R.st (j + 1)).acts.toList ∨
      (⟨5, s, ByteArray.empty⟩ : Act) ∈ (R.st (j + 1)).acts.toList ∨
      (⟨2, s, ByteArray.empty⟩ : Act) ∈ (R.st (j + 1)).acts.toList) ∨
    ∃ b, isFinal (R.sn (j + 1)) b ∧ s ≤ b.slot := by
  have e : R.st (j + 1) = (R.st j).weigh s notar skip total := by rw [Run.st_succ, hev]; rfl
  have hi := Run.inv hids j
  have hs := hi.since
  by_cases hle : s ≤ (R.st (j + 1)).root
  · exact Or.inr (root_final hids hg hle)
  have hlt1 : (R.st (j + 1)).root < s := UInt64.not_le.mp hle
  have stp : Step true false (R.st j) (R.st (j + 1)) := by rw [e]; exact step_weigh _ _ _ _ _ hs
  have hlt : (R.st j).root < s := UInt64.lt_of_le_of_lt stp.1 hlt1
  have hany : ((R.st j).about s).any = true := by
    obtain ⟨v, hv, he, hk⟩ := hv; exact (hi.unmarked hlt hv he).any hk
  have hrec := hi.about s
  by_cases hsk : ((R.st j).about s).skipped = true
  · left; left
    have := hrec.skipped hsk; rw [about_slot] at this; exact stp.2.2.2.1 _ this
  have hvt : ((R.st j).about s).voted.size ≠ 0 := by
    unfold Slot.any at hany; simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hany
    rcases hany with h | h
    · exact h
    · exact absurd h hsk
  have hsplit := split_of ((R.st j).about s) s notar skip total hT hsum hss
  have hc : (((R.st j).about s).voted.size != 0 && split (safeBlocks ((R.st j).about s) s notar skip total) skip total) = true := by
    rw [hsplit]; simpa using hvt
  rw [weigh_eq _ _ _ _ _ hlt hany hss.1 hT, if_pos hc] at e
  generalize hW : (R.st j).withSafe s (safeBlocks ((R.st j).about s) s notar skip total).2.2 = W at e
  have stW : Step true false (R.st j) W := by
    rw [← hW]; exact step_withSafe _ _ _ (safe_sup _ _ _ _ _) hs
  have stS := step_skipFallbackVote W s (step_since stW hs)
  rw [← e] at stS
  have hWr : W.root < s := UInt64.lt_of_le_of_lt stS.1 hlt1
  have hanyW : (W.about s).any = true := (stW.2.2.2.2.2 s (UInt64.le_of_lt hWr)).1.any hany
  have hB := Run.back hids (j + 1) s hlt1
  rcases sfv_done W s hanyW with h | h | h
  · rw [← e] at h; exact absurd h hle
  · rw [← e] at h; exact Or.inl (Or.inr (Or.inl (hB.2.2 h)))
  · rw [← e] at h; exact Or.inl (Or.inr (Or.inr (hB.1 h)))


/-! ## Blocks found safe: each has its fallback vote, or waits for its block, its parent's certificate or a
slot from it on known final -/

/-- `p` can be built on as `certifiedParent` sees it: certified (or the start block, while it is the root),
with the root at most at its slot. -/
def CertOk (r0 : Block) (st : State) (p : Block) : Prop :=
  st.root ≤ p.slot ∧ (p ∈ (st.about p.slot).certified.toList ∨ (p = r0 ∧ st.root = r0.slot))

/-- What block `b`, found safe in slot `x`, needs for its fallback vote when `x` is not the first slot of its
window: no slot from `x` on known final, and `b` held, built on a parent that can be built on. -/
def FbReady (r0 : Block) (st : State) (x : UInt64) (b : Block) : Prop :=
  st.finalTop < x ∧ ∃ p, (⟨b, p⟩ : Held) ∈ (st.about x).held.toList ∧ CertOk r0 st p

/-- Slot `x`'s record notes a fallback vote for `b`, or a final vote. -/
def FbDone (st : State) (x : UInt64) (b : Block) : Prop :=
  has (st.about x).fallbacks b.id = true ∨ (st.about x).over = true

/-- Every block found safe after the root has its fallback vote, or is in a later slot of its window and
does not yet have what it needs. -/
def SW (r0 : Block) (st : State) : Prop :=
  ∀ x, st.root < x → ∀ b ∈ (st.about x).safe.toList, FbDone st x b ∨ (¬ opens x ∧ ¬ FbReady r0 st x b)

/-- Blocks found safe are of their record's slot, which was voted in. -/
def Str (st : State) : Prop :=
  ∀ x, st.root < x → ∀ b ∈ (st.about x).safe.toList, b.slot = x ∧ (st.about x).any = true

def RZ (r0 : Block) (st : State) : Prop := st.root = r0.slot → st.rootId = r0.id

theorem done_step {aS aO : Bool} {a b : State} (h : Step aS aO a b) {x : UInt64} (hx : b.root ≤ x) {c : Block}
    (hd : FbDone a x c) : FbDone b x c := by
  obtain ⟨F, _, _, _⟩ := h.2.2.2.2.2 x hx
  rcases hd with hd | hd
  · exact Or.inl (F.fb _ hd)
  · exact Or.inr (F.over hd)

theorem certOk_back {aS : Bool} {r0 : Block} {a b : State} (h : Step aS false a b) (hr0 : r0.slot ≤ a.root)
    {p : Block} (hc : CertOk r0 b p) : CertOk r0 a p := by
  obtain ⟨hle, hc⟩ := hc
  refine ⟨UInt64.le_trans h.1 hle, ?_⟩
  rcases hc with hc | ⟨e, er⟩
  · exact Or.inl (((h.2.2.2.2.2 p.slot hle).2.2.2 rfl).2 _ hc)
  · exact Or.inr ⟨e, UInt64.le_antisymm (by rw [← er]; exact h.1) hr0⟩

theorem ready_back {aS : Bool} {r0 : Block} {a b : State} (h : Step aS false a b) (hr0 : r0.slot ≤ a.root)
    {x : UInt64} (hx : b.root ≤ x) {c : Block} (hr : FbReady r0 b x c) : FbReady r0 a x c := by
  obtain ⟨ht, p, hh, hc⟩ := hr
  exact ⟨UInt64.lt_of_le_of_lt h.2.2.2.2.1 ht, p, ((h.2.2.2.2.2 x hx).2.2.2 rfl).1 _ hh, certOk_back h hr0 hc⟩

theorem str_step {aO : Bool} {a b : State} (h : Step false aO a b) (ha : Str a) : Str b := by
  intro x hx c hc
  obtain ⟨F, _, S, _⟩ := h.2.2.2.2.2 x (UInt64.le_of_lt hx)
  obtain ⟨e, hany⟩ := ha x (UInt64.lt_of_le_of_lt h.1 hx) c (S rfl c hc)
  exact ⟨e, F.any hany⟩

theorem sw_step {r0 : Block} {a b : State} (h : Step false false a b) (hr0 : r0.slot ≤ a.root) (ha : SW r0 a) :
    SW r0 b := by
  intro x hx c hc
  have hx' := UInt64.le_of_lt hx
  obtain ⟨_, _, S, _⟩ := h.2.2.2.2.2 x hx'
  rcases ha x (UInt64.lt_of_le_of_lt h.1 hx) c (S rfl c hc) with hd | ⟨ho, hn⟩
  · exact Or.inl (done_step h hx' hd)
  · exact Or.inr ⟨ho, fun hr => hn (ready_back h hr0 hx' hr)⟩

theorem rz_step {aS aO : Bool} {r0 : Block} {a b : State} (h : Step aS aO a b) (hr0 : r0.slot ≤ a.root)
    (ha : RZ r0 a) : RZ r0 b := by
  intro e
  have e1 : a.root = b.root := UInt64.le_antisymm h.1 (by rw [e]; exact hr0)
  rw [h.2.1 e1]; exact ha (e1.trans e)

theorem nf_root (st : State) (b : Block) : (st.notarFallback b).root = st.root := by
  unfold State.notarFallback; split
  · rfl
  · dsimp only; split
    · exact skipWindow_root _ _
    · rw [does_root, put_root, skipWindow_root]

theorem wants_root (st : State) (b : Block) : (st.wants b).root = st.root := by
  unfold State.wants; split
  · rfl
  · exact does_root _ _ _ _

theorem nf_done (u : State) (b : Block) (hx : u.root < b.slot) (ha : (u.about b.slot).any = true) :
    FbDone (u.notarFallback b) b.slot b := by
  unfold State.notarFallback
  rw [if_neg (UInt64.not_le.mpr hx)]
  dsimp only
  have ha' := skipWindow_keeps u b.slot b.slot ha
  split
  · rename_i hc
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with (h | h) | h
    · exact Or.inr h
    · rw [ha'] at h; cases h
    · exact Or.inl h
  · left
    rw [does_about, put_about_at _ { (u.skipWindow b.slot).about b.slot with
      fallbacks := ((u.skipWindow b.slot).about b.slot).fallbacks.push b.id } b.slot (about_slot _ _)]
    exact has_push_self _ _

theorem certifiedParent_of {r0 : Block} {s F : State} (h : Step false false s F) (hr0 : r0.slot ≤ s.root)
    (hrz : RZ r0 s) {p : Block} (hc : CertOk r0 F p) : s.certifiedParent p = true := by
  obtain ⟨_, hc'⟩ := certOk_back h hr0 hc
  unfold State.certifiedParent
  rcases hc' with hc' | ⟨e, er⟩
  · rw [(among_iff' _ _).mpr hc', Bool.or_true]
  · subst e; rw [er, hrz er]; simp

theorem same_self (b : Block) : b.same b = true := by simp [Block.same]

theorem not_opens_of {x : UInt64} (h : ¬ ((x % 4 == 0 || x == 1) = true)) : ¬ opens x := by
  intro ho; apply h; rcases ho with e | e <;> simp [e]

/-- A loop whose every step goes on, with an invariant on the elements gone through. -/
theorem forIn_pre {α β : Type} (P : List α → β → Prop) (G : β → Prop) (l : List α) (init : β)
    (f : α → β → Id (ForInStep β))
    (hf : ∀ q a b, a ∈ l → P q b → ∃ c, f a b = pure (ForInStep.yield c) ∧ P (q ++ [a]) c) (h0 : P [] init)
    (hend : ∀ c, P l c → G c) : G (forIn (m := Id) l init f) := by
  suffices H : ∀ (k pre : List α) (init : β), (∀ x ∈ k, x ∈ l) → P pre init →
      P (pre ++ k) (forIn (m := Id) k init f) from hend _ (H l [] init (fun _ h => h) h0)
  intro k
  induction k with
  | nil => intro pre init _ h0; rw [List.append_nil]; exact h0
  | cons a rest ih =>
    intro pre init hk h0
    rw [List.forIn_cons]
    obtain ⟨c, hc, hP⟩ := hf pre a init (hk a (by simp)) h0
    rw [hc]
    have := ih (pre ++ [a]) c (fun x hx => hk x (by simp [hx])) hP
    rw [List.append_assoc, List.singleton_append] at this
    exact this

theorem holds_eq (r : Slot) (b : Block) : r.holds b = r.held.toList.any (fun h => h.block.same b) := by
  unfold Slot.holds
  rw [← Array.forIn_toList]
  induction r.held.toList with
  | nil => simp
  | cons x rest ih =>
    by_cases hx : x.block.same b = true
    · simp [hx]
    · have hb : x.block.same b = false := by simpa using hx
      simp [hb] at ih ⊢
      exact ih

theorem holds_mem (r : Slot) (b : Block) (h : r.holds b = true) : ∃ q, (⟨b, q⟩ : Held) ∈ r.held.toList := by
  rw [holds_eq, List.any_eq_true] at h
  obtain ⟨x, hx, e⟩ := h
  have e' := same_eq e
  refine ⟨x.parent, ?_⟩
  rw [← e']; exact hx

theorem waitsSafe_eq (st : State) : st.waitsSafe = st.slots.toList.any (fun r => r.safe.size != 0) := by
  unfold State.waitsSafe
  rw [← Array.forIn_toList]
  induction st.slots.toList with
  | nil => simp
  | cons x rest ih =>
    rw [List.forIn_cons, List.any_cons]
    dsimp only
    cases hx : (x.safe.size != 0)
    · rw [Bool.false_or, ← ih]; rfl
    · rfl

theorem sw_of_empty {r0 : Block} (st : State) (h : st.waitsSafe = false) : SW r0 st := by
  intro x _ b hb
  exfalso
  rw [waitsSafe_eq] at h
  rcases about_mem st x with e | e
  · rw [e] at hb; simp [blank] at hb
  · have h0 := List.any_eq_false.mp h _ e
    have h1 := List.length_pos_of_mem hb
    rw [Array.length_toList] at h1
    rw [bne_iff_ne, ne_eq, Classical.not_not] at h0
    omega

/-- What `trySafe` leaves for a block `b` found safe in slot `x`: its fallback vote noted; or `x` is not the
first slot of its window and `b` cannot have what it needs in any state reached with the same root. -/
def TQ (r0 : Block) (s : State) (x : UInt64) (b : Block) : Prop :=
  FbDone s x b ∨ (¬ opens x ∧ ∀ F, Step false false s F → F.root = s.root → ¬ FbReady r0 F x b)

theorem tq_step {r0 : Block} {s s' : State} (h : Step false false s s') (hr : s'.root = s.root) {x : UInt64}
    (hx : s'.root ≤ x) {b : Block} (hq : TQ r0 s x b) : TQ r0 s' x b := by
  rcases hq with hd | ⟨ho, hn⟩
  · exact Or.inl (done_step h hx hd)
  · exact Or.inr ⟨ho, fun F hF hFr => hn F (step_trans h hF) (hFr.trans hr)⟩

def Pout (r0 : Block) (st0 : State) (q : List Slot) (s : State) : Prop :=
  Step false false st0 s ∧ s.root = st0.root ∧
    ∀ r ∈ q, r = st0.about r.slot → st0.root < r.slot → ∀ b ∈ r.safe.toList, TQ r0 s r.slot b

def Pin (r0 : Block) (st0 : State) (q : List Slot) (r : Slot) (qb : List Block) (s : State) : Prop :=
  Pout r0 st0 q s ∧ (r = st0.about r.slot → st0.root < r.slot → ∀ b ∈ qb, TQ r0 s r.slot b)

def PH (r0 : Block) (u : State) (r : Slot) (C : Prop) (b : Block) (qh : List Held) (p : State × Bool) : Prop :=
  Step false false u p.1 ∧ p.1.root = u.root ∧
    (C → FbDone p.1 r.slot b ∨ ∀ h ∈ qh, h.block = b → ∀ F, Step false false p.1 F → F.root = p.1.root →
      ¬ CertOk r0 F h.parent)

theorem pin_step {r0 : Block} {st0 : State} {q : List Slot} {r : Slot} {qb : List Block} {b : Block} {u u' : State}
    (hP : Pin r0 st0 q r qb u) (h : Step false false u u') (hr : u'.root = u.root)
    (hb : r = st0.about r.slot → st0.root < r.slot → TQ r0 u' r.slot b) : Pin r0 st0 q r (qb ++ [b]) u' := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hP
  have hr' : u'.root = st0.root := hr.trans h2
  refine ⟨⟨step_trans h1 h, hr', fun r' hr1 e lt b' hb' => ?_⟩, fun e lt b' hb' => ?_⟩
  · exact tq_step h hr (by rw [hr']; exact UInt64.le_of_lt lt) (h3 r' hr1 e lt b' hb')
  · rcases List.mem_append.mp hb' with hb' | hb'
    · exact tq_step h hr (by rw [hr']; exact UInt64.le_of_lt lt) (h4 e lt b' hb')
    · simp at hb'; subst hb'; exact hb e lt

/-- **What `trySafe` does.** After it, every block found safe after the root has its fallback vote, or is in a
later slot of its window and does not have what it needs. -/
theorem trySafe_sw {r0 : Block} (st0 : State) (hs : st0.since = 0) (hstr : Str st0) (hr0 : r0.slot ≤ st0.root)
    (hrz : RZ r0 st0) : SW r0 st0.trySafe := by
  unfold State.trySafe
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_pre (Pout r0 st0) (SW r0) _ _ _ ?_ ⟨step_refl _ _ _, rfl, fun r hr => absurd hr (by simp)⟩ ?_
  · intro q r s _ hPs
    refine ⟨_, rfl, ?_⟩
    rw [← Array.forIn_toList]
    refine forIn_pre (Pin r0 st0 q r) (Pout r0 st0 (q ++ [r])) _ _ _ ?_ ⟨hPs, fun _ _ b hb => absurd hb (by simp)⟩ ?_
    · intro qb b u hb hPu
      have hPu' := hPu
      obtain ⟨⟨hs1, hr1, _⟩, _⟩ := hPu'
      have hsu := step_since hs1 hs
      -- under the record's conditions, `b` is of `r`'s slot, which was voted in
      have hcond : r = st0.about r.slot → st0.root < r.slot → b.slot = r.slot ∧ (u.about b.slot).any = true := by
        intro e lt
        have hb0 : b ∈ (st0.about r.slot).safe.toList := by rw [← e]; exact hb
        obtain ⟨hsl, hany⟩ := hstr r.slot lt b hb0
        refine ⟨hsl, ?_⟩
        rw [hsl]
        exact (hs1.2.2.2.2.2 r.slot (by rw [hr1]; exact UInt64.le_of_lt lt)).1.any hany
      split
      · -- the first slot of a window: the fallback vote at once
        refine ⟨_, rfl, pin_step hPu (step_notarFallback _ _ hsu) (nf_root _ _) fun e lt => Or.inl ?_⟩
        obtain ⟨hsl, hany⟩ := hcond e lt
        rw [← hsl]
        exact nf_done u b (by rw [hr1, hsl]; exact lt) hany
      · rename_i hno
        split
        · rename_i hft
          rw [← Array.forIn_toList]
          have inner := forIn_pre (PH r0 u r (r = st0.about r.slot ∧ st0.root < r.slot) b)
            (PH r0 u r (r = st0.about r.slot ∧ st0.root < r.slot) b r.held.toList) r.held.toList (u, false)
            (fun h p => if h.block.same b = true then
                if p.fst.certifiedParent h.parent = true then pure (ForInStep.yield (p.fst.notarFallback b, true))
                else pure (ForInStep.yield (p.fst, true))
              else pure (ForInStep.yield (p.fst, p.snd)))
            (by
              intro qh hd p _ hPH
              obtain ⟨hs2, hr2, hd2⟩ := hPH
              split
              · rename_i hsame
                split
                · rename_i hcp
                  refine ⟨_, rfl, step_trans hs2 (step_notarFallback _ _ (step_since hs2 hsu)),
                    by rw [nf_root]; exact hr2, fun C => Or.inl ?_⟩
                  obtain ⟨hsl, hany⟩ := hcond C.1 C.2
                  have hany' : (p.1.about b.slot).any = true :=
                    (hs2.2.2.2.2.2 b.slot (by rw [hr2, hsl, hr1]; exact UInt64.le_of_lt C.2)).1.any hany
                  rw [← hsl]
                  exact nf_done p.1 b (by rw [hr2, hr1, hsl]; exact C.2) hany'
                · rename_i hcp
                  refine ⟨_, rfl, hs2, hr2, fun C => ?_⟩
                  rcases hd2 C with hd2 | hd2
                  · exact Or.inl hd2
                  · right
                    intro h' hh' hb' F hF hFr hcF
                    rcases List.mem_append.mp hh' with hh' | hh'
                    · exact hd2 h' hh' hb' F hF hFr hcF
                    · simp at hh'; subst hh'
                      have hrz' := rz_step hs1 hr0 hrz
                      have hrz'' := rz_step hs2 (by rw [hr1]; exact hr0) hrz'
                      exact hcp (certifiedParent_of hF (by rw [hr2, hr1]; exact hr0) hrz'' hcF)
              · rename_i hsame
                refine ⟨_, rfl, hs2, hr2, fun C => ?_⟩
                rcases hd2 C with hd2 | hd2
                · exact Or.inl hd2
                · right
                  intro h' hh' hb'
                  rcases List.mem_append.mp hh' with hh' | hh'
                  · exact hd2 h' hh' hb'
                  · simp at hh'; subst hh'; rw [hb'] at hsame; exact absurd (same_self b) hsame)
            ⟨step_refl _ _ _, rfl, fun _ => Or.inr (fun _ hh => absurd hh (by simp))⟩ (fun _ h => h)
          generalize forIn (m := Id) r.held.toList (u, false) _ = res at inner ⊢
          obtain ⟨hs3, hr3, hd3⟩ := inner
          -- what the held blocks leave for `b`
          have hq : r = st0.about r.slot → st0.root < r.slot → TQ r0 res.1 r.slot b := by
            intro e lt
            rcases hd3 ⟨e, lt⟩ with hd | hd
            · exact Or.inl hd
            · refine Or.inr ⟨fun ho => not_opens_of hno ((hcond e lt).1 ▸ ho), fun F hF hFr hR => ?_⟩
              obtain ⟨_, p, hhF, hcF⟩ := hR
              have hst : Step false false st0 F := step_trans hs1 (step_trans hs3 hF)
              have hFr' : F.root = st0.root := hFr.trans (hr3.trans hr1)
              have hh0 : (⟨b, p⟩ : Held) ∈ r.held.toList := by
                rw [e]
                exact ((hst.2.2.2.2.2 r.slot (by rw [hFr']; exact UInt64.le_of_lt lt)).2.2.2 rfl).1 _ hhF
              exact hd ⟨b, p⟩ hh0 rfl F hF hFr hcF
          show ∃ c, (if (!res.snd) = true then pure (ForInStep.yield (res.fst.wants b))
            else pure (ForInStep.yield res.fst) : Id _) = pure (ForInStep.yield c) ∧ _
          split
          · have hw := step_wants res.1 b
            refine ⟨_, rfl, pin_step hPu (step_trans hs3 hw) ((wants_root _ _).trans hr3) fun e lt => ?_⟩
            exact tq_step hw (wants_root _ _) (by rw [wants_root, hr3, hr1]; exact UInt64.le_of_lt lt) (hq e lt)
          · exact ⟨_, rfl, pin_step hPu hs3 hr3 hq⟩
        · rename_i hft
          refine ⟨_, rfl, pin_step hPu (step_refl _ _ _) rfl fun e lt => Or.inr ⟨?_, fun F hF _ hR => ?_⟩⟩
          · exact fun ho => not_opens_of hno ((hcond e lt).1 ▸ ho)
          · have h1 : b.slot ≤ u.finalTop := UInt64.not_lt.mp hft
            have h2 := UInt64.le_trans h1 hF.2.2.2.2.1
            rw [(hcond e lt).1] at h2
            exact UInt64.not_lt.mpr h2 hR.1
    · intro c ⟨⟨hc1, hc2, hc3⟩, hc4⟩
      refine ⟨hc1, hc2, fun r' hr' => ?_⟩
      rcases List.mem_append.mp hr' with hr' | hr'
      · exact hc3 r' hr'
      · simp at hr'; subst hr'; exact hc4
  · intro c ⟨hc1, hc2, hc3⟩ x hx b hb
    rw [hc2] at hx
    have hb0 : b ∈ (st0.about x).safe.toList :=
      (hc1.2.2.2.2.2 x (by rw [hc2]; exact UInt64.le_of_lt hx)).2.2.1 rfl b hb
    rcases about_mem st0 x with e | e
    · rw [e] at hb0; simp [blank] at hb0
    · have hq := hc3 _ e (about_about st0 x).symm (by rw [about_slot]; exact hx) b hb0
      rw [about_slot] at hq
      rcases hq with hd | ⟨ho, hn⟩
      · exact Or.inl hd
      · exact Or.inr ⟨ho, hn c (step_refl _ _ _) rfl⟩


/-! ## Along the run, through each event -/

/-- What holds of a state apart from `SW`. -/
def Wb (r0 : Block) (st : State) : Prop := Str st ∧ r0.slot ≤ st.root ∧ RZ r0 st ∧ st.since = 0

def W (r0 : Block) (st : State) : Prop := SW r0 st ∧ Wb r0 st

theorem wb_step {aO : Bool} {r0 : Block} {a b : State} (h : Step false aO a b) (ha : Wb r0 a) : Wb r0 b :=
  ⟨str_step h ha.1, UInt64.le_trans ha.2.1 h.1, rz_step h ha.2.1 ha.2.2.1, step_since h ha.2.2.2⟩

theorem w_ff {r0 : Block} {a b : State} (h : Step false false a b) (ha : W r0 a) : W r0 b :=
  ⟨sw_step h ha.2.2.1 ha.1, wb_step h ha.2⟩

theorem w_trySafe {r0 : Block} {st : State} (ha : Wb r0 st) : W r0 st.trySafe :=
  ⟨trySafe_sw st ha.2.2.2 ha.1 ha.2.1 ha.2.2.1, wb_step (step_trySafe _ ha.2.2.2) ha⟩

theorem w_safeAgain {r0 : Block} {st : State} (ha : Wb r0 st) : W r0 st.safeAgain := by
  unfold State.safeAgain; split
  · exact w_trySafe ha
  · rename_i hw; exact ⟨sw_of_empty _ (by simpa using hw), ha⟩

theorem w_certifiedAbove {r0 : Block} (st : State) (b : Block) (now floor : UInt64) (ha : W r0 st) :
    W r0 (st.certifiedAbove b now floor) := by
  have hs := ha.2.2.2.2
  unfold State.certifiedAbove
  dsimp only
  split
  · exact ha
  · have h0 : Step false true st (st.put { st.about b.slot with certified := (st.about b.slot).certified.push b }) := by
      apply step_put
      · rw [about_about]
        exact ⟨fun h => h, fun h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => by simp [h]⟩
      · rw [about_about]; exact ⟨Or.inl, fun _ => Or.inl, Or.inl⟩
      · intro _; rw [about_about]; exact fun _ h => h
      · intro e; cases e
    have h1 := step_trans h0 (step_up (step_spread _ (b.slot + 1)
      ((Array.emptyWithCapacity 1 : Array Block).push b) now (step_since h0 hs)))
    generalize (st.put { st.about b.slot with certified := (st.about b.slot).certified.push b }).spread (b.slot + 1)
      ((Array.emptyWithCapacity 1 : Array Block).push b) now = s at h1 ⊢
    have hb := wb_step h1 ha.2
    split
    · exact w_trySafe hb
    · rename_i hw; exact ⟨sw_of_empty _ (by simpa using hw), hb⟩

theorem w_certifiedBlock {r0 : Block} (st : State) (b : Block) (now : UInt64) (ha : W r0 st) :
    W r0 (st.certifiedBlock b now) :=
  w_certifiedAbove _ _ _ _ ha

theorem w_withSafe {r0 : Block} (st : State) (slot : UInt64) (safe : Array Block)
    (hnew : ∀ b ∈ safe.toList, b ∈ (st.about slot).safe.toList ∨ b.slot = slot)
    (hany : (st.about slot).any = true) (ha : W r0 st) : W r0 (st.withSafe slot safe) := by
  unfold State.withSafe; dsimp only; split
  · apply w_trySafe
    refine ⟨?_, by rw [put_root]; exact ha.2.2.1,
      fun e => by rw [put_rootId]; exact ha.2.2.2.1 (by rw [put_root] at e; exact e),
      by rw [put_since]; exact ha.2.2.2.2⟩
    intro x hx c hc
    rw [put_root] at hx
    by_cases e : x = slot
    · subst e
      rw [put_about_at _ { st.about x with safe := safe } _ (about_slot _ _)] at hc ⊢
      refine ⟨?_, hany⟩
      rcases hnew c hc with h | h
      · exact (ha.2.1 x hx c h).1
      · exact h
    · rw [put_about_other _ _ _ (by rw [about_slot]; exact e)] at hc ⊢
      exact ha.2.1 x hx c hc
  · exact ha

theorem w_weigh {r0 : Block} (st : State) (s : UInt64) (notar : Array (ByteArray × UInt64)) (skip total : UInt64)
    (ha : W r0 st) : W r0 (st.weigh s notar skip total) := by
  unfold State.weigh; dsimp only; split
  · exact ha
  · rename_i hg
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq, not_or] at hg
    obtain ⟨⟨⟨_, hany⟩, _⟩, hT⟩ := hg
    have hT' : total.toNat < 1152921504606846976 := by
      have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hT); simp at this; omega
    have hnew : ∀ b ∈ (safeBlocks (st.about s) s notar skip total).2.2.toList,
        b ∈ (st.about s).safe.toList ∨ b.slot = s := by
      intro b hb
      rw [safeBlocks_eq] at hb
      rcases (sb_loop (st.about s) s skip total hT' notar.toList (0, 0, (st.about s).safe) (by simp)).2.2 b hb with
        h | ⟨x, _, e, _⟩
      · exact Or.inl h
      · exact Or.inr (by rw [e])
    have h1 := w_withSafe st s _ hnew (by simpa using hany) ha
    split
    · exact w_ff (step_skipFallbackVote _ _ h1.2.2.2.2) h1
    · exact h1

theorem w_block {r0 : Block} (st : State) (b p : Block) (now : UInt64) (ha : W r0 st) : W r0 (st.block b p now) := by
  unfold State.block; split
  · exact ha
  · have hs := ha.2.2.2.2
    have h1 := step_hold st b p
    have h2 := step_trans h1 (step_up (step_notarizeHeld _ b p (step_since h1 hs)))
    have h3 := w_safeAgain (wb_step h2 ha.2)
    exact w_ff (step_settle _ _ _ h3.2.2.2.2) h3

theorem w_certificate {r0 : Block} (st0 : State) (kind : UInt8) (slot : UInt64) (bid : ByteArray) (now : UInt64)
    (ha : W r0 st0) : W r0 (st0.certificate kind slot bid now) := by
  have hs := ha.2.2.2.2
  unfold State.certificate
  simp only [Id.run]
  split
  · exact ha
  · split
    · -- 10
      split
      · exact w_certifiedBlock _ _ _ (w_ff (step_wants st0 ⟨slot, bid⟩) ha)
      · exact w_certifiedBlock _ _ _ ha
    · split
      · -- 9
        split
        · exact ha
        · have h1 : Step false false st0 (st0.put { st0.about slot with
              notarized := (st0.about slot).notarized.push ⟨slot, bid⟩ }) :=
            step_put_same _ _ _ (about_about _ _) (fun h => h) rfl rfl rfl rfl rfl rfl
          have h2 := step_trans h1 (step_tryFinal _ ⟨slot, bid⟩ (step_since h1 hs))
          have h3 := step_trans h2 (step_wants _ ⟨slot, bid⟩)
          have h4 := w_certifiedBlock _ ⟨slot, bid⟩ now (w_ff h3 ha)
          split
          · exact w_ff (step_finalized _ _ _ h4.2.2.2.2) h4
          · exact h4
      · split
        · -- 7
          split
          · exact ha
          · rw [← Array.forIn_toList]
            have h1 : Step false false st0 (st0.put { st0.about slot with finalCert := true }) :=
              step_put_same _ _ _ (about_about _ _) (fun h => h) rfl rfl rfl rfl rfl rfl
            refine w_ff (forIn_value (fun s => Step false false st0 s) _ _ _ ?_ h1) ha
            intro x s hs1
            exact step_trans hs1 (step_finalized _ _ _ (step_since hs1 hs))
        · split
          · -- 8
            exact w_certifiedAbove _ _ _ _ (w_ff (step_finalized st0 ⟨slot, bid⟩ now hs) ha)
          · split
            · have h1 : Step false false st0 (st0.put { st0.about slot with skipCert := true }) :=
                step_put_same _ _ _ (about_about _ _) (fun h => h) rfl rfl rfl rfl rfl rfl
              exact w_ff (step_trans h1 (step_spread _ _ _ _ (step_since h1 hs))) ha
            · exact ha

theorem w_apply {r0 : Block} (st : State) (e : Event) (ha : W r0 st) : W r0 (e.apply st) := by
  cases e with
  | block b p now => exact w_block _ _ _ _ ha
  | certificate k s id now => exact w_certificate _ _ _ _ _ ha
  | weigh s notar skip total => exact w_weigh _ _ _ _ _ ha
  | stall f => exact w_ff (step_stall _ _) ha
  | tick now => exact w_ff (step_tick _ _) ha

theorem Run.w (R : Run) (i : Nat) : W R.r0 (R.st i) := by
  induction i with
  | zero =>
    rw [Run.st_zero]
    have hb : W R.r0 R.base :=
      ⟨fun x _ b hb => by rw [Run.base_about] at hb; simp [blank] at hb,
        fun x _ b hb => by rw [Run.base_about] at hb; simp [blank] at hb, UInt64.le_refl _, fun _ => rfl, rfl⟩
    exact w_ff (step_parentReady _ _ _ _ rfl) hb
  | succ i ih => rw [Run.st_succ]; exact w_apply _ _ ih


/-! ## What a report, a block and a certificate leave in the records -/

theorem withSafe_mem (st : State) (slot : UInt64) (safe : Array Block) (hs : st.since = 0) {b : Block}
    (hb : b ∈ safe.toList) (hext : ∃ ex, safe.toList = (st.about slot).safe.toList ++ ex)
    (hle : (st.withSafe slot safe).root ≤ slot) : b ∈ ((st.withSafe slot safe).about slot).safe.toList := by
  unfold State.withSafe at hle ⊢; dsimp only at hle ⊢; split
  · rename_i hne
    rw [if_pos hne] at hle
    have hP : b ∈ ((st.put { st.about slot with safe := safe }).about slot).safe.toList := by
      rw [put_about_at _ { st.about slot with safe := safe } _ (about_slot _ _)]; exact hb
    have h1 := step_trySafe (st.put { st.about slot with safe := safe }) (by rw [put_since]; exact hs)
    exact (h1.2.2.2.2.2 slot hle).1.safe _ hP
  · rename_i hne
    obtain ⟨ex, hex⟩ := hext
    have hsz : safe.size = (st.about slot).safe.size := by simpa using hne
    have hl := congrArg List.length hex
    cases ex with
    | nil => rw [hex, List.append_nil] at hb; exact hb
    | cons y ys =>
      rw [List.length_append, Array.length_toList, Array.length_toList, hsz] at hl
      simp only [List.length_cons] at hl; omega

/-- **A report weighed**: the block it finds safe to notarize, in a slot above the start block that was voted in
(not for it), is among the blocks found safe; or the validator voted for it, or the root is at or past the slot. -/
theorem at_report {R : Run} (hids : R.Ids) {j : Nat} {s : UInt64} {notar : Array (ByteArray × UInt64)}
    {skip total : UInt64} {h : ByteArray} (hev : R.ev j = .weigh s notar skip total)
    (hv : Voted s (R.st j).acts.toList) (hT : total.toNat < 1152921504606846976) (hsk : skip.toNat ≤ total.toNat)
    (hh : h.size ≠ 0) (hstake : notarStake ⟨s, notar.toList, skip, total⟩ h) :
    (⟨1, s, h⟩ : Act) ∈ (R.st (j + 1)).acts.toList ∨ s ≤ (R.st (j + 1)).root ∨
      (⟨s, h⟩ : Block) ∈ ((R.st (j + 1)).about s).safe.toList := by
  have e : R.st (j + 1) = (R.st j).weigh s notar skip total := by rw [Run.st_succ, hev]; rfl
  have hi := Run.inv hids j
  have hs := hi.since
  by_cases hle : s ≤ (R.st (j + 1)).root
  · exact Or.inr (Or.inl hle)
  have hlt1 : (R.st (j + 1)).root < s := UInt64.not_le.mp hle
  have stp : Step true false (R.st j) (R.st (j + 1)) := by rw [e]; exact step_weigh _ _ _ _ _ hs
  have hlt : (R.st j).root < s := UInt64.lt_of_le_of_lt stp.1 hlt1
  have hany : ((R.st j).about s).any = true := by
    obtain ⟨v, hv, he, hk⟩ := hv; exact (hi.unmarked hlt hv he).any hk
  by_cases hvh : ((R.st j).about s).voted = h
  · left
    have := (hi.about s).voted (by rw [hvh]; exact hh)
    rw [about_slot, hvh] at this
    exact stp.2.2.2.1 _ this
  right; right
  obtain ⟨hT0, x, hx, hxh, hen⟩ := hstake
  have hc := cond_of_enough ((R.st j).about s) skip total x hT hsk (by rw [hxh]; exact hvh) hen
  have hm := sb_mem ((R.st j).about s) s skip total notar.toList (0, 0, ((R.st j).about s).safe) x hx hc
  rw [← safeBlocks_eq, hxh] at hm
  rw [weigh_eq _ _ _ _ _ hlt hany hT0 hT] at e
  obtain ⟨ex, hex⟩ := sb_ext ((R.st j).about s) s skip total notar.toList (0, 0, ((R.st j).about s).safe)
  rw [← safeBlocks_eq] at hex
  generalize safeBlocks ((R.st j).about s) s notar skip total = f at hm hex e
  have hWs : Step true false (R.st j) ((R.st j).withSafe s f.2.2) :=
    step_withSafe _ _ _ (fun b hb => by rw [hex]; exact List.mem_append_left _ hb) hs
  have hW : Step false false ((R.st j).withSafe s f.2.2) (R.st (j + 1)) := by
    rw [e]; split
    · exact step_skipFallbackVote _ _ (step_since hWs hs)
    · exact step_refl _ _ _
  have hm' := withSafe_mem (R.st j) s f.2.2 hs hm ⟨ex, hex⟩
    (UInt64.le_of_lt (UInt64.lt_of_le_of_lt hW.1 hlt1))
  exact (hW.2.2.2.2.2 s (UInt64.le_of_lt hlt1)).1.safe _ hm'

theorem hold_mem (st : State) (b p : Block) : ∃ q, (⟨b, q⟩ : Held) ∈ ((st.hold b p).about b.slot).held.toList ∧
    (q = p ∨ (⟨b, q⟩ : Held) ∈ (st.about b.slot).held.toList) := by
  unfold State.hold; dsimp only; split
  · rename_i hh; obtain ⟨q, hq⟩ := holds_mem _ _ hh; exact ⟨q, hq, Or.inr hq⟩
  · refine ⟨p, ?_, Or.inl rfl⟩
    rw [put_about_at _ { st.about b.slot with held := (st.about b.slot).held.push ⟨b, p⟩ } _ (about_slot _ _)]
    simp

/-- A block executed, above the root: held for its slot (with its parent, or with one it was held with before). -/
theorem block_held (st : State) (b p : Block) (now : UInt64) (hs : st.since = 0)
    (hlt : (st.block b p now).root < b.slot) :
    ∃ q, (⟨b, q⟩ : Held) ∈ ((st.block b p now).about b.slot).held.toList ∧
      (q = p ∨ (⟨b, q⟩ : Held) ∈ (st.about b.slot).held.toList) := by
  by_cases hle : b.slot ≤ st.root
  · have e : st.block b p now = st := by unfold State.block; rw [if_pos hle]
    rw [e] at hlt; exact absurd hle (UInt64.not_le.mpr hlt)
  · have e : st.block b p now = (((st.hold b p).notarizeHeld b p).safeAgain).settle b now := by
      unfold State.block; rw [if_neg hle]
    rw [e] at hlt ⊢
    have h1 := step_hold st b p
    have hs1 := step_since h1 hs
    have g1 := step_notarizeHeld (st.hold b p) b p hs1
    have g2 := step_trans g1 (step_safeAgain _ (step_since g1 hs1))
    have g3 := step_trans g2 (step_settle _ b now (step_since g2 hs1))
    obtain ⟨q, hq, hq'⟩ := hold_mem st b p
    exact ⟨q, (g3.2.2.2.2.2 b.slot (UInt64.le_of_lt hlt)).1.held _ hq, hq'⟩

theorem ca_mem (u : State) (b : Block) (now floor : UInt64) (hs : u.since = 0) (hf : floor < b.slot)
    (hle : (u.certifiedAbove b now floor).root ≤ b.slot) :
    b ∈ ((u.certifiedAbove b now floor).about b.slot).certified.toList := by
  unfold State.certifiedAbove at hle ⊢
  dsimp only at hle ⊢
  split
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with hc | hc
    · exact absurd hc (UInt64.not_le.mpr hf)
    · exact (among_iff' _ _).mp hc
  · rename_i hc
    rw [if_neg hc] at hle
    have hP : b ∈ ((u.put { u.about b.slot with certified := (u.about b.slot).certified.push b }).about
        b.slot).certified.toList := by
      rw [put_about_at _ { u.about b.slot with certified := (u.about b.slot).certified.push b } _ (about_slot _ _)]
      simp
    have hsP : (u.put { u.about b.slot with certified := (u.about b.slot).certified.push b }).since = 0 := by
      rw [put_since]; exact hs
    have h1 := step_spread _ (b.slot + 1) ((Array.emptyWithCapacity 1 : Array Block).push b) now hsP
    generalize (u.put { u.about b.slot with certified := (u.about b.slot).certified.push b }) = P at hP hsP h1 hle ⊢
    generalize P.spread (b.slot + 1) ((Array.emptyWithCapacity 1 : Array Block).push b) now = S at h1 hle ⊢
    have h2 : Step false false S (if S.waitsSafe then S.trySafe else S) := by
      split
      · exact step_trySafe _ (step_since h1 hsP)
      · exact step_refl _ _ _
    exact ((step_trans h1 h2).2.2.2.2.2 b.slot hle).1.cert _ hP

theorem cert8_eq (st0 : State) (slot : UInt64) (id : ByteArray) (now : UInt64) (h : ¬ slot ≤ st0.root) :
    st0.certificate 8 slot id now = (st0.finalized ⟨slot, id⟩ now).certifiedAbove ⟨slot, id⟩ now st0.root := by
  unfold State.certificate; simp only [Id.run]; rw [if_neg h]; rfl

theorem cert10_eq (st0 : State) (slot : UInt64) (id : ByteArray) (now : UInt64) (h : ¬ slot ≤ st0.root) :
    st0.certificate 10 slot id now = if (!(among (st0.about slot).certified ⟨slot, id⟩)) = true then
      (st0.wants ⟨slot, id⟩).certifiedBlock ⟨slot, id⟩ now else st0.certifiedBlock ⟨slot, id⟩ now := by
  unfold State.certificate; simp only [Id.run]; rw [if_neg h]; rfl

theorem cert9_eq (st0 : State) (slot : UInt64) (id : ByteArray) (now : UInt64) (h : ¬ slot ≤ st0.root) :
    st0.certificate 9 slot id now = if among (st0.about slot).notarized ⟨slot, id⟩ = true then st0 else
      if (st0.about slot).finalCert = true then
        ((((st0.put { st0.about slot with notarized := (st0.about slot).notarized.push ⟨slot, id⟩ }).tryFinal
          ⟨slot, id⟩).wants ⟨slot, id⟩).certifiedBlock ⟨slot, id⟩ now).finalized ⟨slot, id⟩ now
      else (((st0.put { st0.about slot with notarized := (st0.about slot).notarized.push ⟨slot, id⟩ }).tryFinal
          ⟨slot, id⟩).wants ⟨slot, id⟩).certifiedBlock ⟨slot, id⟩ now := by
  unfold State.certificate; simp only [Id.run]; rw [if_neg h]; rfl

/-- A certificate that `p` is notarized (kinds 8, 9, 10), above the root and not a second notarization
certificate: `p` is certified after it, unless the root went past its slot. -/
theorem cert_records (st : State) (k : UInt8) (p : Block) (now : UInt64) (hs : st.since = 0)
    (hk : k = 8 ∨ k = 9 ∨ k = 10) (hlt : st.root < p.slot)
    (hn : k = 9 → p ∉ (st.about p.slot).notarized.toList)
    (hle : (st.certificate k p.slot p.id now).root ≤ p.slot) :
    p ∈ ((st.certificate k p.slot p.id now).about p.slot).certified.toList := by
  have hnl := UInt64.not_le.mpr hlt
  rcases hk with rfl | rfl | rfl
  · rw [cert8_eq _ _ _ _ hnl] at hle ⊢
    exact ca_mem _ ⟨p.slot, p.id⟩ now st.root (step_since (step_finalized _ _ _ hs) hs) hlt hle
  · rw [cert9_eq _ _ _ _ hnl] at hle ⊢
    have hna : ¬ among (st.about p.slot).notarized ⟨p.slot, p.id⟩ = true :=
      fun h => hn rfl ((among_iff' _ _).mp h)
    rw [if_neg hna] at hle ⊢
    have h1 : Step false false st (st.put { st.about p.slot with
        notarized := (st.about p.slot).notarized.push ⟨p.slot, p.id⟩ }) :=
      step_put_same _ _ _ (about_about _ _) (fun h => h) rfl rfl rfl rfl rfl rfl
    have h2 := step_trans h1 (step_tryFinal _ ⟨p.slot, p.id⟩ (step_since h1 hs))
    have h3 := step_trans h2 (step_wants _ ⟨p.slot, p.id⟩)
    have hUr : (((st.put { st.about p.slot with notarized := (st.about p.slot).notarized.push ⟨p.slot, p.id⟩ }).tryFinal
        ⟨p.slot, p.id⟩).wants ⟨p.slot, p.id⟩).root = st.root := by rw [wants_root, tryFinal_root, put_root]
    generalize ((st.put { st.about p.slot with notarized := (st.about p.slot).notarized.push ⟨p.slot, p.id⟩ }).tryFinal
        ⟨p.slot, p.id⟩).wants ⟨p.slot, p.id⟩ = U at h3 hUr hle ⊢
    have hUs := step_since h3 hs
    have hC := step_certifiedBlock U ⟨p.slot, p.id⟩ now hUs
    split
    · rename_i hfc
      rw [if_pos hfc] at hle
      have hF := step_finalized (U.certifiedBlock ⟨p.slot, p.id⟩ now) ⟨p.slot, p.id⟩ now (step_since hC hUs)
      have hm := ca_mem U ⟨p.slot, p.id⟩ now U.root hUs (by rw [hUr]; exact hlt) (UInt64.le_trans hF.1 hle)
      exact (hF.2.2.2.2.2 p.slot hle).1.cert _ hm
    · rename_i hfc
      rw [if_neg hfc] at hle
      exact ca_mem U ⟨p.slot, p.id⟩ now U.root hUs (by rw [hUr]; exact hlt) hle
  · rw [cert10_eq _ _ _ _ hnl] at hle ⊢
    split
    · rename_i hc
      rw [if_pos hc] at hle
      exact ca_mem _ ⟨p.slot, p.id⟩ now _ (step_since (step_wants _ _) hs) (by rw [wants_root]; exact hlt) hle
    · rename_i hc
      rw [if_neg hc] at hle
      exact ca_mem _ ⟨p.slot, p.id⟩ now _ hs hlt hle

/-! ## The notar-fallback rule -/

/-- **The notar-fallback rule in the first slot of a window** (`LHonest.nfire`). The stake reported for a block
`h` of a slot above the start block, the first of its window, in which the validator voted: if it is
Definition 16's (two fifths, or one fifth and three fifths for it or to skip; the stake to skip at most the
total), then once the report is weighed the validator has voted for `h` (a vote or a fallback vote), or to
finalize the slot, or holds a block final at it or later. -/
theorem notar_fire_first {R : Run} (hids : R.Ids) {j : Nat} {s : UInt64} {notar : Array (ByteArray × UInt64)}
    {skip total : UInt64} {h : ByteArray} (hev : R.ev j = .weigh s notar skip total) (hg : R.r0.slot < s)
    (ho : opens s) (hv : Voted s (R.st j).acts.toList) (hT : total.toNat < 1152921504606846976)
    (hsk : skip.toNat ≤ total.toNat) (hh : h.size ≠ 0) (hstake : notarStake ⟨s, notar.toList, skip, total⟩ h) :
    ((⟨1, s, h⟩ : Act) ∈ (R.st (j + 1)).acts.toList ∨ (⟨4, s, h⟩ : Act) ∈ (R.st (j + 1)).acts.toList ∨
      (⟨2, s, ByteArray.empty⟩ : Act) ∈ (R.st (j + 1)).acts.toList) ∨
    ∃ b, isFinal (R.sn (j + 1)) b ∧ s ≤ b.slot := by
  rcases at_report hids hev hv hT hsk hh hstake with h1 | hle | hsafe
  · exact Or.inl (Or.inl h1)
  · exact Or.inr (root_final hids hg hle)
  · by_cases hle : s ≤ (R.st (j + 1)).root
    · exact Or.inr (root_final hids hg hle)
    have hlt := UInt64.not_le.mp hle
    have hB := Run.back hids (j + 1) s hlt
    rcases (Run.w R (j + 1)).1 s hlt _ hsafe with hd | ⟨hno, _⟩
    · rcases hd with hd | hd
      · exact Or.inl (Or.inr (Or.inl (hB.2.1 _ hd)))
      · exact Or.inl (Or.inr (Or.inr (hB.1 hd)))
    · exact absurd ho hno

/-- A certificate that `p` is notarized came before `M`, with the root at `M` at most at `p`'s slot: `p` can be
built on at `M`, unless a different block of `p`'s slot is the root (the start block, or final). -/
theorem cert_at {R : Run} (hids : R.Ids) {M : Nat} {p : Block} (hroot : (R.st M).root ≤ p.slot) :
    ∀ j3, j3 < M → ∀ k n3, R.ev j3 = .certificate k p.slot p.id n3 → (k = 8 ∨ k = 9 ∨ k = 10) →
      CertOk R.r0 (R.st M) p ∨ ∃ q : Block, q.slot = p.slot ∧ q ≠ p ∧ (q = R.r0 ∨ isFinal (R.sn M) q) := by
  intro j3
  induction j3 using Nat.strongRecOn with
  | _ j3 ih =>
    intro hj3 k n3 hev3 hk
    have hstpM := Run.stp hids (show j3 + 1 ≤ M by omega)
    have hstp3 := Run.stp hids (show j3 ≤ M by omega)
    have hi := Run.inv hids j3
    have back : ∀ k', (k' = 8 ∨ k' = 9 ∨ k' = 10) → (k', p.slot, p.id) ∈ (R.sn j3).certs →
        CertOk R.r0 (R.st M) p ∨ ∃ q : Block, q.slot = p.slot ∧ q ≠ p ∧ (q = R.r0 ∨ isFinal (R.sn M) q) := by
      intro k' hk' hc
      obtain ⟨i', hi', n', e'⟩ := cert_src R hc
      exact ih i' hi' (by omega) k' n' e' hk'
    by_cases hle3 : p.slot ≤ (R.st j3).root
    · have e3 : (R.st j3).root = p.slot := UInt64.le_antisymm (UInt64.le_trans hstp3.1 hroot) hle3
      have eM : (R.st M).root = p.slot := UInt64.le_antisymm hroot (by rw [← e3]; exact hstp3.1)
      by_cases hq : (⟨(R.st j3).root, (R.st j3).rootId⟩ : Block) = p
      · rcases hi.root with hr | hr
        · have hp0 : p = R.r0 := hq.symm.trans hr
          exact Or.inl ⟨hroot, Or.inr ⟨hp0, by rw [eM, hp0]⟩⟩
        · rw [hq] at hr
          rcases hr with h8 | ⟨_, h9⟩
          · exact back 8 (Or.inl rfl) h8
          · exact back 9 (Or.inr (Or.inl rfl)) h9
      · rcases hi.root with hr | hr
        · exact Or.inr ⟨_, e3, hq, Or.inl hr⟩
        · exact Or.inr ⟨_, e3, hq, Or.inr (final_mono (Run.sn_le R (show j3 ≤ M by omega)) hr)⟩
    · have hlt3 := UInt64.not_le.mp hle3
      have e : R.st (j3 + 1) = (R.st j3).certificate k p.slot p.id n3 := by rw [Run.st_succ, hev3]; rfl
      by_cases hn9 : k = 9 ∧ p ∈ ((R.st j3).about p.slot).notarized.toList
      · obtain ⟨rfl, hm⟩ := hn9
        exact back 9 (Or.inr (Or.inl rfl)) ((hi.about p.slot).notarized p hm).2
      · have hc := cert_records (R.st j3) k p n3 hi.since hk hlt3 (fun e9 hm => hn9 ⟨e9, hm⟩)
          (by rw [← e]; exact UInt64.le_trans hstpM.1 hroot)
        rw [← e] at hc
        exact Or.inl ⟨hroot, Or.inl ((hstpM.2.2.2.2.2 p.slot hroot).1.cert _ hc)⟩

/-- **The notar-fallback rule in a later slot of a window** (`LHonest.nfire`). The stake reported for a block
`h` of a slot above the start block, in which the validator voted, is Definition 16's (as in
`notar_fire_first`); block `h` was executed, built on `p` in the slot before (every execution of it names
`p`); and `p` has a certificate (notarization, notar-fallback or fast finalization), or is the start block.
Once all of that is in, by event `M`: the validator has voted for `h` (a vote or a fallback vote), or to
finalize the slot; or holds a block final at it or later; or a different block of `p`'s slot is the
start block or final. -/
theorem notar_fire_later {R : Run} (hids : R.Ids) {j : Nat} {s : UInt64} {notar : Array (ByteArray × UInt64)}
    {skip total : UInt64} {h : ByteArray} (hev : R.ev j = .weigh s notar skip total) (hg : R.r0.slot < s)
    (hv : Voted s (R.st j).acts.toList) (hT : total.toNat < 1152921504606846976)
    (hsk : skip.toNat ≤ total.toNat) (hh : h.size ≠ 0) (hstake : notarStake ⟨s, notar.toList, skip, total⟩ h)
    {p : Block} (hps : p.slot + 1 = s) (hpar : ∀ i q n, R.ev i = .block ⟨s, h⟩ q n → q = p)
    {j2 : Nat} {n2 : UInt64} (hb : R.ev j2 = .block ⟨s, h⟩ p n2) {M : Nat} (hjM : j < M) (hj2 : j2 < M)
    (hpc : (∃ j3 < M, ∃ k n3, R.ev j3 = .certificate k p.slot p.id n3 ∧ (k = 8 ∨ k = 9 ∨ k = 10)) ∨ p = R.r0) :
    ((⟨1, s, h⟩ : Act) ∈ (R.st M).acts.toList ∨ (⟨4, s, h⟩ : Act) ∈ (R.st M).acts.toList ∨
      (⟨2, s, ByteArray.empty⟩ : Act) ∈ (R.st M).acts.toList) ∨
    (∃ b, isFinal (R.sn M) b ∧ s ≤ b.slot) ∨
    ∃ q : Block, q.slot = p.slot ∧ q ≠ p ∧ (q = R.r0 ∨ isFinal (R.sn M) q) := by
  by_cases hle : s ≤ (R.st M).root
  · exact Or.inr (Or.inl (root_final hids hg hle))
  have hlt := UInt64.not_le.mp hle
  have hsM : (R.st M).root ≤ s := UInt64.le_of_lt hlt
  -- the block found safe, at `M`
  have hstpj := Run.stp hids (show j + 1 ≤ M by omega)
  rcases at_report hids hev hv hT hsk hh hstake with h1 | hle1 | hsafe
  · exact Or.inl (Or.inl (hstpj.2.2.2.1 _ h1))
  · exact absurd (UInt64.le_trans hle1 hstpj.1) hle
  have hsafeM := (hstpj.2.2.2.2.2 s hsM).1.safe _ hsafe
  -- held, with `p`, at `M`
  have hstp2 := Run.stp hids (show j2 + 1 ≤ M by omega)
  have e2 : R.st (j2 + 1) = (R.st j2).block ⟨s, h⟩ p n2 := by rw [Run.st_succ, hb]; rfl
  have hlt2 : ((R.st j2).block ⟨s, h⟩ p n2).root < s := by
    rw [← e2]; exact UInt64.lt_of_le_of_lt hstp2.1 hlt
  obtain ⟨q, hq, hq'⟩ := block_held (R.st j2) ⟨s, h⟩ p n2 (Run.inv hids j2).since hlt2
  have hqp : q = p := by
    rcases hq' with hq' | hq'
    · exact hq'
    · obtain ⟨i', _, n', e'⟩ := held_src R (((Run.inv hids j2).about s).held _ hq')
      exact hpar i' q n' e'
  rw [hqp, ← e2] at hq
  have hheld := (hstp2.2.2.2.2.2 s hsM).1.held _ hq
  -- no slot from `s` on known final at `M`
  by_cases hft : s ≤ (R.st M).finalTop
  · rcases finalTop_cases (R.st M) with e | ⟨b, hbm, e⟩
    · rw [e] at hft; exact absurd hft hle
    · exact Or.inr (Or.inl ⟨b, (Run.inv hids M).final b hbm, by rw [e]; exact hft⟩)
  have hft' := UInt64.not_le.mp hft
  -- `p` can be built on at `M`
  have hs0 : p.slot + 1 ≠ 0 := by
    rw [hps]; intro e; rw [e] at hg; have := UInt64.lt_iff_toNat_lt.mp hg; simp at this
  have hroot : (R.st M).root ≤ p.slot := le_of_lt_succ p.slot _ hs0 (by rw [hps]; exact hlt)
  have hcert : CertOk R.r0 (R.st M) p ∨ ∃ q : Block, q.slot = p.slot ∧ q ≠ p ∧ (q = R.r0 ∨ isFinal (R.sn M) q) := by
    rcases hpc with ⟨j3, hj3, k, n3, hev3, hk⟩ | hp0
    · exact cert_at hids hroot j3 hj3 k n3 hev3 hk
    · exact Or.inl ⟨hroot, Or.inr ⟨hp0, UInt64.le_antisymm (by rw [← hp0]; exact hroot) (Run.r0_le hids M)⟩⟩
  rcases hcert with hc | hesc
  · have hB := Run.back hids M s hlt
    rcases (Run.w R M).1 s hlt _ hsafeM with hd | ⟨_, hnr⟩
    · rcases hd with hd | hd
      · exact Or.inl (Or.inr (Or.inl (hB.2.1 _ hd)))
      · exact Or.inl (Or.inr (Or.inr (hB.1 hd)))
    · exact absurd ⟨hft', p, hheld, hc⟩ hnr
  · exact Or.inr (Or.inr hesc)

end Voter.Stream
