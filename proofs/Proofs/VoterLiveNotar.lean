import Proofs.VoterLiveFinal

/-!
# `tryNotar` at once on an endless run

`THonest.notar` asks a correct node that holds a block whose parent is ready (a window's first slot) or
voted for (a later slot) to have voted in the block's slot by then, unless its root has passed the slot.
`Voter` tries a block when it comes (`notarizeHeld`), and the blocks it holds again whenever a parent
becomes ready (`parentReady`) or it votes for a block (`notarizeHeld` after a vote): `tryWaiting` goes through
the records in order of slot, so a vote in one slot is seen by the next slot's blocks in the same pass.

Here that is proven of every function (`NotI`): past the root, a held block, in its slot's record, whose
parent `tryNotarize` would accept (`Elig`: among the slot's `ready` in a window's first slot, else the block
voted for in the slot before) has its slot voted in. `tryWaiting` makes it hold from any state whose records
are in order of slot, each held block in its own slot's record (`Good0`, `notI_tryWaiting`); every other
function keeps it.
-/

namespace Voter.Stream

open Voter Dl

/-! ## The invariant -/

/-- `tryNotarize`'s test of a block of slot `x` built on `p`, but for the root and the slot voted in. -/
def Elig (st : State) (x : UInt64) (p : Block) : Prop :=
  ((x % 4 = 0 ∨ x = 1) → p ∈ (st.about x).ready.toList) ∧
  (¬ (x % 4 = 0 ∨ x = 1) → p.slot + 1 = x ∧ (st.about p.slot).voted = p.id)

/-- Past the root, every held block (with an id, in its slot's record) whose parent passes `Elig` has its
slot voted in. -/
def NotI (st : State) : Prop :=
  ∀ x, st.root < x → ∀ h ∈ (st.about x).held.toList, h.block.slot = x → h.block.id.size ≠ 0 →
    Elig st x h.parent → (st.about x).any = true

theorem le_of_succ_eq {p x r : UInt64} (e : p + 1 = x) (h : r < x) : r ≤ p := by
  have hx := UInt64.lt_iff_toNat_lt.mp h
  have e' := congrArg UInt64.toNat e
  rw [UInt64.toNat_add] at e'
  rw [UInt64.le_iff_toNat_le]
  have := p.toNat_lt
  simp at e'
  omega

theorem lt_of_succ_eq {p x r : UInt64} (e : p + 1 = x) (h : r < x) : p < x := by
  have hx := UInt64.lt_iff_toNat_lt.mp h
  have e' := congrArg UInt64.toNat e
  rw [UInt64.toNat_add] at e'
  rw [UInt64.lt_iff_toNat_lt]
  have := p.toNat_lt
  simp at e'
  omega

/-! ## `tryNotarize` -/

theorem tryNotarize_spec (st : State) (b p : Block) :
    (st.tryNotarize b p = (st, false) ∧
      ((st.about b.slot).any = true ∨ b.slot ≤ st.root ∨ ¬ Elig st b.slot p)) ∨
    (st.tryNotarize b p = (((st.put { st.about b.slot with voted := b.id }).does 1 b.slot b.id).tryFinal b, true) ∧
      (st.about b.slot).any = false ∧ st.root < b.slot) := by
  unfold State.tryNotarize
  simp only [Id.run]
  split
  · rename_i hc
    left; refine ⟨rfl, ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hc
    obtain ⟨hna, hlt⟩ := hc
    split
    · rename_i hf
      have hf' : b.slot % 4 = 0 ∨ b.slot = 1 := by simpa using hf
      split
      · rename_i hr
        left; refine ⟨rfl, Or.inr (Or.inr fun he => ?_)⟩
        have := (among_iff _ _).mpr (he.1 hf')
        simp [this] at hr
      · right; exact ⟨rfl, hna, UInt64.not_le.mp hlt⟩
    · rename_i hf
      have hf' : ¬ (b.slot % 4 = 0 ∨ b.slot = 1) := by simpa using hf
      split
      · rename_i hr
        left; refine ⟨rfl, Or.inr (Or.inr fun he => ?_)⟩
        obtain ⟨e1, e2⟩ := he.2 hf'
        simp [e1, e2] at hr
      · right; exact ⟨rfl, hna, UInt64.not_le.mp hlt⟩

theorem tryFinal_about (st : State) (b : Block) (x : UInt64) :
    (st.tryFinal b).about x = st.about x ∨
      (x = b.slot ∧ (st.tryFinal b).about x = { st.about b.slot with over := true }) := by
  unfold State.tryFinal; dsimp only; split
  · exact Or.inl rfl
  · rw [does_about]
    by_cases e : x = b.slot
    · right; subst e; exact ⟨rfl, put_about_at _ _ _ (about_slot _ _)⟩
    · left; exact put_about_other _ _ _ (by rw [about_slot]; exact e)

/-- What a vote by `tryNotarize` changes: the record of the block's slot, its vote (and maybe its final
vote noted). -/
theorem notarized_about (st : State) (b : Block) (x : UInt64) :
    let s := ((st.put { st.about b.slot with voted := b.id }).does 1 b.slot b.id).tryFinal b
    (x ≠ b.slot → s.about x = st.about x) ∧
    (s.about b.slot).held = (st.about b.slot).held ∧ (s.about b.slot).ready = (st.about b.slot).ready ∧
    (s.about b.slot).voted = b.id ∧ (s.about b.slot).skipped = (st.about b.slot).skipped := by
  intro s
  have base : ∀ y, ((st.put { st.about b.slot with voted := b.id }).does 1 b.slot b.id).about y =
      (st.put { st.about b.slot with voted := b.id }).about y := fun y => does_about _ _ _ _ _
  refine ⟨fun hx => ?_, ?_⟩
  · rcases tryFinal_about ((st.put { st.about b.slot with voted := b.id }).does 1 b.slot b.id) b x with e | ⟨e, _⟩
    · rw [e, base, put_about_other _ _ _ (by rw [about_slot]; exact hx)]
    · exact absurd e hx
  · have e0 : ((st.put { st.about b.slot with voted := b.id }).does 1 b.slot b.id).about b.slot =
        { st.about b.slot with voted := b.id } := by
      rw [base]; exact put_about_at _ _ _ (about_slot _ _)
    rcases tryFinal_about ((st.put { st.about b.slot with voted := b.id }).does 1 b.slot b.id) b b.slot with e | ⟨_, e⟩
    · rw [e, e0]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [e, e0]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- What `tryNotarize` keeps of every record: the root, the blocks held and ready, the votes but in the
block's own slot, and every slot voted in. -/
structure TK (a b : State) (y : UInt64) : Prop where
  root : b.root = a.root
  held : ∀ x, (b.about x).held = (a.about x).held
  ready : ∀ x, (b.about x).ready = (a.about x).ready
  voted : ∀ x, x ≠ y → (b.about x).voted = (a.about x).voted
  any : ∀ x, (a.about x).any = true → (b.about x).any = true

theorem tk_refl (a : State) (y : UInt64) : TK a a y :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ h => h⟩

theorem tk_trans {a b c : State} {y : UInt64} (h1 : TK a b y) (h2 : TK b c y) : TK a c y :=
  ⟨h2.root.trans h1.root, fun x => (h2.held x).trans (h1.held x), fun x => (h2.ready x).trans (h1.ready x),
    fun x hx => (h2.voted x hx).trans (h1.voted x hx), fun x h => h2.any x (h1.any x h)⟩

theorem tk_tryNotarize (st : State) (b p : Block) : TK st (st.tryNotarize b p).1 b.slot := by
  rcases tryNotarize_spec st b p with ⟨e, _⟩ | ⟨e, hna, _⟩
  · rw [e]; exact tk_refl _ _
  · rw [e]
    refine ⟨(tryFinal_root _ _).trans ((does_root _ _ _ _).trans (put_root _ _)), fun x => ?_, fun x => ?_,
      fun x hx => by rw [(notarized_about st b x).1 hx], fun x h => ?_⟩
    · by_cases hx : x = b.slot
      · subst hx; exact (notarized_about st b b.slot).2.1
      · rw [(notarized_about st b x).1 hx]
    · by_cases hx : x = b.slot
      · subst hx; exact (notarized_about st b b.slot).2.2.1
      · rw [(notarized_about st b x).1 hx]
    · by_cases hx : x = b.slot
      · subst hx; rw [hna] at h; cases h
      · rw [(notarized_about st b x).1 hx]; exact h

/-- A vote by `tryNotarize` for a block with an id: its slot is voted in. -/
theorem tryNotarize_any (st : State) (b p : Block) (hb : b.id.size ≠ 0)
    (e : st.tryNotarize b p = (((st.put { st.about b.slot with voted := b.id }).does 1 b.slot b.id).tryFinal b, true)) :
    ((st.tryNotarize b p).1.about b.slot).any = true := by
  rw [e]
  have hv := (notarized_about st b b.slot).2.2.2.1
  dsimp only at hv ⊢
  unfold Slot.any
  rw [hv]
  simp [hb]

/-! ## `tryWaiting` puts the invariant in place -/

/-- The slots `≤ y` of `a` whose held blocks are all as `NotI` asks. -/
def DoneAt (st : State) (x : UInt64) : Prop :=
  st.root < x → ∀ h ∈ (st.about x).held.toList, h.block.slot = x → h.block.id.size ≠ 0 →
    Elig st x h.parent → (st.about x).any = true

/-- A slot done stays done over `tryNotarize` of a block of a later slot. -/
theorem done_keep {a b : State} {x y : UInt64} (hk : TK a b y) (hxy : x < y) (hd : DoneAt a x) : DoneAt b x := by
  intro hx h hm hs hid he
  rw [hk.root] at hx
  rw [hk.held] at hm
  refine hk.any x (hd hx h hm hs hid ⟨fun hf => ?_, fun hf => ?_⟩)
  · rw [← hk.ready]; exact he.1 hf
  · obtain ⟨e1, e2⟩ := he.2 hf
    refine ⟨e1, ?_⟩
    rw [← hk.voted _ ?_]; exact e2
    intro e; rw [e] at e1
    have := lt_of_succ_eq e1 hx
    exact absurd (UInt64.lt_trans this hxy) (UInt64.lt_irrefl _)

/-- One record of slot `y`: after its held blocks are tried, those of slot `y` that pass `Elig` have the
slot voted in, and the slots before stay done. -/
theorem waiting_record (y : UInt64) (done : UInt64 → Prop) :
    ∀ (E : List Held) (s : State), (∀ h ∈ E, h.block.slot = y) → (∀ x, done x → x < y ∧ DoneAt s x) →
      let s' := E.foldl (fun s h => (s.tryNotarize h.block h.parent).1) s
      TK s s' y ∧ (∀ x, done x → DoneAt s' x) ∧
      ∀ h ∈ E, s.root < y → h.block.id.size ≠ 0 → Elig s' y h.parent → (s'.about y).any = true := by
  intro E
  induction E with
  | nil => intro s _ hd; exact ⟨tk_refl _ _, fun x hx => (hd x hx).2, fun h hm => by simp at hm⟩
  | cons h E ih =>
    intro s hE hd
    have hy : h.block.slot = y := hE h (List.mem_cons_self ..)
    have k1 := tk_tryNotarize s h.block h.parent
    rw [hy] at k1
    obtain ⟨k2, hd2, hE2⟩ := ih (s.tryNotarize h.block h.parent).1 (fun h' hm => hE h' (List.mem_cons_of_mem _ hm))
      (fun x hx => ⟨(hd x hx).1, done_keep k1 (hd x hx).1 (hd x hx).2⟩)
    simp only [List.foldl_cons]
    refine ⟨tk_trans k1 k2, hd2, fun h' hm hlt hid he => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · -- the block tried first: voted for, or its test failed then and fails still
      rcases tryNotarize_spec s h'.block h'.parent with ⟨e, hwhy⟩ | ⟨e, _⟩
      · rw [hy] at hwhy
        rcases hwhy with ha | hle | hne
        · exact k2.any y (k1.any y ha)
        · exact absurd hlt (UInt64.not_lt.mpr hle)
        · exfalso; apply hne
          have kk := tk_trans k1 k2
          refine ⟨fun hf => by rw [← kk.ready]; exact he.1 hf, fun hf => ?_⟩
          obtain ⟨e1, e2⟩ := he.2 hf
          refine ⟨e1, ?_⟩
          rw [← kk.voted _ ?_]; exact e2
          intro e3; rw [e3] at e1
          have := lt_of_succ_eq e1 hlt
          exact absurd this (UInt64.lt_irrefl _)
      · have := tryNotarize_any s h'.block h'.parent hid e
        rw [hy] at this
        exact k2.any y this
    · exact hE2 h' hm (by rw [k1.root]; exact hlt) hid he

theorem tryWaiting_fold (st0 : State) :
    st0.tryWaiting = st0.slots.toList.foldl
      (fun s r => r.held.toList.foldl (fun s h => (s.tryNotarize h.block h.parent).1) s) st0 := by
  unfold State.tryWaiting
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  simp
  rfl

/-- What `tryWaiting` keeps of every record: the root, the blocks held and ready. -/
structure HK (a b : State) : Prop where
  root : b.root = a.root
  held : ∀ x, (b.about x).held = (a.about x).held
  ready : ∀ x, (b.about x).ready = (a.about x).ready

theorem hk_tk {a b : State} {y : UInt64} (h : TK a b y) : HK a b := ⟨h.root, h.held, h.ready⟩

theorem hk_trans {a b c : State} (h1 : HK a b) (h2 : HK b c) : HK a c :=
  ⟨h2.root.trans h1.root, fun x => (h2.held x).trans (h1.held x), fun x => (h2.ready x).trans (h1.ready x)⟩

/-- **`tryWaiting` puts `NotI` in place**, from records in order of slot, each held block in its own
slot's record. -/
theorem notI_tryWaiting (st0 : State) (g : Good0 st0) : NotI st0.tryWaiting := by
  rw [tryWaiting_fold]
  -- over the records, the slots done so far all before the rest
  have outer : ∀ (L : List Slot) (s : State) (done : UInt64 → Prop),
      (∀ r ∈ L, r ∈ st0.slots.toList) → (L.map Slot.slot).Pairwise (· < ·) →
      (∀ x, done x → ∀ r ∈ L, x < r.slot) → HK st0 s → (∀ x, done x → DoneAt s x) →
      HK st0 (L.foldl (fun s r => r.held.toList.foldl (fun s h => (s.tryNotarize h.block h.parent).1) s) s) ∧
      ∀ x, (done x ∨ ∃ r ∈ L, r.slot = x) →
        DoneAt (L.foldl (fun s r => r.held.toList.foldl (fun s h => (s.tryNotarize h.block h.parent).1) s) s) x := by
    intro L
    induction L with
    | nil =>
      intro s done _ _ _ hk hd
      refine ⟨hk, fun x hx => ?_⟩
      rcases hx with hx | ⟨r, hr, _⟩
      · exact hd x hx
      · simp at hr
    | cons r L ih =>
      intro s done hL hp hlt hk hd
      have hr0 : r ∈ st0.slots.toList := hL r (List.mem_cons_self ..)
      simp only [List.map_cons, List.pairwise_cons] at hp
      obtain ⟨k1, hd1, hr1⟩ := waiting_record r.slot done r.held.toList s
        (fun h hm => (g.1 r hr0 h hm).2) (fun x hx => ⟨hlt x hx r (List.mem_cons_self ..), hd x hx⟩)
      generalize hs1 : r.held.toList.foldl (fun s h => (s.tryNotarize h.block h.parent).1) s = s1 at k1 hd1 hr1
      have hk1 : HK st0 s1 := hk_trans hk (hk_tk k1)
      have hdr : DoneAt s1 r.slot := by
        intro hx h hm hs hid he
        rw [hk1.held, about_of_mem g.2 hr0] at hm
        exact hr1 h hm (by rw [← k1.root]; exact hx) hid he
      simp only [List.foldl_cons]
      rw [hs1]
      obtain ⟨hk2, hd2⟩ := ih s1 (fun x => done x ∨ x = r.slot) (fun r' hm => hL r' (List.mem_cons_of_mem _ hm)) hp.2
        (fun x hx r' hm => by
          rcases hx with hx | rfl
          · exact hlt x hx r' (List.mem_cons_of_mem _ hm)
          · exact hp.1 _ (List.mem_map_of_mem hm))
        hk1 (fun x hx => by
          rcases hx with hx | rfl
          · exact hd1 x hx
          · exact hdr)
      refine ⟨hk2, fun x hx => hd2 x ?_⟩
      rcases hx with hx | ⟨r', hm, e⟩
      · exact Or.inl (Or.inl hx)
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact Or.inl (Or.inr e.symm)
        · exact Or.inr ⟨r', hm, e⟩
  obtain ⟨hk, hd⟩ := outer st0.slots.toList st0 (fun _ => False) (fun r h => h) g.2 (fun _ h => h.elim)
    ⟨rfl, fun _ => rfl, fun _ => rfl⟩ (fun _ h => h.elim)
  intro x hx
  by_cases hr : ∃ r ∈ st0.slots.toList, r.slot = x
  · exact hd x (Or.inr hr) hx
  · intro h hm
    rw [hk.held] at hm
    rcases about_mem st0 x with e | e
    · rw [e] at hm; simp [blank] at hm
    · exact absurd ⟨_, e, about_slot _ _⟩ hr

/-! ## Every function keeps the invariant -/

/-- From `a` to `b`: from records in order of slot, a root past slot 0 and `NotI`, the root does not go back,
and the records stay in order with `NotI`. -/
def NK (a b : State) : Prop := Good0 a → 1 ≤ a.root → NotI a → a.root ≤ b.root ∧ Good0 b ∧ NotI b

theorem nk_refl (a : State) : NK a a := fun g _ n => ⟨UInt64.le_refl _, g, n⟩

theorem nk_trans {a b c : State} (h1 : NK a b) (h2 : NK b c) : NK a c := fun g r n =>
  let ⟨r1, g1, n1⟩ := h1 g r n
  let ⟨r2, g2, n2⟩ := h2 g1 (UInt64.le_trans r r1) n1
  ⟨UInt64.le_trans r1 r2, g2, n2⟩

theorem elig_of {a b : State} {x : UInt64} {p : Block} (hr : b.root < x)
    (hq : (x % 4 = 0 ∨ x = 1) → ∀ q ∈ (b.about x).ready.toList, q ∈ (a.about x).ready.toList)
    (hv : ∀ y, b.root ≤ y → (b.about y).voted = (a.about y).voted) (he : Elig b x p) : Elig a x p :=
  ⟨fun hf => hq hf _ (he.1 hf), fun hf => by
    obtain ⟨e1, e2⟩ := he.2 hf
    exact ⟨e1, by rw [← hv _ (le_of_succ_eq e1 hr)]; exact e2⟩⟩

theorem notI_of {a b : State} (n : NotI a) (hr : a.root ≤ b.root)
    (hh : ∀ x, b.root < x → (b.about x).held = (a.about x).held)
    (hq : ∀ x, b.root < x → (x % 4 = 0 ∨ x = 1) → ∀ q ∈ (b.about x).ready.toList, q ∈ (a.about x).ready.toList)
    (hv : ∀ y, b.root ≤ y → (b.about y).voted = (a.about y).voted)
    (ha : ∀ x, b.root < x → (a.about x).any = true → (b.about x).any = true) : NotI b := by
  intro x hx h hm hs hid he
  rw [hh x hx] at hm
  exact ha x hx (n x (UInt64.lt_of_le_of_lt hr hx) h hm hs hid (elig_of hx (hq x hx) hv he))

/-- The records from the root on unchanged. -/
theorem nk_of {a b : State} (hg : Good0 a → Good0 b) (hr : a.root ≤ b.root)
    (he : ∀ x, b.root ≤ x → b.about x = a.about x) : NK a b := fun g _ n =>
  ⟨hr, hg g, notI_of n hr (fun x hx => by rw [he x (UInt64.le_of_lt hx)])
    (fun x hx _ q hq => by rw [he x (UInt64.le_of_lt hx)] at hq; exact hq)
    (fun y hy => by rw [he y hy]) (fun x hx h => by rw [he x (UInt64.le_of_lt hx)]; exact h)⟩

theorem nk_frame {a b : State} (hr : b.root = a.root) (hs : b.slots = a.slots) : NK a b :=
  nk_of (good0_slots hs) (by rw [hr]; exact UInt64.le_refl _) (fun x _ => about_of_slots hs x)

theorem nk_does (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) : NK st (st.does k s id) :=
  nk_frame (does_root _ _ _ _) (does_slots _ _ _ _)

/-- A record of slot `x` put in with the blocks held and the vote the same, a slot voted in still voted in,
and no block newly ready in a window's first slot (or slot 1) after the root. -/
theorem nk_upd (st : State) (x : UInt64) (r : Slot) (hx : r.slot = x) (hh : r.held = (st.about x).held)
    (hv : r.voted = (st.about x).voted)
    (hq : 1 ≤ st.root → st.root < x → (x % 4 = 0 ∨ x = 1) → ∀ q ∈ r.ready.toList, q ∈ (st.about x).ready.toList)
    (ha : (st.about x).any = true → r.any = true) : NK st (st.put r) := by
  intro g r1 n
  have ab : ∀ y, (st.put r).about y = if y = x then r else st.about y := by
    intro y; rw [about_put, hx]
  refine ⟨by rw [put_root]; exact UInt64.le_refl _, ⟨held_put g.1 r ?_, uniq_put g.2 r⟩, ?_⟩
  · intro h hm
    rw [hh] at hm
    have := held_with g.1 x h hm
    rw [about_slot] at this
    rw [hx]; exact this
  · refine notI_of n (by rw [put_root]; exact UInt64.le_refl _) (fun y _ => ?_) (fun y hy hf q hq' => ?_)
      (fun y _ => ?_) (fun y _ h => ?_)
    · by_cases e : y = x
      · rw [ab, if_pos e, e]; exact hh
      · rw [ab, if_neg e]
    · rw [put_root] at hy
      by_cases e : y = x
      · rw [ab, if_pos e] at hq'; subst e; exact hq r1 hy hf q hq'
      · rw [ab, if_neg e] at hq'; exact hq'
    · by_cases e : y = x
      · rw [ab, if_pos e, e]; exact hv
      · rw [ab, if_neg e]
    · by_cases e : y = x
      · rw [ab, if_pos e]; subst e; exact ha h
      · rw [ab, if_neg e]; exact h

theorem nk_tryFinal (st : State) (b : Block) : NK st (st.tryFinal b) := by
  unfold State.tryFinal; dsimp only; split
  · exact nk_refl _
  · exact nk_trans (nk_upd _ b.slot { st.about b.slot with over := true } (about_slot _ _) rfl rfl
      (fun _ _ _ _ h => h) (fun h => h)) (nk_does _ _ _ _)

theorem nk_skip (st : State) (x : UInt64) : NK st (st.skip x) := by
  unfold State.skip; dsimp only; split
  · exact nk_trans (nk_upd st x { st.about x with skipped := true } (about_slot _ _) rfl rfl
      (fun _ _ _ _ h => h) (fun _ => by simp [Slot.any])) (nk_does _ _ _ _)
  · exact nk_refl _

theorem nk_skipWindow (st : State) (s : UInt64) : NK st (st.skipWindow s) := by
  unfold State.skipWindow
  exact nk_trans (nk_trans (nk_trans (nk_skip _ _) (nk_skip _ _)) (nk_skip _ _)) (nk_skip _ _)

theorem nk_wants (st : State) (b : Block) : NK st (st.wants b) := by
  unfold State.wants; split
  · exact nk_refl _
  · exact nk_does _ _ _ _

theorem nk_tryWaiting (st : State) : NK st st.tryWaiting := fun g _ _ =>
  ⟨by rw [(tryWaiting_keeps st).2]; exact UInt64.le_refl _, (Dl.step_tryWaiting st g).2, notI_tryWaiting st g⟩

theorem nk_startTimers (st : State) (slot now : UInt64) : NK st (st.startTimers slot now) := by
  rw [startTimers_eq]; split
  · exact nk_refl _
  · exact nk_frame rfl rfl

theorem nk_parentReady (st : State) (slot : UInt64) (p : Block) (now : UInt64) : NK st (st.parentReady slot p now) := by
  unfold State.parentReady
  split
  · exact nk_refl _
  · dsimp only
    have h2 : NK st (if among (st.about slot).ready p then st
        else st.put { st.about slot with ready := (st.about slot).ready.push p }).tryWaiting := by
      intro g r _
      have g1 := good0_s1 g slot p
      have hr1 : (if among (st.about slot).ready p then st
          else st.put { st.about slot with ready := (st.about slot).ready.push p }).root = st.root := by
        split
        · rfl
        · exact put_root _ _
      exact ⟨by rw [(tryWaiting_keeps _).2, hr1]; exact UInt64.le_refl _, (Dl.step_tryWaiting _ g1).2,
        notI_tryWaiting _ g1⟩
    have h3 := nk_trans h2 (nk_startTimers _ slot now)
    generalize ((if among (st.about slot).ready p then st
      else st.put { st.about slot with ready := (st.about slot).ready.push p }).tryWaiting).startTimers slot now = s at h3 ⊢
    exact nk_trans h3 (nk_frame rfl rfl)

theorem nk_notarFallback (st : State) (b : Block) : NK st (st.notarFallback b) := by
  unfold State.notarFallback
  split
  · exact nk_refl _
  dsimp only
  refine nk_trans (nk_skipWindow st b.slot) ?_
  split
  · exact nk_refl _
  · exact nk_trans (nk_upd _ b.slot { (st.skipWindow b.slot).about b.slot with
        fallbacks := ((st.skipWindow b.slot).about b.slot).fallbacks.push b.id } (about_slot _ _)
      rfl rfl (fun _ _ _ _ h => h) (fun h => h)) (nk_does _ _ _ _)

theorem nk_skipFallbackVote (st : State) (s : UInt64) : NK st (st.skipFallbackVote s) := by
  unfold State.skipFallbackVote; dsimp only
  refine nk_trans (nk_skipWindow st s) ?_
  split
  · exact nk_refl _
  · exact nk_trans (nk_upd _ s { (st.skipWindow s).about s with skipFallback := true } (about_slot _ _)
      rfl rfl (fun _ _ _ _ h => h) (fun h => h)) (nk_does _ _ _ _)

theorem nk_trySafe (st0 : State) : NK st0 st0.trySafe := by
  unfold State.trySafe
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_value (fun s => NK st0 s) _ _ _ ?_ (nk_refl _)
  intro r s hs1
  show NK st0 (forIn (m := Id) r.safe s _)
  rw [← Array.forIn_toList]
  refine forIn_value (fun s => NK st0 s) _ _ _ ?_ hs1
  intro b s hs2
  split
  · exact nk_trans hs2 (nk_notarFallback _ _)
  split
  · rw [← Array.forIn_toList]
    have inner := forIn_value (fun p : State × Bool => NK st0 p.1) r.held.toList (s, false)
      (fun h p => if h.block.same b = true then
          if p.fst.certifiedParent h.parent = true then pure (ForInStep.yield (p.fst.notarFallback b, true))
          else pure (ForInStep.yield (p.fst, true))
        else pure (ForInStep.yield (p.fst, p.snd)))
      (by
        intro h p hp
        split
        · split
          · exact nk_trans hp (nk_notarFallback _ _)
          · exact hp
        · exact hp) hs2
    generalize forIn (m := Id) r.held.toList (s, false) _ = res at inner ⊢
    show NK st0 (if (!res.snd) = true then pure (ForInStep.yield (res.fst.wants b))
      else pure (ForInStep.yield res.fst) : Id _).value
    split
    · exact nk_trans inner (nk_wants _ _)
    · exact inner
  · exact hs2

theorem nk_tryRoot (st : State) : NK st st.tryRoot := by
  by_cases hb : st.best.slot ≤ st.root
  · have : st.tryRoot = st := by unfold State.tryRoot; simp only [Id.run, hb, ite_true]; rfl
    rw [this]; exact nk_refl _
  · have hlt : st.root < st.best.slot := UInt64.not_le.mp hb
    have hg : Good0 st → Good0 st.tryRoot := fun g => (Dl.step_tryRoot st g).2
    rw [tryRoot_eq st hb] at hg ⊢
    generalize hS : forIn (m := Id) st.slots (Array.emptyWithCapacity st.slots.size) (keepStep st.best.slot) = S at hg
    generalize forIn (m := Id) st.final (Array.emptyWithCapacity 4) (keepFinal st.best.slot) = F at hg
    generalize forIn (m := Id) st.timers (Array.emptyWithCapacity st.timers.size) (keepTimer st.best.slot) = T at hg
    have hS' : S.toList = st.slots.toList.filter (fun s => decide (s.slot ≥ st.best.slot)) := by
      rw [← hS, ← Array.forIn_toList, keep_slots]; simp
    have e : ∀ x, st.best.slot ≤ x →
        ({ st with root := st.best.slot, rootId := st.best.id, slots := S, final := F, timers := T } : State).about x
          = st.about x := by
      intro x hx'
      rw [about_eq, about_eq]; show (S.toList.find? _).getD _ = _; rw [hS', find_keep _ _ _ hx']
    refine nk_of hg (by rw [does_root]; exact UInt64.le_of_lt hlt) (fun x hx => ?_)
    rw [does_root] at hx
    rw [does_about]; exact e x hx

theorem nk_armFinal (st0 : State) (b : Block) (now : UInt64) : NK st0 (st0.armFinal b now) := by
  unfold State.armFinal
  simp only [Id.run]
  split
  · rw [← Array.forIn_toList]
    refine forIn_value (fun s => NK st0 s) _ _ _ ?_ (nk_refl _)
    intro h s hs1
    split
    · exact nk_trans hs1 (nk_parentReady _ _ _ _)
    · exact hs1
  · exact nk_refl _

theorem nk_settle (st0 : State) (b : Block) (now : UInt64) : NK st0 (st0.settle b now) := by
  unfold State.settle
  dsimp only
  split
  · exact nk_trans (nk_tryRoot st0) (nk_armFinal _ _ _)
  · exact nk_tryRoot st0

theorem nk_finalized (st0 : State) (b : Block) (now : UInt64) : NK st0 (st0.finalized b now) := by
  unfold State.finalized
  dsimp only
  have h0 : NK st0 (if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0) := by
    split
    · exact nk_frame rfl rfl
    · exact nk_refl _
  generalize (if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0) = st at h0 ⊢
  split
  · exact h0
  · split
    · exact nk_trans h0 (nk_settle _ _ _)
    · exact nk_trans h0 (nk_trans (nk_trans (@nk_frame st ({ st with final := st.final.push b } : State) rfl rfl)
        (nk_wants _ b)) (nk_settle _ _ _))

theorem nk_spread (st0 : State) (from_ : UInt64) (parents : Array Block) (now : UInt64) :
    NK st0 (st0.spread from_ parents now) := by
  rw [spread_flat]
  refine forIn_value (fun p : State × UInt64 => NK st0 p.1) _ (st0, from_) _ ?_ (nk_refl _)
  intro _ p hp
  dsimp only [spreadStep]
  rw [← Array.forIn_toList]
  have inner := forIn_value (fun s => NK st0 s) parents.toList p.1
    (fun q s => if (!among (s.about p.2).ready q) = true then
        pure (ForInStep.yield (if (p.2 % 4 == 0) = true then s.parentReady p.2 q now
          else s.put { s.about p.2 with ready := (s.about p.2).ready.push q }))
      else pure (ForInStep.yield s))
    (by
      intro q s hs1
      split
      · show NK st0 (if (p.2 % 4 == 0) = true then s.parentReady p.2 q now
          else s.put { s.about p.2 with ready := (s.about p.2).ready.push q })
        split
        · exact nk_trans hs1 (nk_parentReady _ _ _ _)
        · rename_i hc
          refine nk_trans hs1 (nk_upd _ p.2 _ (about_slot _ _) rfl rfl (fun h1 hlt hf => ?_) (fun h => h))
          exfalso
          rcases hf with h0 | e1
          · simp [h0] at hc
          · rw [e1] at hlt; exact UInt64.lt_irrefl _ (UInt64.lt_of_le_of_lt h1 hlt)
      · exact hs1) hp
  generalize forIn (m := Id) parents.toList p.1 _ = res at inner ⊢
  show NK st0 ((if (!(res.about p.2).skipCert) = true then pure (ForInStep.done (res, p.2))
    else pure (ForInStep.yield (res, p.2 + 1)) : Id _).value).1
  split
  · exact inner
  · exact inner

theorem nk_certifiedAbove (st : State) (b : Block) (now floor : UInt64) : NK st (st.certifiedAbove b now floor) := by
  unfold State.certifiedAbove
  dsimp only
  split
  · exact nk_refl _
  · have h0 : NK st (st.put { st.about b.slot with certified := (st.about b.slot).certified.push b }) :=
      nk_upd _ b.slot _ (about_slot _ _) rfl rfl (fun _ _ _ _ h => h) (fun h => h)
    have h1 := nk_trans h0 (nk_spread _ (b.slot + 1) ((Array.emptyWithCapacity 1 : Array Block).push b) now)
    generalize (st.put { st.about b.slot with certified := (st.about b.slot).certified.push b }).spread (b.slot + 1)
      ((Array.emptyWithCapacity 1 : Array Block).push b) now = s at h1 ⊢
    split
    · exact nk_trans h1 (nk_trySafe _)
    · exact h1

theorem nk_certifiedBlock (st : State) (b : Block) (now : UInt64) : NK st (st.certifiedBlock b now) :=
  nk_certifiedAbove _ _ _ _

theorem nk_stall (st : State) (f : UInt64) : NK st (st.stall f) := by
  unfold State.stall; split
  · exact nk_refl _
  · exact nk_frame rfl rfl

theorem nk_certificate (st0 : State) (kind : UInt8) (slot : UInt64) (bid : ByteArray) (now : UInt64) :
    NK st0 (st0.certificate kind slot bid now) := by
  unfold State.certificate
  simp only [Id.run]
  split
  · exact nk_refl _
  · split
    · split
      · exact nk_trans (nk_wants st0 ⟨slot, bid⟩) (nk_certifiedBlock _ _ _)
      · exact nk_certifiedBlock _ _ _
    · split
      · split
        · exact nk_refl _
        · have h2 : NK st0 ((st0.put { st0.about slot with
              notarized := (st0.about slot).notarized.push ⟨slot, bid⟩ }).tryFinal ⟨slot, bid⟩) :=
            nk_trans (nk_upd _ slot { st0.about slot with
              notarized := (st0.about slot).notarized.push ⟨slot, bid⟩ } (about_slot _ _) rfl rfl
              (fun _ _ _ _ h => h) (fun h => h)) (nk_tryFinal _ _)
          have h4 := nk_trans (nk_trans h2 (nk_wants _ ⟨slot, bid⟩)) (nk_certifiedBlock _ ⟨slot, bid⟩ now)
          split
          · exact nk_trans h4 (nk_finalized _ _ _)
          · exact h4
      · split
        · split
          · exact nk_refl _
          · rw [← Array.forIn_toList]
            have h1 : NK st0 (st0.put { st0.about slot with finalCert := true }) :=
              nk_upd _ slot _ (about_slot _ _) rfl rfl (fun _ _ _ _ h => h) (fun h => h)
            refine forIn_value (fun s => NK st0 s) _ _ _ ?_ h1
            intro x s hs1
            exact nk_trans hs1 (nk_finalized _ _ _)
        · split
          · exact nk_trans (nk_finalized st0 ⟨slot, bid⟩ now) (nk_certifiedAbove _ _ _ _)
          · split
            · have h1 : NK st0 (st0.put { st0.about slot with skipCert := true }) :=
                nk_upd _ slot _ (about_slot _ _) rfl rfl (fun _ _ _ _ h => h) (fun h => h)
              exact nk_trans h1 (nk_spread _ _ _ _)
            · exact nk_refl _

theorem nk_withSafe (st : State) (slot : UInt64) (safe : Array Block) : NK st (st.withSafe slot safe) := by
  unfold State.withSafe; dsimp only; split
  · exact nk_trans (nk_upd _ slot { st.about slot with safe := safe } (about_slot _ _) rfl rfl
      (fun _ _ _ _ h => h) (fun h => h)) (nk_trySafe _)
  · exact nk_refl _

theorem nk_weigh (st : State) (s : UInt64) (notar : Array (ByteArray × UInt64)) (skip total : UInt64) :
    NK st (st.weigh s notar skip total) := by
  unfold State.weigh; dsimp only; split
  · exact nk_refl _
  · split
    · exact nk_trans (nk_withSafe _ _ _) (nk_skipFallbackVote _ _)
    · exact nk_withSafe _ _ _

/-- A block held, then tried: voted for, and the blocks that waited for it tried (`tryWaiting`); or, not
voted for, its slot voted in already, at or below the root, or its parent not yet as `Elig` asks. -/
theorem nk_holdNotarize (st : State) (b p : Block) (hp : p.id.size ≠ 0) : NK st ((st.hold b p).notarizeHeld b p) := by
  intro g r1 n
  have H : (st.hold b p).root = st.root ∧ Good0 (st.hold b p) ∧
      (∀ y, ((st.hold b p).about y).ready = (st.about y).ready) ∧
      (∀ y, ((st.hold b p).about y).voted = (st.about y).voted) ∧
      (∀ y, ((st.hold b p).about y).any = (st.about y).any) ∧
      (∀ y, ∀ h ∈ ((st.hold b p).about y).held.toList, h ∈ (st.about y).held.toList ∨ (y = b.slot ∧ h = ⟨b, p⟩)) := by
    unfold State.hold; dsimp only; split
    · exact ⟨rfl, g, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ h hm => Or.inl hm⟩
    · refine ⟨put_root _ _, ⟨held_put g.1 _ ?_, uniq_put g.2 _⟩, fun y => ?_, fun y => ?_, fun y => ?_, fun y h hm => ?_⟩
      · intro h hm
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact held_with g.1 b.slot h hm
        · exact ⟨hp, (about_slot _ _).symm⟩
      · rw [about_put]; split
        · rename_i e; rw [about_slot] at e; subst e; rfl
        · rfl
      · rw [about_put]; split
        · rename_i e; rw [about_slot] at e; subst e; rfl
        · rfl
      · rw [about_put]; split
        · rename_i e; rw [about_slot] at e; subst e; rfl
        · rfl
      · rw [about_put] at hm; split at hm
        · rename_i e; rw [about_slot] at e; subst e
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | hm
          · exact Or.inl hm
          · exact Or.inr ⟨rfl, hm⟩
        · exact Or.inl hm
  obtain ⟨hr, g1, hq, hv, ha, hh⟩ := H
  generalize st.hold b p = s1 at hr g1 hq hv ha hh
  unfold State.notarizeHeld
  rcases tryNotarize_spec s1 b p with ⟨e, why⟩ | ⟨e, _, _⟩
  · rw [e]
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨by rw [hr]; exact UInt64.le_refl _, g1, ?_⟩
    intro x hx h hm hs hid he
    have he' : Elig st x h.parent := ⟨fun hf => by rw [← hq]; exact he.1 hf, fun hf => by
      obtain ⟨e1, e2⟩ := he.2 hf; exact ⟨e1, by rw [← hv]; exact e2⟩⟩
    rcases hh x h hm with hm | ⟨rfl, rfl⟩
    · rw [ha]; exact n x (by rw [← hr]; exact hx) h hm hs hid he'
    · rcases why with w | w | w
      · exact w
      · exact absurd hx (UInt64.not_lt.mpr w)
      · exact absurd he w
  · rw [e]
    simp only [ite_true]
    have g2 : Good0 (s1.tryNotarize b p).1 := (Dl.step_tryNotarize s1 b p hp g1).2
    rw [e] at g2
    refine ⟨?_, (Dl.step_tryWaiting _ g2).2, notI_tryWaiting _ g2⟩
    rw [(tryWaiting_keeps _).2, tryFinal_root, does_root, put_root, hr]; exact UInt64.le_refl _

theorem nk_safeAgain (st : State) : NK st st.safeAgain := by
  unfold State.safeAgain; split
  · exact nk_trySafe _
  · exact nk_refl _

theorem nk_block (st : State) (b p : Block) (now : UInt64) (hp : p.id.size ≠ 0) : NK st (st.block b p now) := by
  unfold State.block; split
  · exact nk_refl _
  · exact nk_trans (nk_trans (nk_holdNotarize st b p hp) (nk_safeAgain _)) (nk_settle _ _ _)

theorem nk_tick (st : State) (now : UInt64) : NK st (st.tick now) := by
  rw [tick_eq]
  generalize forIn (m := Id) st.timers (Array.emptyWithCapacity st.timers.size) (laterStep now) = later
  have h0 : NK st { st with timers := later } := nk_frame rfl rfl
  refine forIn_value (fun s => NK st s) _ _ _ ?_ h0
  intro t s hs1
  show NK st (tickStep now t s).value
  unfold tickStep
  split
  · exact nk_trans hs1 (nk_skipWindow _ _)
  · exact hs1

theorem nk_apply (st : State) (e : Event) (he : e.ids) : NK st (e.apply st) := by
  cases e with
  | block b p now => exact nk_block _ _ _ _ he.2
  | certificate k s id now => exact nk_certificate _ _ _ _ _
  | weigh s notar skip total => exact nk_weigh _ _ _ _ _
  | stall f => exact nk_stall _ _
  | tick now => exact nk_tick _ _

/-! ## Along the run -/

/-- **`NotI` holds all along a run** that starts past slot 0. -/
theorem Run.notI {R : Run} (hids : R.Ids) (h1 : 1 ≤ R.r0.slot) (i : Nat) : NotI (R.st i) := by
  induction i with
  | zero =>
    rw [Run.st_zero]
    refine (nk_parentReady _ _ _ _ ⟨fun r hr => by simp [Run.base] at hr, by simp [Uniq, Run.base]⟩ h1 ?_).2.2
    intro x _ h hm; rw [Run.base_about] at hm; simp [blank] at hm
  | succ i ih =>
    rw [Run.st_succ]
    exact (nk_apply _ _ (hids i) (Run.ri hids i).good (UInt64.le_trans h1 (Run.r0_le hids i)) ih).2.2

end Voter.Stream
