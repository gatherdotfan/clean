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

end Voter.Stream
