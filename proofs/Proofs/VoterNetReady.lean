import Proofs.VoterNet
import Proofs.VoterLiveReady

/-!
# `Voter`'s deadline rules, in the liveness model's terms

`Proofs.VoterLiveReady` proves of `Voter`'s code, on an endless run, where its deadlines come from and
which slots they cover (`start_covers`, `ready_covers`, `final_covers`, `readyOf`). Here those are read in
the terms of `Proofs.AlpenglowProgress`, for the `Live` read off the runs (`liveOf`): the rules `start`,
`ready`, `final` and `readyOf` of `LHonest`, with the horizon (`horizon`) the last 64-bit slot.

Besides what the other rules take (block ids nonempty, certificates naming blocks of their slots, blocks
correct nodes voted for arriving), these take:
- windows open at slots divisible by 4 and at slot 1, as `Voter` has them (`hfirst`);
- the block the validators start from is the network's genesis block (`hg`, `hg0`), at slot 3 or later
  (`h3`: from there on `Voter`'s windows and the model's agree); for the start rule alone, not the last
  64-bit slot (`hlast`: the slot after it is one);
- what the safety and liveness results take: under a fifth of the stake byzantine, correct nodes
  honest, the network fair; and that the node is a correct one.
-/

namespace Voter.Stream

open Voter Alpenglow Alpenglow.Safety

variable {N : Type}

/-! ## Windows -/

theorem wstart_eq {X : Net N ByteArray} (hfirst : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1)) :
    ∀ k, 4 ≤ k → X.wstart k = k - k % 4
  | 0, h => absurd h (by omega)
  | k + 1, h => by
    have e : X.wstart (k + 1) = if X.first (k + 1) = true then k + 1 else X.wstart k := rfl
    rw [e, hfirst]
    by_cases h0 : (k + 1) % 4 = 0
    · rw [if_pos (by simp [h0])]; omega
    · rw [if_neg (by simp only [decide_eq_true_eq]; omega), wstart_eq hfirst k (by omega)]; omega

theorem wstart_toNat {X : Net N ByteArray} (hfirst : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1)) {x : UInt64}
    (h : 4 ≤ x.toNat) : X.wstart x.toNat = (Voter.first x).toNat := by
  rw [wstart_eq hfirst _ h, Dl.first_toNat]

theorem horizon_eq (R : Run) : horizon R = 18446744073709551615 := rfl

/-- A slot below `2⁶⁴`, as a `UInt64`. -/
theorem toNat_ofNat_lt {k : Nat} (h : k < 18446744073709551616) : (UInt64.ofNat k).toNat = k :=
  UInt64.toNat_ofNat_of_lt' h

/-- What `Voter`'s deadline rules give for the window of `w`, from `w` on. -/
def VCov (R : Run) (w : UInt64) : Prop :=
  ∀ k, Voter.first k = Voter.first w → w ≤ k →
    (∃ j, ∃ t ∈ (R.st j).timers.toList, t.slot = k) ∨ ∃ j b, isFinal (R.sn j) b ∧ k ≤ b.slot

section
variable {X : Net N ByteArray} {R : N → Run} {τ : N → Nat → Nat} {obs : N → Nat → N → Vote ByteArray → Prop}

theorem holds_mono {sn sn' : Seen} (hl : sn.le sn') {c : Cert ByteArray} (h : holds sn c) : holds sn' c := by
  cases c with
  | notar s b => obtain ⟨x, hx, e⟩ := h; exact ⟨x, hl.1 _ hx, e⟩
  | nf s b => obtain ⟨x, hx, e⟩ := h; exact ⟨x, hl.1 _ hx, e⟩
  | fast s b => obtain ⟨x, hx, e⟩ := h; exact ⟨x, hl.1 _ hx, e⟩
  | final s => obtain ⟨x, id, hx, e⟩ := h; exact ⟨x, id, hl.1 _ hx, e⟩
  | skip s => obtain ⟨x, id, hx, e⟩ := h; exact ⟨x, id, hl.1 _ hx, e⟩

/-- Finitely many facts, each true from some boundary on, are all true from one boundary on. -/
theorem uniform (P : Nat → Nat → Prop) (mono : ∀ x i j, i ≤ j → P x i → P x j) :
    ∀ m, (∀ x < m, ∃ i, P x i) → ∃ I, ∀ x < m, P x I
  | 0, _ => ⟨0, fun x h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1, h => by
    obtain ⟨I, hI⟩ := uniform P mono m (fun x hx => h x (by omega))
    obtain ⟨i, hi⟩ := h m (by omega)
    refine ⟨max I i, fun x hx => ?_⟩
    rcases Nat.lt_or_ge x m with e | e
    · exact mono x I _ (Nat.le_max_left _ _) (hI x e)
    · have : x = m := by omega
      subst this; exact mono x i _ (Nat.le_max_right _ _) hi

/-- `Voter`'s coverage of the window of `w`, from `w` on, read in the model's terms. -/
theorem covers_of {n : N} (hfirst : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1)) (hs : Slots X (R n))
    {w : UInt64} (hgw : (R n).r0.slot < w) (h4 : 4 ≤ w.toNat) (hc : VCov (R n) w) : (liveOf X R τ obs).Covers n w.toNat := by
  intro k hk hwk
  have hk4 : 4 ≤ k := by omega
  rw [wstart_eq hfirst k hk4, wstart_eq hfirst _ h4] at hk
  -- the window of a 64-bit slot ends at or before the last one
  have ek : (UInt64.ofNat k).toNat = k := toNat_ofNat_lt (by have := w.toNat_lt; omega)
  have h1 : Voter.first (UInt64.ofNat k) = Voter.first w :=
    UInt64.toNat_inj.mp (by rw [Dl.first_toNat, Dl.first_toNat, ek]; omega)
  have h2 : w ≤ UInt64.ofNat k := UInt64.le_iff_toNat_le.mpr (by rw [ek]; exact hwk)
  rcases hc _ h1 h2 with ⟨j, t, ht, e⟩ | ⟨j, b, hb, hle⟩
  · left
    refine ⟨τ n j, j, t, Nat.le_refl _, ht, by rw [e, ek], ?_⟩
    rw [e]; exact UInt64.lt_of_lt_of_le hgw h2
  · right
    obtain ⟨hf, eb⟩ := fin_of (τ := τ) (obs := obs) hs hb
    exact ⟨b.id, τ n j, by rw [eb, ← ek]; exact UInt64.le_iff_toNat_le.mp hle, hf⟩

/-- **The start rule, in the model's terms** (`LHonest.start`): the window after the start block is covered. -/
theorem voter_start {n : N} (hs : Slots X (R n)) (hg : X.slotOf X.genesis = (R n).r0.slot.toNat)
    (hfirst : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1)) (h3 : 3 ≤ (R n).r0.slot.toNat)
    (hlast : (R n).r0.slot.toNat < 18446744073709551615) :
    (liveOf X R τ obs).Covers n (X.slotOf X.genesis + 1) := by
  have e1 : ((R n).r0.slot + 1).toNat = (R n).r0.slot.toNat + 1 := by
    rw [UInt64.toNat_add]; simp only [UInt64.toNat_one]; rw [Nat.mod_eq_of_lt (by omega)]
  have hne : (R n).r0.slot + 1 ≠ 0 := fun h => by rw [h] at e1; simp at e1
  rw [hg, ← e1]
  refine covers_of hfirst hs (UInt64.lt_iff_toNat_lt.mpr (by rw [e1]; omega)) (by rw [e1]; omega) ?_
  intro k h1 h2
  exact Or.inl ⟨0, start_covers (R n) hne k h1 h2⟩

/-- **The ready rule, in the model's terms** (`LHonest.ready`): a window found ready at
its first slot, in the node's Pool, has its deadlines set (or a block final at or past each slot). -/
theorem voter_ready (hA : X.A1) (hC : X.Correct) (hF : (liveOf X R τ obs).Fair) {n : N} (hn : n ∈ X.nodes)
    (cn : X.correct n = true) (hids : (R n).Ids) (hs : Slots X (R n))
    (hg : X.slotOf X.genesis = (R n).r0.slot.toNat) (hg0 : X.genesis = (R n).r0.id)
    (hfirst : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1)) (h3 : 3 ≤ (R n).r0.slot.toNat) :
    ∀ w p t, X.slotOf X.genesis < w → w ≤ horizon (R n) → X.first w = true →
      (liveOf X R τ obs).ReadyH n t w p → (liveOf X R τ obs).Covers n w := by
  intro w p t hgw hwB hfw hrd
  obtain ⟨hp, hpw, hsk⟩ := hrd
  have hw0 : w % 4 = 0 := by
    rw [hfirst] at hfw; have := of_decide_eq_true hfw; omega
  have hw64 : w < 18446744073709551616 := by rw [horizon_eq] at hwB; omega
  have ew : (UInt64.ofNat w).toNat = w := toNat_ofNat_lt hw64
  -- the parent, as a block the rules were told is certified (or the start block)
  obtain ⟨i0, pb, hpid, hpsl, hpc⟩ : ∃ (i0 : Nat) (pb : Block), pb.id = p ∧ pb.slot.toNat = X.slotOf p ∧
      (isCertified ((R n).sn i0) pb ∨ pb = (R n).r0) := by
    rcases hp with rfl | hnf
    · exact ⟨0, (R n).r0, hg0.symm, hg.symm, Or.inr rfl⟩
    · rcases hnf with ⟨i, _, x, hx, e⟩ | ⟨i, _, x, hx, e⟩ | ⟨i, _, x, hx, e⟩
      · exact ⟨i, ⟨x, p⟩, rfl, e, Or.inl (Or.inr (Or.inl hx))⟩
      · exact ⟨i, ⟨x, p⟩, rfl, e, Or.inl (Or.inr (Or.inr hx))⟩
      · exact ⟨i, ⟨x, p⟩, rfl, e, Or.inl (Or.inl hx)⟩
  have hpg : X.slotOf X.genesis ≤ X.slotOf p := by
    rcases hp with rfl | hnf
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (Live.nf_above hA hC hF hn cn hnf)
  -- the skip certificates, all held from one boundary on
  obtain ⟨J, hJ⟩ := uniform (fun x i => X.slotOf p < x → holds ((R n).sn i) (.skip x))
    (fun x i j hij h hx => holds_mono (Run.sn_le (R n) hij) (h hx)) w
    (fun x hx => by
      by_cases hpx : X.slotOf p < x
      · obtain ⟨i, _, hi⟩ := hsk x hpx hx; exact ⟨i, fun _ => hi⟩
      · exact ⟨0, fun h => absurd h hpx⟩)
  let I := max i0 J
  have hR : Ready (R n).r0 ((R n).sn I) (UInt64.ofNat w) pb := by
    refine ⟨?_, ?_, ?_⟩
    · rcases hpc with hc | hc
      · left
        have hl := (Run.sn_le (R n) (Nat.le_max_left i0 J)).1
        rcases hc with hc | hc | hc
        · exact Or.inl (hl _ hc)
        · exact Or.inr (Or.inl (hl _ hc))
        · exact Or.inr (Or.inr (hl _ hc))
      · exact Or.inr hc
    · rw [UInt64.lt_iff_toNat_lt, ew, hpsl]; exact hpw
    · intro x h1 h2
      rw [UInt64.lt_iff_toNat_lt, hpsl] at h1
      rw [UInt64.lt_iff_toNat_lt, ew] at h2
      obtain ⟨y, id, hy, e⟩ := hJ x.toNat h2 h1
      have : y = x := UInt64.toNat_inj.mp e
      subst this
      exact ⟨id, (Run.sn_le (R n) (Nat.le_max_right i0 J)).1 _ hy⟩
  have hwU : UInt64.ofNat w % 4 = 0 := UInt64.toNat_inj.mp (by rw [UInt64.toNat_mod, ew]; simpa using hw0)
  have hlt : (R n).r0.slot < UInt64.ofNat w := UInt64.lt_iff_toNat_lt.mpr (by rw [ew]; omega)
  have hcov := ready_covers (R n) hids hR hwU hlt
  have hc := covers_of (τ := τ) (obs := obs) hfirst hs hlt (by rw [ew]; omega)
    (fun k h1 h2 => hcov k (h1.trans (first_of_mod hwU)))
  rw [ew] at hc; exact hc

/-- **The final rule, in the model's terms** (`LHonest.final`): a block final in the node's Pool has the
rest of its window's deadlines set, or a deadline in a later window is set. -/
theorem voter_final (hA : X.A1) (hF : (liveOf X R τ obs).Fair) {n : N} (hn : n ∈ X.nodes)
    (cn : X.correct n = true) (hids : (R n).Ids) (hs : Slots X (R n)) (harr : Arrives X R n)
    (hg : X.slotOf X.genesis = (R n).r0.slot.toNat)
    (hfirst : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1)) (h3 : 3 ≤ (R n).r0.slot.toNat) :
    ∀ b t, X.slotOf X.genesis < X.slotOf b → X.slotOf b ≤ horizon (R n) → (liveOf X R τ obs).FinH n t b →
      (liveOf X R τ obs).Covers n (X.slotOf b) ∨
        ∃ k t', X.wstart (X.slotOf b) < X.wstart k ∧ (liveOf X R τ obs).timeout n k t' := by
  intro b t hgb _ hfin
  -- the block, as the rules were told it is final
  obtain ⟨i, x, hx, hf⟩ : ∃ (i : Nat) (x : UInt64), x.toNat = X.slotOf b ∧ isFinal ((R n).sn i) ⟨x, b⟩ := by
    rcases hfin with ⟨i, _, x, hx, e⟩ | ⟨⟨i1, _, x1, id, h7, e1⟩, ⟨i2, _, x2, h9, e2⟩⟩
    · exact ⟨i, x, e, Or.inl hx⟩
    · have : x1 = x2 := UInt64.toNat_inj.mp (by rw [e1, e2])
      subst this
      exact ⟨max i1 i2, x1, e1, Or.inr ⟨⟨id, (Run.sn_le (R n) (Nat.le_max_left i1 i2)).1 _ h7⟩,
        (Run.sn_le (R n) (Nat.le_max_right i1 i2)).1 _ h9⟩⟩
  -- the block arrives: a correct node voted for it
  have hnc := Net.fin_notar (Live.FinH.sure hF hn cn hfin)
  obtain ⟨m, hm, cm, y, u, hy, _, rfl⟩ := X.someone hA hnc (by decide)
  obtain ⟨j, x', p, k, hev, hx'⟩ := harr _ _ ⟨m, hm, cm, u, hy⟩
  have : x' = x := UInt64.toNat_inj.mp (by rw [hx', hx])
  subst this
  have hh : (⟨⟨x', b⟩, p⟩ : Held) ∈ ((R n).sn (j + 1)).held := by
    rw [Run.sn_succ' (R := R n) j, hev]; exact List.mem_cons_self ..
  have hlt : (R n).r0.slot < x' := UInt64.lt_iff_toNat_lt.mpr (by rw [hx]; omega)
  rcases final_covers (R n) hids hf hh hlt with hc | ⟨j', tm, htm, hft⟩
  · left
    have := covers_of (τ := τ) (obs := obs) hfirst hs hlt (by rw [hx]; omega) hc
    rw [hx] at this; exact this
  · right
    have h1 := Dl.first_toNat x'
    have h2 := Dl.first_toNat tm.slot
    rw [UInt64.lt_iff_toNat_lt, h1, h2] at hft
    have hts : x'.toNat < tm.slot.toNat := by omega
    refine ⟨tm.slot.toNat, τ n j', ?_, j', tm, Nat.le_refl _, htm, rfl,
      UInt64.lt_iff_toNat_lt.mpr (by have := UInt64.lt_iff_toNat_lt.mp hlt; omega)⟩
    rw [← hx, wstart_eq hfirst _ (by omega), wstart_eq hfirst _ (by omega)]; omega

/-- **Where a deadline comes from, in the model's terms** (`LHonest.readyOf`). -/
theorem voter_readyOf (hA : X.A1) (hC : X.Correct) (hF : (liveOf X R τ obs).Fair) {n : N} (hn : n ∈ X.nodes)
    (cn : X.correct n = true) (hids : (R n).Ids) (hs : Slots X (R n))
    (hg : X.slotOf X.genesis = (R n).r0.slot.toNat) (hg0 : X.genesis = (R n).r0.id)
    (hfirst : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1)) (h3 : 3 ≤ (R n).r0.slot.toNat) :
    ∀ s t, (liveOf X R τ obs).timeout n s t → ∃ w t', X.wstart s ≤ w ∧ w ≤ s ∧
      ((w = X.wstart s ∧ X.first w = true ∧ ∃ p, (liveOf X R τ obs).ReadyH n t' w p) ∨
        (∃ b, X.slotOf b = w ∧ (liveOf X R τ obs).FinH n t' b) ∨ w = X.slotOf X.genesis + 1) := by
  intro s t ht
  obtain ⟨i, tm, _, htm, hks, hgt⟩ := ht
  obtain ⟨wU, hfw, hle, hr⟩ := readyOf (R n) hids htm
  have hs4 : 4 ≤ s := by have := UInt64.lt_iff_toNat_lt.mp hgt; omega
  have hws : X.wstart s = (Voter.first wU).toNat := by
    rw [← hks, wstart_toNat hfirst (by omega), hfw]
  have hfl : (Voter.first wU).toNat ≤ wU.toNat := by rw [Dl.first_toNat]; omega
  have hwle : wU.toNat ≤ s := by rw [← hks]; exact UInt64.le_iff_toNat_le.mp hle
  refine ⟨wU.toNat, τ n i, by rw [hws]; exact hfl, hwle, ?_⟩
  rcases hr with ⟨hw0, pb, hpc, hplt, hsk⟩ | ⟨bb, p, hbf, _, hbs⟩ | he | ⟨_, bb, hbf, ⟨id, h11⟩, _⟩
  · -- ready at the window's first slot
    have hfw0 : Voter.first wU = wU := first_of_mod hw0
    have hw0' : wU.toNat % 4 = 0 := by
      have := congrArg UInt64.toNat hw0; rw [UInt64.toNat_mod] at this; simpa using this
    have hpsl : X.slotOf pb.id = pb.slot.toNat := by
      rcases hpc with hc | rfl
      · rcases hc with hc | hc | hc
        · exact hs _ 8 _ _ hc (Or.inl rfl)
        · exact hs _ 9 _ _ hc (Or.inr (Or.inl rfl))
        · exact hs _ 10 _ _ hc (Or.inr (Or.inr rfl))
      · rw [← hg0]; exact hg
    refine Or.inl ⟨by rw [hws, hfw0], by rw [hfirst]; simp [hw0'], pb.id, ?_, ?_, ?_⟩
    · rcases hpc with hc | rfl
      · right
        rw [hpsl]
        rcases hc with hc | hc | hc
        · exact Or.inr (Or.inr ⟨i, Nat.le_refl _, pb.slot, hc, rfl⟩)
        · exact Or.inl ⟨i, Nat.le_refl _, pb.slot, hc, rfl⟩
        · exact Or.inr (Or.inl ⟨i, Nat.le_refl _, pb.slot, hc, rfl⟩)
      · left; exact hg0.symm
    · rw [hpsl]; exact UInt64.lt_iff_toNat_lt.mp hplt
    · intro x h1 h2
      rw [hpsl] at h1
      have ex : (UInt64.ofNat x).toNat = x := toNat_ofNat_lt (by have := wU.toNat_lt; omega)
      obtain ⟨id, h11⟩ := hsk (UInt64.ofNat x) (UInt64.lt_iff_toNat_lt.mpr (by rw [ex]; exact h1))
        (UInt64.lt_iff_toNat_lt.mpr (by rw [ex]; exact h2))
      exact ⟨i, Nat.le_refl _, UInt64.ofNat x, id, h11, ex⟩
  · -- the window of a block final here
    obtain ⟨hf, eb⟩ := fin_of (τ := τ) (obs := obs) hs hbf
    exact Or.inr (Or.inl ⟨bb.id, by rw [eb, hbs], hf⟩)
  · -- the window after the start block
    refine Or.inr (Or.inr ?_)
    have := UInt64.lt_iff_toNat_lt.mp hgt; have := tm.slot.toNat_lt
    rw [he, hg, UInt64.toNat_add]; simp only [UInt64.toNat_one]; rw [Nat.mod_eq_of_lt (by omega)]
  · -- a final block whose slot is certified skipped: none
    exfalso
    obtain ⟨hf, eb⟩ := fin_of (τ := τ) (obs := obs) hs hbf
    have hfz := Live.FinH.sure hF hn cn hf
    have hsk : (liveOf X R τ obs).held n (τ n i) (.skip (X.slotOf bb.id)) :=
      ⟨i, Nat.le_refl _, bb.slot, id, h11, eb.symm⟩
    exact Net.fin_skip hA hC hfz (hF.sure n hn cn _ _ hsk)
end

end Voter.Stream
