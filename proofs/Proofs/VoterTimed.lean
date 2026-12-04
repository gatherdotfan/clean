import Proofs.AlpenglowTimed
import Proofs.VoterNetLive

/-!
# `Voter` in the timed model: the rules of `THonest` its code keeps

`Proofs.AlpenglowTimed` proves Theorem 2 for nodes that act as `THonest` says. Here the timed model is read
off `Voter`'s runs (`tliveOf`, on top of `liveOf`): a node holds a block from the boundary after it was
given it, and it set the deadline of slot `k`, its window found ready at slot `k0`, from a boundary at which
that deadline is among its timers. The leaders, what they send and the blocks they make are given: they are
the block producer's, not `Voter`'s.

Proven of `Voter`'s code here:
* `arm` (`voter_arm`): a deadline is set only for a window found ready at its first slot (Definition 15),
  at the slot of a block final at the node, or just after the block the node started from. Agave's votor
  does the same: its kick-off `ParentReady` is for the slot after the root (`initial_parent_ready`), and a
  final block of a window with no `ParentReady` yet starts the window's timeouts from its own slot
  (`add_missing_parent_ready`). So the model's rule is this one, not one that allows only the window's
  first slot;
* `held` (`voter_held`): a vote to notarize is for a block the node was given;
* `nf` (`voter_nf`): a notar-fallback vote follows the node's own vote in the slot, not for that block.

Not proven here (see the README):
* `notar` and `final` (`tryNotar`, `tryFinal` at once): `Voter`, as Agave's votor, ignores a block or a
  certificate of a slot at or below its root, and the model's rules have no such escape;
* `skip`: its timeout case needs `Voter`'s clock read as the model's time, and the fire time of each
  deadline from the time it was set; its `SafeToSkip` and `SafeToNotar` cases need the vote service's
  reports to be true of the Pool (the converse of `RepSkip` and `RepNotar`);
* `one` and `produce`, the leader's: not `Voter`'s.
-/

namespace Voter.Stream

open Voter Alpenglow Alpenglow.Safety Voter.Safety

variable {N : Type}

/-- The timed model read off the runs (see the module doc). -/
def tliveOf (X : Net N ByteArray) (R : N → Run) (τ : N → Nat → Nat) (obs : N → Nat → N → Vote ByteArray → Prop)
    (leader : Nat → N) (sent : Nat → Nat → ByteArray → Prop) (blk : Nat → ByteArray) : TLive X where
  toLive := liveOf X R τ obs
  block n k t h := ∃ j b p now, (R n).ev j = .block b p now ∧ b.id = h ∧ b.slot.toNat = k ∧ τ n (j + 1) ≤ t
  leader := leader
  sent := sent
  blk := blk
  armed n k0 k r := ∃ i tm, tm ∈ ((R n).st i).timers.toList ∧ tm.ready.toNat = k0 ∧ tm.slot.toNat = k ∧
    (R n).r0.slot < tm.slot ∧ τ n i ≤ r

/-! ## A run's acts and what it was given -/

theorem Run.pre_take (R : Run) {i j : Nat} (h : j ≤ i) : (R.pre i).take j = R.pre j := by
  simp only [Run.pre, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem Run.pre_length (R : Run) (i : Nat) : (R.pre i).length = i := by simp [Run.pre]

/-- A block the rules were told of came in an event before. -/
theorem Run.held_event (R : Run) : ∀ i {b p : Block}, (⟨b, p⟩ : Held) ∈ (R.sn i).held →
    ∃ j now, j < i ∧ R.ev j = .block b p now
  | 0, b, p, h => by simp [Run.sn, Run.pre, seenOf, Seen.none] at h
  | i + 1, b, p, h => by
    simp only [Run.sn, Run.pre_succ, seenOf, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    have back : (⟨b, p⟩ : Held) ∈ (R.sn i).held → ∃ j now, j < i + 1 ∧ R.ev j = .block b p now := fun h' => by
      obtain ⟨j, now, hj, hev⟩ := R.held_event i h'
      exact ⟨j, now, by omega, hev⟩
    cases e : R.ev i with
    | block b' p' now =>
      rw [e] at h
      simp only [Seen.add] at h
      rcases List.mem_cons.mp h with h | h
      · injection h with h1 h2
        subst h1; subst h2
        exact ⟨i, now, by omega, e⟩
      · exact back h
    | certificate _ _ _ _ => rw [e] at h; exact back h
    | weigh _ _ _ _ => rw [e] at h; exact back h
    | stall _ => rw [e] at h; exact back h
    | tick _ => rw [e] at h; exact back h

/-- Each act of a run met its guard (`VoteOk`) on what the rules were told by the event it was cast in,
given acts before it, all of them among the acts. -/
theorem Run.act_ok (R : Run) (hids : R.Ids) {i : Nat} {a : Act} (ha : a ∈ (R.st i).acts.toList) :
    ∃ i', i' ≤ i ∧ ∃ pre : List Act, (∀ x ∈ pre, x ∈ (R.st i).acts.toList) ∧
      ∃ c, VoteOk R.r0 (R.sn i') c pre a := by
  obtain ⟨L, hL, hT⟩ := Voter.Safety.timed R.r0 R.T R.now (R.pre i) (fun x hx => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; exact hids k)
  have ha' : a ∈ L.map Prod.fst := by rw [hL]; exact ha
  obtain ⟨⟨a', i'⟩, hm, e⟩ := List.mem_map.mp ha'
  simp only at e
  subst e
  have hle : i' ≤ i := by have := hT.le _ hm; simpa [R.pre_length] using this
  obtain ⟨pre, hp, c, hok⟩ := hT.get hm
  refine ⟨i', hle, pre.map Prod.fst, ?_, c, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have : y.1 ∈ L.map Prod.fst := List.mem_map.mpr ⟨y, (hp y hy).1, rfl⟩
    rw [hL] at this; exact this
  · rw [R.pre_take hle] at hok; exact hok

/-! ## The rules -/

section
variable {X : Net N ByteArray} {R : N → Run} {τ : N → Nat → Nat} {obs : N → Nat → N → Vote ByteArray → Prop}
  {leader : Nat → N} {sent : Nat → Nat → ByteArray → Prop} {blk : Nat → ByteArray}

/-- **A vote to notarize is for a block the node holds** (`THonest.held`). -/
theorem voter_held {n : N} (hids : (R n).Ids) (hτ : Mono (τ n)) (hv : X.votes n = votesOf (R n) (τ n)) :
    ∀ k h u, (Vote.notar k h, u) ∈ X.votes n → ∃ t, t ≤ u ∧ (tliveOf X R τ obs leader sent blk).block n k t h := by
  intro k h u hm
  rw [hv] at hm
  obtain ⟨i, a, ha, ho, hiu⟩ := hm
  obtain ⟨k1, ks, kid⟩ := ofAct_notar ho
  obtain ⟨i', hi', _, _, _, hok⟩ := (R n).act_ok hids ha
  obtain ⟨_, p, hp, _⟩ := hok.notar k1
  obtain ⟨j, now, hj, hev⟩ := (R n).held_event i' hp
  exact ⟨τ n (j + 1), Nat.le_trans (hτ _ _ (by omega)) hiu, j, ⟨a.slot, a.id⟩, p, now, hev, kid, ks, Nat.le_refl _⟩

/-- **A notar-fallback vote follows the node's own vote in the slot, not for that block** (`THonest.nf`). -/
theorem voter_nf {n : N} (hids : (R n).Ids) (hv : X.votes n = votesOf (R n) (τ n)) :
    ∀ k h u, (Vote.notarFallback k h, u) ∈ X.votes n →
      ∃ x u', (x, u') ∈ X.votes n ∧ u' ≤ u ∧ x.initial = true ∧ x.slot = k ∧ x ≠ .notar k h := by
  intro k h u hm
  have hm' := hm
  rw [hv] at hm'
  obtain ⟨i, a, ha, ho, hiu⟩ := hm'
  obtain ⟨k4, ks, kid⟩ := ofAct_nf ho
  obtain ⟨_, _, pre, hpre, _, hok⟩ := (R n).act_ok hids ha
  obtain ⟨_, ⟨_, ⟨w, hw, hws, hwk⟩, hnot⟩, _⟩ := hok.nf k4
  have hwa := hpre w hw
  have hsl : w.slot.toNat = k := by rw [show w.slot = a.slot from hws]; exact ks
  rcases hwk with k1 | k3
  · refine ⟨.notar w.slot.toNat w.id, τ n i, vote_of hv hwa (ofAct_one k1), hiu, rfl, hsl, ?_⟩
    intro e
    simp only [Vote.notar.injEq] at e
    apply hnot
    obtain ⟨wk, ws, wid⟩ := w
    simp only at k1 hws e
    have : (⟨wk, ws, wid⟩ : Act) = ⟨1, a.slot, a.id⟩ := by rw [k1, hws, e.2, ← kid]
    rw [← this]; exact hw
  · refine ⟨.skip w.slot.toNat, τ n i, vote_of hv hwa ?_, hiu, rfl, hsl, by simp⟩
    simp [Paper.ofAct, k3]

/-- **A deadline is set only for a window found ready** (`THonest.arm`): at its first slot by Definition 15,
at the slot of a block final at the node, or just after the block the node started from. -/
theorem voter_arm (hA : X.A1) (hC : X.Correct) (hF : (liveOf X R τ obs).Fair) {n : N} (hn : n ∈ X.nodes)
    (cn : X.correct n = true) (hids : (R n).Ids) (hs : Slots X (R n))
    (hg : X.slotOf X.genesis = (R n).r0.slot.toNat) (hg0 : X.genesis = (R n).r0.id)
    (hfirst : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1)) (h3 : 3 ≤ (R n).r0.slot.toNat) :
    ∀ k0 k r, (tliveOf X R τ obs leader sent blk).armed n k0 k r → X.wstart k0 = X.wstart k ∧ k0 ≤ k ∧
      ((k0 = X.wstart k ∧ ∃ p, (liveOf X R τ obs).ReadyH n r k0 p) ∨
        (∃ h, X.slotOf h = k0 ∧ (liveOf X R τ obs).FinH n r h) ∨ k0 = X.slotOf X.genesis + 1) := by
  intro k0 k r ⟨i, tm, htm, hk0, hk, hgt, hir⟩
  obtain ⟨⟨p, hp⟩, hfr, hle, ho⟩ := (Run.inv hids i).timers tm htm
  have hk4 : 4 ≤ tm.slot.toNat := by have := UInt64.lt_iff_toNat_lt.mp hgt; omega
  have hr4 : 4 ≤ tm.ready.toNat := by
    have e1 := Dl.first_toNat tm.slot
    have e2 := Dl.first_toNat tm.ready
    have e3 := congrArg UInt64.toNat hfr
    omega
  have hw : X.wstart k0 = X.wstart k := by
    rw [← hk0, ← hk, wstart_toNat hfirst hr4, wstart_toNat hfirst hk4, hfr]
  refine ⟨hw, by rw [← hk0, ← hk]; exact UInt64.le_iff_toNat_le.mp hle, ?_⟩
  rcases ho with h0 | ⟨b, p', hbf, _, hbs⟩ | he
  · -- at the window's first slot
    have hfw0 : Voter.first tm.ready = tm.ready := first_of_mod h0
    have hkw : k0 = X.wstart k := by rw [← hk0, ← hk, wstart_toNat hfirst hk4, hfr, hfw0]
    rcases hp with ⟨hpc, hplt, hsk⟩ | ⟨b, hbf, _, hbl, hsk⟩
    · -- by Definition 15
      left
      have hpsl : X.slotOf p.id = p.slot.toNat := by
        rcases hpc with hc | e
        · rcases hc with hc | hc | hc
          · exact hs _ 8 _ _ hc (Or.inl rfl)
          · exact hs _ 9 _ _ hc (Or.inr (Or.inl rfl))
          · exact hs _ 10 _ _ hc (Or.inr (Or.inr rfl))
        · rw [e, ← hg0]; exact hg
      refine ⟨hkw, p.id, ?_, ?_, ?_⟩
      · rcases hpc with hc | e
        · right
          rw [hpsl]
          rcases hc with hc | hc | hc
          · exact Or.inr (Or.inr ⟨i, hir, p.slot, hc, rfl⟩)
          · exact Or.inl ⟨i, hir, p.slot, hc, rfl⟩
          · exact Or.inr (Or.inl ⟨i, hir, p.slot, hc, rfl⟩)
        · left; rw [e]; exact hg0.symm
      · rw [hpsl, ← hk0]; exact UInt64.lt_iff_toNat_lt.mp hplt
      · intro x h1 h2
        rw [hpsl] at h1
        rw [← hk0] at h2
        have ex : (UInt64.ofNat x).toNat = x := toNat_ofNat_lt (by have := tm.ready.toNat_lt; omega)
        obtain ⟨id, h11⟩ := hsk (UInt64.ofNat x) (UInt64.lt_iff_toNat_lt.mpr (by rw [ex]; exact h1))
          (UInt64.lt_iff_toNat_lt.mpr (by rw [ex]; exact h2))
        exact ⟨i, hir, UInt64.ofNat x, id, h11, ex⟩
    · -- by a final block held here
      rcases UInt64.lt_or_eq_of_le hbl with hlt | heq
      · -- before the window's first slot, its own slot certified skipped: no network shows that
        exfalso
        obtain ⟨hf, eb⟩ := fin_of (τ := τ) (obs := obs) hs hbf
        have hfz := Live.FinH.sure hF hn cn hf
        obtain ⟨id, h11⟩ := hsk b.slot (UInt64.le_refl _) hlt
        have hsk' : (liveOf X R τ obs).held n (τ n i) (.skip (X.slotOf b.id)) :=
          ⟨i, Nat.le_refl _, b.slot, id, h11, eb.symm⟩
        exact Net.fin_skip hA hC hfz (hF.sure n hn cn _ _ hsk')
      · right; left
        obtain ⟨hf, eb⟩ := fin_of (τ := τ) (obs := obs) hs hbf
        exact ⟨b.id, by rw [eb, heq, hk0], Live.FinH.mono hF hf hir⟩
  · -- at the slot of a block final here
    right; left
    obtain ⟨hf, eb⟩ := fin_of (τ := τ) (obs := obs) hs hbf
    exact ⟨b.id, by rw [eb, hbs, hk0], Live.FinH.mono hF hf hir⟩
  · -- just after the block the node started from
    right; right
    have := UInt64.lt_iff_toNat_lt.mp hgt
    have := tm.slot.toNat_lt
    rw [← hk0, he, hg, UInt64.toNat_add]
    simp only [UInt64.toNat_one]
    rw [Nat.mod_eq_of_lt (by omega)]

/-- **The rules of `THonest` that `Voter`'s code keeps**, for a correct node in surroundings as `Env` says:
where its deadlines come from (`arm`), and its votes to notarize (`held`) and notar-fallback votes (`nf`). -/
theorem voter_timed (hA : X.A1) (hC : X.Correct) (hF : (liveOf X R τ obs).Fair)
    (hfirst : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1)) {n : N} (hn : n ∈ X.nodes) (cn : X.correct n = true)
    (e : Env X R τ obs n) :
    let V := tliveOf X R τ obs leader sent blk
    (∀ k0 k r, V.armed n k0 k r → X.wstart k0 = X.wstart k ∧ k0 ≤ k ∧
      ((k0 = X.wstart k ∧ ∃ p, V.toLive.ReadyH n r k0 p) ∨ (∃ h, X.slotOf h = k0 ∧ V.toLive.FinH n r h) ∨
        k0 = X.slotOf X.genesis + 1)) ∧
    (∀ k h u, (Vote.notar k h, u) ∈ X.votes n → ∃ t, t ≤ u ∧ V.block n k t h) ∧
    (∀ k h u, (Vote.notarFallback k h, u) ∈ X.votes n →
      ∃ x u', (x, u') ∈ X.votes n ∧ u' ≤ u ∧ x.initial = true ∧ x.slot = k ∧ x ≠ .notar k h) :=
  ⟨voter_arm hA hC hF hn cn e.ids e.slots e.gslot e.genesis hfirst e.three,
    voter_held e.ids e.mono e.votes, voter_nf e.ids e.votes⟩

end

end Voter.Stream
