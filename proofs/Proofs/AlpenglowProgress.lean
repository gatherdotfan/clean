import Proofs.AlpenglowSafety

/-!
# Alpenglow keeps going: Lemmas 36 to 42, for a network of nodes

`Proofs.AlpenglowSafety` proves that a network of correct nodes never finalizes two blocks off one chain.
Here, over the same network, are the white paper's liveness lemmas that need no timing (Section 3.2,
Lemmas 36 to 42). Assume byzantine stake under a fifth (Assumption 1), every vote of a correct node
reaching every correct node some time, and the slot after the genesis block's opening a window. Then in
every later slot every correct node sets the timeout and votes (Lemmas 42 and 36), and every correct
node's Pool counts a skip certificate or a notar-fallback certificate (Lemma 40) (`progress`).

**What a node sees** (`Live`): when each vote of each node is in its Pool (`obs`), and when it set the
timeout of each slot (`timeout`). `Fair` says three things. What is in a Pool stays there. A correct
node's vote in a correct node's Pool was cast by it, before. Every vote of a correct node reaches every
correct node's Pool, some time. `Seen` is a count of `q` fifths of the stake in a node's Pool.

**What a correct node does** (`LHonest`), by Algorithm 1 on its Pool's events (Definitions 15 and 16):
* A timeout set for a slot leads to a vote in it, to notarize or to skip (the step of Lemma 36).
* `SafeToSkip`: once it voted in a slot, if its Pool shows, for every block, two fifths of the stake
  voting to skip or for another block, it casts a skip or skip-fallback vote there. The exception is a
  slot where it cast its finalization vote. (For the block with the most votes this is Definition 16's
  count, and it then holds for every block.)
* `SafeToNotar`: once it voted in a slot, it votes to notarize a block or casts a notar-fallback vote
  for it, with the same exception. This needs its Pool to show Definition 16's stake for the block, and
  either the slot opens its window or its Pool shows a notar-fallback certificate for the block's
  parent. The node must know the parent, so this assumes, as the paper's proof of Lemma 39 does, that a
  correct node gets hold of a block that correct nodes voted for.
* Once its Pool shows a parent ready for a slot opening a window (Definition 15), it sets the timeouts of
  the window (Lemma 34).
* It set a timeout only for a window it found ready, from a slot of the window on (Corollary 35). It
  found it ready either on Definition 15's terms, or on the parent of a block finalized (`ByFinal`, this
  client's departure).

These are stated here, and not yet derived from `Voter`. `Proofs.AlpenglowLive` proves the matching
steps for the one-node model of Algorithms 1 and 2.

Theorem 2 (a correct leader's blocks are finalized after GST) needs the network's timing, and is not
here.
-/

set_option linter.unusedSectionVars false

namespace Alpenglow.Safety

open Alpenglow

variable {N H : Type}

namespace Net

variable (X : Net N H)

/-- The first slot of the window of `k`: the last slot opening a window at or before `k` (`0` if none). -/
def wstart : Nat → Nat
  | 0 => 0
  | k + 1 => if X.first (k + 1) = true then k + 1 else wstart k

variable {X}

theorem wstart_le : ∀ k, X.wstart k ≤ k
  | 0 => Nat.le_refl _
  | k + 1 => by
    simp only [wstart]
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (wstart_le k)

theorem wstart_first {k : Nat} (h : X.first k = true) : X.wstart k = k := by
  cases k with
  | zero => rfl
  | succ k => simp [wstart, h]

theorem wstart_succ {k : Nat} (h : X.first (k + 1) = false) : X.wstart (k + 1) = X.wstart k := by
  simp [wstart, h]

/-- Past a slot `w0` opening a window, the window of `k` opens at a slot opening a window, at `w0` or after. -/
theorem wstart_ge {w0 : Nat} (h0 : X.first w0 = true) : ∀ k, w0 ≤ k → w0 ≤ X.wstart k ∧ X.first (X.wstart k) = true
  | 0, hk => by
    have : w0 = 0 := by omega
    subst this; exact ⟨Nat.le_refl _, by rw [wstart_first h0]; exact h0⟩
  | k + 1, hk => by
    cases hf : X.first (k + 1)
    · rw [wstart_succ hf]
      rcases Nat.eq_or_lt_of_le hk with e | e
      · rw [← e] at hf; rw [hf] at h0; cases h0
      · exact wstart_ge h0 k (by omega)
    · rw [wstart_first hf]; exact ⟨hk, hf⟩

/-- No slot opens a window strictly after `wstart k`, up to `k`. -/
theorem wstart_none : ∀ k j, X.wstart k < j → j ≤ k → X.first j = false
  | 0, j, h1, h2 => by simp [wstart] at h1; omega
  | k + 1, j, h1, h2 => by
    cases hf : X.first (k + 1)
    · rw [wstart_succ hf] at h1
      rcases Nat.eq_or_lt_of_le h2 with e | e
      · rw [e]; exact hf
      · exact wstart_none k j h1 (by omega)
    · rw [wstart_first hf] at h1; omega

/-- Slots in one window, past its first: the one before is in the window too. -/
theorem wstart_pred {k : Nat} (h : X.first k = false) (hk : 0 < k) : X.wstart (k - 1) = X.wstart k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp [wstart_succ h]

end Net

/-! ## Stake, again -/

namespace Net

variable {X : Net N H}

theorem st_cover {T A B : N → Bool} (h : ∀ n, T n = true → A n = true ∨ B n = true) : X.st T ≤ X.st A + X.st B := by
  have e := X.sum_or_and A B X.nodes
  have m := X.sum_mono (S := T) (T := fun n => A n || B n) (fun n hn => by
    rcases h n hn with h | h <;> simp [h]) X.nodes
  unfold st; omega

/-- With Assumption 1, the correct nodes hold more than four fifths of the stake. -/
theorem st_correct (hA : X.A1) : 4 * X.total < 5 * X.st X.correct := by
  have := st_cover (X := X) (T := fun _ => true) (A := X.correct) (B := fun n => !X.correct n)
    (fun n _ => by cases X.correct n <;> simp)
  unfold A1 at hA; unfold total byz at *; omega

/-- Something true of each node of a list, from some time on, is true of all of them from some time on. -/
theorem eventually_all {α : Type} (P : α → Nat → Prop) (hm : ∀ a t t', P a t → t ≤ t' → P a t') :
    ∀ l : List α, (∀ a ∈ l, ∃ t, P a t) → ∃ t, ∀ a ∈ l, P a t
  | [], _ => ⟨0, by simp⟩
  | a :: l, h => by
    obtain ⟨t1, h1⟩ := h a (List.mem_cons_self ..)
    obtain ⟨t2, h2⟩ := eventually_all P hm l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨max t1 t2, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hm _ _ _ h1 (Nat.le_max_left _ _)
    · exact hm _ _ _ (h2 b hb) (Nat.le_max_right _ _)

theorem initial_cases {x : Vote H} {s : Nat} (hi : x.initial = true) (hs : x.slot = s) :
    (∃ h, x = .notar s h) ∨ x = .skip s := by
  cases x <;> simp [Vote.initial, Vote.slot] at hi hs <;> subst hs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl

end Net

/-! ## What a node sees, and what a correct node does -/

/-- When each vote is in each node's Pool, and when each node set the timeout of each slot. -/
structure Live (X : Net N H) where
  obs : N → Nat → N → Vote H → Prop
  timeout : N → Nat → Nat → Prop

namespace Live

variable {X : Net N H} (V : Live X)

/-- A count of `q` fifths of the stake in `v`'s Pool at time `t`, for votes meeting `ok`. -/
def Seen (v : N) (t q : Nat) (ok : Vote H → Prop) : Prop :=
  ∃ S : N → Bool, q * X.total ≤ 5 * X.st S ∧ ∀ n ∈ X.nodes, S n = true → ∃ x, V.obs v t n x ∧ ok x

/-- Definition 15 in `v`'s Pool at time `t`: `p` is certified (or the genesis block), and every slot
strictly between `p`'s and `w` is certified skipped. -/
def ReadySeen (v : N) (t w : Nat) (p : H) : Prop :=
  (p = X.genesis ∨ V.Seen v t 3 (fun x => x = .notar (X.slotOf p) p ∨ x = .notarFallback (X.slotOf p) p)) ∧
    X.slotOf p < w ∧ ∀ i, X.slotOf p < i → i < w → V.Seen v t 3 (fun x => x = .skip i ∨ x = .skipFallback i)

/-- What is in a Pool stays; a correct node's vote in a correct node's Pool was cast before; every
correct node's vote reaches every correct node's Pool. -/
structure Fair : Prop where
  mono : ∀ v t t' n x, V.obs v t n x → t ≤ t' → V.obs v t' n x
  sound : ∀ v t n x, V.obs v t n x → n ∈ X.nodes → X.correct n = true → X.cast n t (· = x)
  deliver : ∀ v ∈ X.nodes, X.correct v = true → ∀ n ∈ X.nodes, X.correct n = true →
    ∀ x u, (x, u) ∈ X.votes n → ∃ t, V.obs v t n x

/-- `v` voted in slot `s`, to notarize or to skip, before `t`. -/
def VotedBy (v : N) (s t : Nat) : Prop := ∃ x u, (x, u) ∈ X.votes v ∧ u < t ∧ x.initial = true ∧ x.slot = s

/-- What a correct node does, on its Pool (see the module doc). -/
structure LHonest (v : N) : Prop where
  tvote : ∀ s t, V.timeout v s t → ∃ x u, (x, u) ∈ X.votes v ∧ x.initial = true ∧ x.slot = s
  sfire : ∀ s t, VotedBy (X := X) v s t →
    (∀ h0, V.Seen v t 2 (fun x => x = .skip s ∨ ∃ h, h ≠ h0 ∧ x = .notar s h)) →
    (∃ u, (Vote.skip s, u) ∈ X.votes v ∨ (Vote.skipFallback s, u) ∈ X.votes v) ∨ ∃ u, (Vote.final s, u) ∈ X.votes v
  nfire : ∀ s h t, VotedBy (X := X) v s t →
    (V.Seen v t 2 (· = .notar s h) ∨
      (V.Seen v t 3 (fun x => x = .notar s h ∨ x = .skip s) ∧ V.Seen v t 1 (· = .notar s h))) →
    (X.first s = true ∨ V.Seen v t 3 (fun x => x = .notar (X.slotOf (X.parent h)) (X.parent h) ∨
      x = .notarFallback (X.slotOf (X.parent h)) (X.parent h))) →
    (∃ u, (Vote.notar s h, u) ∈ X.votes v ∨ (Vote.notarFallback s h, u) ∈ X.votes v) ∨
      ∃ u, (Vote.final s, u) ∈ X.votes v
  ready : ∀ s p t, X.first s = true → V.ReadySeen v t s p → ∀ k, X.wstart k = s → ∃ t', V.timeout v k t'
  readyOf : ∀ s t, V.timeout v s t → ∃ w p t', X.wstart s ≤ w ∧ w ≤ s ∧ (V.ReadySeen v t' w p ∨ X.ByFinal t' w p)

def LCorrect : Prop := ∀ v ∈ X.nodes, X.correct v = true → V.LHonest v

variable {V}

theorem Seen.mono (hF : V.Fair) {v : N} {t t' q : Nat} {ok : Vote H → Prop} (h : V.Seen v t q ok) (ht : t ≤ t') :
    V.Seen v t' q ok := by
  obtain ⟨S, hq, hS⟩ := h
  exact ⟨S, hq, fun n hn hs => by obtain ⟨x, ho, hx⟩ := hS n hn hs; exact ⟨x, hF.mono _ _ _ _ _ ho ht, hx⟩⟩

theorem ReadySeen.mono (hF : V.Fair) {v : N} {t t' w : Nat} {p : H} (h : V.ReadySeen v t w p) (ht : t ≤ t') :
    V.ReadySeen v t' w p := by
  obtain ⟨hg, hl, hs⟩ := h
  exact ⟨hg.imp id (fun h => h.mono hF ht), hl, fun i h1 h2 => (hs i h1 h2).mono hF ht⟩

/-- What a correct node's Pool counts is a certificate, in the sense of `Backed`. -/
theorem Seen.backed (hF : V.Fair) {v : N} {t q : Nat} {ok : Vote H → Prop} (h : V.Seen v t q ok) : X.Backed t q ok := by
  obtain ⟨S, hq, hS⟩ := h
  refine ⟨S, hq, fun n hn hs hc => ?_⟩
  obtain ⟨x, ho, hx⟩ := hS n hn hs
  obtain ⟨y, u, hy, hu, rfl⟩ := hF.sound _ _ _ _ ho hn hc
  exact ⟨y, u, hy, hu, hx⟩

/-- Votes cast by every correct node, each meeting `ok`, are counted, some time, in every correct node's
Pool, as more than four fifths of the stake. -/
theorem all_seen (hA : X.A1) (hF : V.Fair) {ok : Vote H → Prop}
    (h : ∀ n ∈ X.nodes, X.correct n = true → ∃ x u, (x, u) ∈ X.votes n ∧ ok x) {w : N} (hw : w ∈ X.nodes)
    (cw : X.correct w = true) : ∃ t, V.Seen w t 3 ok := by
  obtain ⟨t, ht⟩ := Net.eventually_all (fun n t => X.correct n = true → ∃ x, V.obs w t n x ∧ ok x)
    (fun n t t' h1 h2 c => by obtain ⟨x, ho, hx⟩ := h1 c; exact ⟨x, hF.mono _ _ _ _ _ ho h2, hx⟩) X.nodes
    (fun n hn => by
      by_cases c : X.correct n = true
      · obtain ⟨x, u, hx, hok⟩ := h n hn c
        obtain ⟨t, ho⟩ := hF.deliver w hw cw n hn c x u hx
        exact ⟨t, fun _ => ⟨x, ho, hok⟩⟩
      · exact ⟨0, fun c' => absurd c' c⟩)
  have := Net.st_correct hA
  exact ⟨t, X.correct, by omega, fun n hn c => ht n hn c⟩

/-- Some correct nodes' votes, from a set `U`, are all in `v`'s Pool, some time. -/
theorem some_seen (hF : V.Fair) {U : N → Bool} {ok : Vote H → Prop}
    (h : ∀ n ∈ X.nodes, U n = true → X.correct n = true ∧ ∃ x u, (x, u) ∈ X.votes n ∧ ok x) {v : N}
    (hv : v ∈ X.nodes) (cv : X.correct v = true) :
    ∃ t, ∀ n ∈ X.nodes, U n = true → ∃ x, V.obs v t n x ∧ ok x := by
  refine Net.eventually_all (fun n t => U n = true → ∃ x, V.obs v t n x ∧ ok x)
    (fun n t t' h1 h2 c => by obtain ⟨x, ho, hx⟩ := h1 c; exact ⟨x, hF.mono _ _ _ _ _ ho h2, hx⟩) X.nodes
    (fun n hn => ?_)
  by_cases hu : U n = true
  · obtain ⟨c, x, u, hx, hok⟩ := h n hn hu
    obtain ⟨t, ho⟩ := hF.deliver v hv cv n hn c x u hx
    exact ⟨t, fun _ => ⟨x, ho, hok⟩⟩
  · exact ⟨0, fun c' => absurd c' hu⟩

/-! ## Lemmas 37 and 38: a slot without many votes for one block is skipped -/

/-- Every correct node's Pool counts, some time, a skip certificate for `k`. -/
def AllSkip (V : Live X) (k : Nat) : Prop :=
  ∀ w ∈ X.nodes, X.correct w = true → ∃ t, V.Seen w t 3 (fun x => x = .skip k ∨ x = .skipFallback k)

/-- Every correct node's Pool counts, some time, a notar-fallback certificate for `h` in slot `k`. -/
def AllNf (V : Live X) (k : Nat) (h : H) : Prop :=
  ∀ w ∈ X.nodes, X.correct w = true → ∃ t, V.Seen w t 3 (fun x => x = .notar k h ∨ x = .notarFallback k h)

/-- **Lemma 36.** A correct node that set the timeout of a slot votes in it, to notarize or to skip. -/
theorem timeout_vote (hL : V.LCorrect) {v : N} (hv : v ∈ X.nodes) (cv : X.correct v = true) {s t : Nat}
    (ht : V.timeout v s t) : ∃ x u, (x, u) ∈ X.votes v ∧ x.initial = true ∧ x.slot = s :=
  (hL v hv cv).tvote s t ht

/-- **Lemma 37.** A correct node's finalization vote in a slot comes with correct nodes holding more than
two fifths of the stake who voted to notarize one block there. -/
theorem final_many (hA : X.A1) (hC : X.Correct) {v : N} (hv : v ∈ X.nodes) (cv : X.correct v = true)
    {s u : Nat} (hf : (Vote.final s, u) ∈ X.votes v) : ∃ h, Net.Many X s h := by
  obtain ⟨h, _, _, _, hc⟩ := (hC v hv cv).final s u hf
  obtain ⟨C, hCs, hCm⟩ := X.core hA hc
  refine ⟨h, C, by omega, fun n hn hc' => ?_⟩
  obtain ⟨c, x, w, hx, _, rfl⟩ := hCm n hn hc'
  exact ⟨c, w, hx⟩

/-- **Lemma 38.** If every correct node set the timeout of slot `s`, every correct node's Pool counts a
skip certificate for `s`, or correct nodes holding more than two fifths of the stake voted to notarize one
block in `s`. -/
theorem skip_or_many (hA : X.A1) (hC : X.Correct) (hF : V.Fair) (hL : V.LCorrect) (s : Nat)
    (hT : ∀ v ∈ X.nodes, X.correct v = true → ∃ t, V.timeout v s t) :
    V.AllSkip s ∨ ∃ h, Net.Many X s h := by
  classical
  by_cases hm : ∃ h, Net.Many X s h
  · exact Or.inr hm
  refine Or.inl (fun w hw cw => all_seen hA hF (fun v hv cv => ?_) hw cw)
  -- every correct node votes in `s`
  have hvote : ∀ n ∈ X.nodes, X.correct n = true → ∃ x u, (x, u) ∈ X.votes n ∧ x.initial = true ∧ x.slot = s :=
    fun n hn cn => by obtain ⟨t, ht⟩ := hT n hn cn; exact timeout_vote hL hn cn ht
  -- `v`'s Pool holds all of their votes in `s`, some time
  obtain ⟨t1, ht1⟩ := some_seen hF (U := X.correct) (ok := fun x => x.initial = true ∧ x.slot = s)
    (fun n hn cn => ⟨cn, by obtain ⟨x, u, hx, hi, hs⟩ := hvote n hn cn; exact ⟨x, u, hx, hi, hs⟩⟩) hv cv
  obtain ⟨x0, u0, hx0, i0, s0⟩ := hvote v hv cv
  have hvb : VotedBy (X := X) v s (max t1 (u0 + 1)) := ⟨x0, u0, hx0, by omega, i0, s0⟩
  -- then, for every block `h0`, two fifths of the stake voted to skip, or for another block
  have hsafe : ∀ h0, V.Seen v (max t1 (u0 + 1)) 2 (fun x => x = .skip s ∨ ∃ h, h ≠ h0 ∧ x = .notar s h) := by
    intro h0
    let B : N → Bool := fun n => X.correct n && decide (∃ u, (Vote.notar s h0, u) ∈ X.votes n)
    let S : N → Bool := fun n => X.correct n && !decide (∃ u, (Vote.notar s h0, u) ∈ X.votes n)
    have hB : 5 * X.st B ≤ 2 * X.total := by
      refine Nat.le_of_not_lt (fun hlt => hm ⟨h0, B, hlt, fun n hn hb => ?_⟩)
      simp only [B, Bool.and_eq_true, decide_eq_true_eq] at hb
      exact hb
    have hc1 := Net.st_correct hA
    have hc2 := Net.st_cover (X := X) (T := X.correct) (A := S) (B := B) (fun n hn => by
      by_cases e : ∃ u, (Vote.notar s h0, u) ∈ X.votes n <;> simp [S, B, hn, e])
    refine ⟨S, by omega, fun n hn hsn => ?_⟩
    simp only [S, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hsn
    obtain ⟨cn, hno⟩ := hsn
    obtain ⟨x, ho, hi, hs⟩ := ht1 n hn cn
    refine ⟨x, hF.mono _ _ _ _ _ ho (Nat.le_max_left _ _), ?_⟩
    rcases Net.initial_cases hi hs with ⟨h, rfl⟩ | rfl
    · refine Or.inr ⟨h, fun e => ?_, rfl⟩
      subst e
      obtain ⟨y, u, hy, _, e⟩ := hF.sound _ _ _ _ ho hn cn
      subst e
      exact hno ⟨u, hy⟩
    · exact Or.inl rfl
  rcases (hL v hv cv).sfire s _ hvb hsafe with ⟨u, hu | hu⟩ | ⟨u, hu⟩
  · exact ⟨_, u, hu, Or.inl rfl⟩
  · exact ⟨_, u, hu, Or.inr rfl⟩
  · exact (hm (final_many hA hC hv cv hu)).elim

/-! ## Lemma 39: a block with many votes is certified -/

/-- The step of Lemma 39: a block voted for by correct nodes holding more than two fifths of the stake,
in a slot whose timeout every correct node set, whose parent each correct node's Pool certifies (unless
the slot opens its window), gets a notar-fallback certificate in every correct node's Pool. -/
theorem many_step (hA : X.A1) (hC : X.Correct) (hF : V.Fair) (hL : V.LCorrect) {s : Nat} {h : H}
    (hT : ∀ v ∈ X.nodes, X.correct v = true → ∃ t, V.timeout v s t) (hm : Net.Many X s h)
    (hp : ∀ v ∈ X.nodes, X.correct v = true → X.first s = true ∨ ∃ t, V.Seen v t 3 (fun x =>
      x = .notar (X.slotOf (X.parent h)) (X.parent h) ∨ x = .notarFallback (X.slotOf (X.parent h)) (X.parent h))) :
    V.AllNf s h := by
  intro w hw cw
  refine all_seen hA hF (fun v hv cv => ?_) hw cw
  obtain ⟨U, hU, hUm⟩ := hm
  obtain ⟨t0, ht0⟩ := hT v hv cv
  obtain ⟨x0, u0, hx0, i0, s0⟩ := timeout_vote hL hv cv ht0
  obtain ⟨t1, ht1⟩ := some_seen hF (U := U) (ok := (· = Vote.notar s h))
    (fun n hn hu => by obtain ⟨c, u, hx⟩ := hUm n hn hu; exact ⟨c, _, u, hx, rfl⟩) hv cv
  obtain ⟨t2, hpar⟩ : ∃ t2, ∀ t, t2 ≤ t → X.first s = true ∨ V.Seen v t 3 (fun x =>
      x = .notar (X.slotOf (X.parent h)) (X.parent h) ∨ x = .notarFallback (X.slotOf (X.parent h)) (X.parent h)) := by
    rcases hp v hv cv with hf | ⟨t2, ht2⟩
    · exact ⟨0, fun _ _ => Or.inl hf⟩
    · exact ⟨t2, fun t ht => Or.inr (ht2.mono hF ht)⟩
  have hs1 : V.Seen v (max t1 (max t2 (u0 + 1))) 2 (· = Vote.notar s h) :=
    Seen.mono hF ⟨U, by omega, ht1⟩ (Nat.le_max_left _ _)
  rcases (hL v hv cv).nfire s h (max t1 (max t2 (u0 + 1))) ⟨x0, u0, hx0, by omega, i0, s0⟩ (Or.inl hs1)
      (hpar _ (by omega)) with ⟨u, hu | hu⟩ | ⟨u, hu⟩
  · exact ⟨_, u, hu, Or.inl rfl⟩
  · exact ⟨_, u, hu, Or.inr rfl⟩
  · -- a finalization vote follows the node's own vote to notarize a notarized block: by Lemma 25, `h`
    obtain ⟨h', u', _, hv', hc'⟩ := (hC v hv cv).final s u hu
    have e := Net.many_notar hC hc' ⟨U, hU, hUm⟩
    subst e
    exact ⟨_, u', hv', Or.inl rfl⟩

theorem many_slot (hC : X.Correct) {s : Nat} {h : H} (hm : Net.Many X s h) : X.slotOf h = s := by
  obtain ⟨U, hU, hUm⟩ := hm
  obtain ⟨n, hn, hu⟩ := X.sum_pos _ (show 0 < X.st U by omega)
  obtain ⟨c, u, hx⟩ := hUm n hn hu
  exact (hC n hn c).notarSlot s h u hx

/-- **Lemma 39.** In a window whose slots' timeouts every correct node set, a block voted for by correct
nodes holding more than two fifths of the stake gets a notar-fallback certificate in every correct node's
Pool. By induction from the window's first slot: the nodes that voted for a block past it voted for its
parent in the slot before (Lemma 30). -/
theorem many_nf (hA : X.A1) (hC : X.Correct) (hF : V.Fair) (hL : V.LCorrect) {ws : Nat}
    (hws : X.first ws = true)
    (hT : ∀ k, X.wstart k = ws → ∀ v ∈ X.nodes, X.correct v = true → ∃ t, V.timeout v k t) :
    ∀ d (h : H), X.wstart (ws + d) = ws → Net.Many X (ws + d) h → V.AllNf (ws + d) h := by
  intro d
  induction d with
  | zero => exact fun h hw hm => many_step hA hC hF hL (hT _ hw) hm (fun _ _ _ => Or.inl hws)
  | succ d ih =>
    intro h hw hm
    have hw1 : X.wstart (ws + d + 1) = ws := hw
    have hf : X.first (ws + d + 1) = false := by
      cases e : X.first (ws + d + 1)
      · rfl
      · rw [Net.wstart_first e] at hw1; omega
    have hw' : X.wstart (ws + d) = ws := by rw [← Net.wstart_succ hf]; exact hw1
    -- the voters for `h` voted for its parent in the slot before
    obtain ⟨U, hU, hUm⟩ := hm
    have hmp : Net.Many X (ws + d) (X.parent h) := by
      refine ⟨U, hU, fun n hn hu => ?_⟩
      obtain ⟨c, u, hx⟩ := hUm n hn hu
      obtain ⟨u', hx'⟩ := (hC n hn c).chain _ h u hx hf
      exact ⟨c, u', by simpa using hx'⟩
    have hsl := many_slot hC hmp
    refine many_step hA hC hF hL (hT _ hw) ⟨U, hU, hUm⟩ (fun v hv cv => Or.inr ?_)
    rw [hsl]
    exact ih (X.parent h) hw' hmp v hv cv

/-! ## Lemmas 40 and 41: every window is followed by a ready one -/

/-- The slots of the window opening at `ws`, up to the slot before the next window `sp`. -/
theorem in_window {ws sp : Nat} (hws : X.first ws = true) (hwin : X.wstart (sp - 1) = ws) {j : Nat}
    (h1 : ws ≤ j) (h2 : j < sp) : X.wstart j = ws := by
  obtain ⟨g1, g2⟩ := Net.wstart_ge hws j h1
  have g3 := Net.wstart_le (X := X) j
  refine Nat.le_antisymm (Nat.le_of_not_lt (fun hlt => ?_)) g1
  have := Net.wstart_none (X := X) (sp - 1) (X.wstart j) (by omega) (by omega)
  rw [this] at g2; cases g2

/-- **Lemma 40.** In a window whose slots' timeouts every correct node set, each slot gets, in every
correct node's Pool, a skip certificate, or a notar-fallback certificate for a block of the slot. -/
theorem window_cert (hA : X.A1) (hC : X.Correct) (hF : V.Fair) (hL : V.LCorrect) {ws : Nat}
    (hws : X.first ws = true)
    (hT : ∀ k, X.wstart k = ws → ∀ v ∈ X.nodes, X.correct v = true → ∃ t, V.timeout v k t)
    {k : Nat} (hk : ws ≤ k) (hkw : X.wstart k = ws) :
    V.AllSkip k ∨ ∃ h, X.slotOf h = k ∧ V.AllNf k h := by
  rcases skip_or_many hA hC hF hL k (hT k hkw) with hs | ⟨h, hm⟩
  · exact Or.inl hs
  · obtain ⟨d, rfl⟩ : ∃ d, k = ws + d := ⟨k - ws, by omega⟩
    exact Or.inr ⟨h, many_slot hC hm, many_nf hA hC hF hL hws hT d h hkw hm⟩

theorem eventually_lt (P : Nat → Nat → Prop) (hm : ∀ i t t', P i t → t ≤ t' → P i t') :
    ∀ n, (∀ i, i < n → ∃ t, P i t) → ∃ t, ∀ i, i < n → P i t
  | 0, _ => ⟨0, fun i h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, h => by
    obtain ⟨t1, h1⟩ := eventually_lt P hm n (fun i hi => h i (by omega))
    obtain ⟨t2, h2⟩ := h n (by omega)
    refine ⟨max t1 t2, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i n with e | e
    · exact hm _ _ _ (h1 i e) (Nat.le_max_left _ _)
    · have : i = n := by omega
      subst this; exact hm _ _ _ h2 (Nat.le_max_right _ _)

/-- Below `b`, from `a`: `P` holds everywhere, or there is a highest slot it fails at. -/
theorem highest (P : Nat → Prop) (a : Nat) :
    ∀ b, (∀ k, a ≤ k → k < b → P k) ∨ ∃ k, a ≤ k ∧ k < b ∧ ¬ P k ∧ ∀ k', k < k' → k' < b → P k'
  | 0 => Or.inl (fun k _ h => absurd h (Nat.not_lt_zero _))
  | b + 1 => by
    classical
    rcases highest P a b with hl | ⟨k, h1, h2, h3, h4⟩
    · by_cases hb : P b
      · refine Or.inl (fun k e1 e2 => ?_)
        rcases Nat.lt_or_ge k b with e | e
        · exact hl k e1 e
        · have : k = b := by omega
          subst this; exact hb
      · by_cases hab : a ≤ b
        · exact Or.inr ⟨b, hab, by omega, hb, fun k' e1 e2 => by omega⟩
        · exact Or.inl (fun k e1 e2 => by omega)
    · by_cases hb : P b
      · refine Or.inr ⟨k, h1, by omega, h3, fun k' e1 e2 => ?_⟩
        rcases Nat.lt_or_ge k' b with e | e
        · exact h4 k' e1 e
        · have : k' = b := by omega
          subst this; exact hb
      · exact Or.inr ⟨b, by omega, by omega, hb, fun k' e1 e2 => by omega⟩

/-- Skip certificates for the slots `a` up to `b`, each some time in `v`'s Pool, are all in it some time. -/
theorem skips_seen (hF : V.Fair) {v : N} {a b : Nat}
    (h : ∀ i, a ≤ i → i < b → ∃ t, V.Seen v t 3 (fun x => x = .skip i ∨ x = .skipFallback i)) :
    ∃ t, ∀ i, a ≤ i → i < b → V.Seen v t 3 (fun x => x = .skip i ∨ x = .skipFallback i) := by
  obtain ⟨t, ht⟩ := eventually_lt (fun j t => V.Seen v t 3 (fun x => x = .skip (a + j) ∨ x = .skipFallback (a + j)))
    (fun _ _ _ h1 h2 => h1.mono hF h2) (b - a) (fun j hj => h (a + j) (by omega) (by omega))
  refine ⟨t, fun i h1 h2 => ?_⟩
  have := ht (i - a) (by omega)
  rwa [show a + (i - a) = i by omega] at this

/-- **Lemma 41.** If every correct node set the timeouts of a window's slots, every correct node sets the
timeouts of the next window's: every correct node's Pool shows a parent ready for its first slot. -/
theorem next_window (hA : X.A1) (hC : X.Correct) (hF : V.Fair) (hL : V.LCorrect) {ws sp : Nat}
    (hws : X.first ws = true) (hsp : X.first sp = true) (hlt : ws < sp) (hwin : X.wstart (sp - 1) = ws)
    (hT : ∀ k, X.wstart k = ws → ∀ v ∈ X.nodes, X.correct v = true → ∃ t, V.timeout v k t) :
    ∀ k, X.wstart k = sp → ∀ v ∈ X.nodes, X.correct v = true → ∃ t, V.timeout v k t := by
  intro k hk v hv cv
  suffices hr : ∃ p t, V.ReadySeen v t sp p by
    obtain ⟨p, t, hr⟩ := hr
    exact (hL v hv cv).ready sp p t hsp hr k hk
  rcases highest V.AllSkip ws sp with hall | ⟨k0, h1, h2, hbad, habove⟩
  · -- (i) every slot of the window is skipped: the parent the window opened on is ready for the next
    obtain ⟨t0, ht0⟩ := hT ws (Net.wstart_first hws) v hv cv
    obtain ⟨w, p, t', hw1, hw2, hr⟩ := (hL v hv cv).readyOf ws t0 ht0
    rw [Net.wstart_first hws] at hw1
    have e : w = ws := by omega
    subst e
    obtain ⟨T, hTs⟩ := skips_seen hF (v := v) (a := w) (b := sp) (fun i e1 e2 => hall i e1 e2 v hv cv)
    rcases hr with ⟨hg, hl, hs⟩ | ⟨b, hfin, _, hle, hsk⟩
    · refine ⟨p, max t' T, hg.imp id (fun h => h.mono hF (Nat.le_max_left _ _)), by omega, fun i e1 e2 => ?_⟩
      rcases Nat.lt_or_ge i w with e | e
      · exact (hs i e1 e).mono hF (Nat.le_max_left _ _)
      · exact (hTs i e e2).mono hF (Nat.le_max_right _ _)
    · -- a block finalized in a slot up to the window's first, with every slot from it skipped: none
      exfalso
      rcases Nat.lt_or_ge (X.slotOf b) w with e | e
      · exact Net.fin_skip hA hC hfin (hsk _ (Nat.le_refl _) e)
      · have e' : X.slotOf b = w := by omega
        obtain ⟨t3, h3⟩ := hall w (Nat.le_refl _) hlt v hv cv
        exact Net.fin_skip hA hC hfin (by rw [e']; exact h3.backed hF)
  · -- (ii) the highest slot of the window not skipped has a notar-fallback certificate
    rcases window_cert hA hC hF hL hws hT h1 (in_window hws hwin h1 h2) with hs | ⟨h, hsl, hn⟩
    · exact absurd hs hbad
    · obtain ⟨t0, ht0⟩ := hn v hv cv
      obtain ⟨T, hTs⟩ := skips_seen hF (v := v) (a := k0 + 1) (b := sp)
        (fun i e1 e2 => habove i (by omega) e2 v hv cv)
      refine ⟨h, max t0 T, Or.inr ?_, by omega, fun i e1 e2 => ?_⟩
      · rw [hsl]; exact ht0.mono hF (Nat.le_max_left _ _)
      · exact (hTs i (by omega) e2).mono hF (Nat.le_max_right _ _)

/-! ## Lemma 42: every correct node sets the timeouts of every slot -/

/-- **Lemma 42.** If every correct node set the timeouts of a window's slots, every correct node sets the
timeout of every slot from it on. By induction over the windows, from Lemma 41. -/
theorem all_timeouts (hA : X.A1) (hC : X.Correct) (hF : V.Fair) (hL : V.LCorrect) {w0 : Nat}
    (h0 : X.first w0 = true)
    (hbase : ∀ k, X.wstart k = w0 → ∀ v ∈ X.nodes, X.correct v = true → ∃ t, V.timeout v k t) :
    ∀ k, w0 ≤ k → ∀ v ∈ X.nodes, X.correct v = true → ∃ t, V.timeout v k t := by
  have win : ∀ n ws, ws ≤ n → w0 ≤ ws → X.first ws = true →
      ∀ k, X.wstart k = ws → ∀ v ∈ X.nodes, X.correct v = true → ∃ t, V.timeout v k t := by
    intro n
    induction n with
    | zero =>
      intro ws hn hle _
      have e : ws = w0 := by omega
      subst e; exact hbase
    | succ n ih =>
      intro ws hn hle hf
      rcases Nat.eq_or_lt_of_le hle with e | hlt
      · subst e; exact hbase
      · obtain ⟨g1, g2⟩ := Net.wstart_ge h0 (ws - 1) (by omega)
        have g3 := Net.wstart_le (X := X) (ws - 1)
        exact next_window hA hC hF hL g2 hf (by omega) rfl (ih _ (by omega) g1 g2)
  intro k hk
  obtain ⟨g1, g2⟩ := Net.wstart_ge h0 k hk
  exact win _ _ (Nat.le_refl _) g1 g2 k rfl

/-- Lemmas 42, 36 and 40 together, from the start: if the slot after the genesis block's opens a window
(so the genesis block is ready for it), then in every slot after the genesis block's, every correct node
votes, and every correct node's Pool counts a skip certificate, or a notar-fallback certificate for a
block of the slot. -/
theorem progress (hA : X.A1) (hC : X.Correct) (hF : V.Fair) (hL : V.LCorrect)
    (h0 : X.first (X.slotOf X.genesis + 1) = true) :
    ∀ k, X.slotOf X.genesis < k →
      (∀ v ∈ X.nodes, X.correct v = true → ∃ x u, (x, u) ∈ X.votes v ∧ x.initial = true ∧ x.slot = k) ∧
      (V.AllSkip k ∨ ∃ h, X.slotOf h = k ∧ V.AllNf k h) := by
  have hbase : ∀ k, X.wstart k = X.slotOf X.genesis + 1 → ∀ v ∈ X.nodes, X.correct v = true →
      ∃ t, V.timeout v k t := fun k hk v hv cv =>
    (hL v hv cv).ready _ X.genesis 0 h0 ⟨Or.inl rfl, by omega, fun i e1 e2 => by omega⟩ k hk
  have hall := all_timeouts hA hC hF hL h0 hbase
  intro k hk
  refine ⟨fun v hv cv => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hall k hk v hv cv
    exact timeout_vote hL hv cv ht
  · obtain ⟨g1, g2⟩ := Net.wstart_ge h0 k hk
    exact window_cert hA hC hF hL g2 (fun j hj => hall j (by have := Net.wstart_le (X := X) j; omega))
      (Net.wstart_le k) rfl

end Live

end Alpenglow.Safety
