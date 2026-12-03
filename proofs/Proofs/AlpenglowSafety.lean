import Proofs.Alpenglow

/-!
# Alpenglow is safe: Theorem 1, for a network of nodes

`Proofs.Alpenglow` proves what one correct node's votes satisfy. Here are many nodes, each with stake,
fewer than a fifth of it byzantine (Assumption 1), and the white paper's safety argument (Section 3.1,
Lemmas 21-33) is carried out over them, ending in Theorem 1: if correct nodes finalize a block `b` in slot
`s` and a block `b'` in a slot `s' ≥ s`, then `b'` is a descendant of `b` (`safety`).

**The network** (`Net`). The nodes (a list) with their stake; which are correct; the votes each node cast,
each with the time it was cast; the blocks, as collision resistance lets the paper treat them: a hash names
one block, with its slot (`slotOf`) and its parent's hash (`parent`); the block every correct node started
from (`genesis`); and which slots open a leader window (`first`).

**Certificates** (Table 6, Definition 20). A certificate *exists before time `t`* (`Backed`) when a set of
nodes holding enough stake signed it and every correct one of them really cast a matching vote before `t`.
Byzantine nodes may sign anything. The certificates and stake counts a correct node acts on exist in
this sense: that is what its Pool checks (Definitions 12 and 13), and `Proofs.VoterSafety` states it of
what `Voter` is told.

**A correct node** (`Honest`) casts its votes by Algorithms 1 and 2 on Pool events that are true:
* Lemma 22 and Lemma 24 (proven of every run in `Proofs.Alpenglow`);
* a notarization vote is for a block of its slot; it builds on the node's own vote in the slot before
  (Algorithm 2, line 11), or, in a slot that opens a window, on a parent that was ready (Definition 15:
  certified, or the genesis block, with every slot between certified skipped) - or on the parent of a
  block finalized before (`ByFinal`, the departure this client makes; see below);
* a finalization vote comes after its notarization vote for a block with a notarization certificate;
* a notar-fallback vote is cast on `SafeToNotar` (Definition 16): enough stake voted for the block, and in
  a slot that does not open its window, its parent is certified (or is the genesis block);
* a skip-fallback vote is cast on `SafeToSkip` (Definition 16): for every block, two fifths of the stake
  voted to skip, or for another block.
Each certificate and each stake count a node acts on existed before its vote (`Backed` at the vote's
time). Votes to notarize are only for slots after the genesis block's.

**The departure.** This client, as Agave does, lets a node that sees a block finalized take the block's
parent as ready for its slot (`Voter`'s `ByFinal`). The paper's proof of Lemma 33 does not cover that.
It is safe all the same, and here proven so: the first correct vote for such a block was cast before it
was final, so on a parent that was ready by Definition 15; that is where vote times are used.

What is not here: the link from `Voter`'s runs to `Honest` (`Proofs.VoterSafety`), and liveness.
-/

set_option linter.unusedSectionVars false

namespace Alpenglow.Safety

open Alpenglow

variable {N H : Type}

/-- The votes a node cast, each with the time it was cast: any set of them, finite or not. A node that
keeps going casts infinitely many, so a list would not do for liveness (`Proofs.AlpenglowProgress`). -/
structure VoteSet (H : Type) where
  has : Vote H × Nat → Prop

instance : Membership (Vote H × Nat) (VoteSet H) := ⟨fun s x => s.has x⟩

/-- The votes of a list. -/
def VoteSet.ofList (l : List (Vote H × Nat)) : VoteSet H := ⟨fun x => x ∈ l⟩

@[simp] theorem VoteSet.mem_ofList {l : List (Vote H × Nat)} {x : Vote H × Nat} : x ∈ VoteSet.ofList l ↔ x ∈ l := Iff.rfl

/-- The nodes, their stake and votes, and the blocks. -/
structure Net (N H : Type) where
  nodes : List N
  stake : N → Nat
  correct : N → Bool
  /-- The votes each node cast, each with the time it was cast. -/
  votes : N → VoteSet H
  slotOf : H → Nat
  parent : H → H
  genesis : H
  first : Nat → Bool

namespace Net

variable (X : Net N H)

/-! ## Stake -/

def sum (S : N → Bool) : List N → Nat
  | [] => 0
  | n :: l => (if S n = true then X.stake n else 0) + sum S l

/-- The stake of the nodes in `S`. -/
def st (S : N → Bool) : Nat := X.sum S X.nodes

def total : Nat := X.st (fun _ => true)

def byz : Nat := X.st (fun n => !X.correct n)

/-- Assumption 1: byzantine nodes hold less than 20% of the stake. -/
def A1 : Prop := 5 * X.byz < X.total

theorem sum_mono {S T : N → Bool} (h : ∀ n, S n = true → T n = true) : ∀ l, X.sum S l ≤ X.sum T l
  | [] => Nat.le_refl _
  | n :: l => by
    have ih := sum_mono h l
    simp only [sum]
    cases hs : S n
    · cases T n <;> simp <;> omega
    · simp [h n hs]; omega

theorem sum_or_and (A B : N → Bool) : ∀ l,
    X.sum A l + X.sum B l = X.sum (fun n => A n || B n) l + X.sum (fun n => A n && B n) l
  | [] => rfl
  | n :: l => by
    have ih := sum_or_and A B l
    simp only [sum]
    rcases Bool.eq_false_or_eq_true (A n) with ha | ha <;> rcases Bool.eq_false_or_eq_true (B n) with hb | hb <;>
      simp [ha, hb] <;> omega

theorem sum_split (S c : N → Bool) : ∀ l, X.sum S l = X.sum (fun n => S n && c n) l + X.sum (fun n => S n && !c n) l
  | [] => rfl
  | n :: l => by
    have ih := sum_split S c l
    simp only [sum]
    rcases Bool.eq_false_or_eq_true (S n) with ha | ha <;> rcases Bool.eq_false_or_eq_true (c n) with hb | hb <;>
      simp [ha, hb] <;> omega

theorem sum_pos {S : N → Bool} : ∀ l, 0 < X.sum S l → ∃ n ∈ l, S n = true
  | [], h => by simp [sum] at h
  | n :: l, h => by
    simp only [sum] at h
    cases hs : S n
    · obtain ⟨m, hm, hm'⟩ := sum_pos l (by simpa [hs] using h)
      exact ⟨m, List.mem_cons_of_mem _ hm, hm'⟩
    · exact ⟨n, List.mem_cons_self .., hs⟩

theorem st_le (S : N → Bool) : X.st S ≤ X.total := X.sum_mono (fun _ _ => rfl) _

/-- Two sets holding more than all the stake between them share a node. -/
theorem meet {A B : N → Bool} (h : X.total < X.st A + X.st B) : ∃ n ∈ X.nodes, A n = true ∧ B n = true := by
  have e := X.sum_or_and A B X.nodes
  have h1 := X.st_le (fun n => A n || B n)
  have h2 : 0 < X.st (fun n => A n && B n) := by unfold st at *; omega
  obtain ⟨n, hn, hab⟩ := X.sum_pos _ h2
  simp only [Bool.and_eq_true] at hab
  exact ⟨n, hn, hab⟩

/-- The stake of a set is at most that of its correct nodes, plus the byzantine stake. -/
theorem st_core (S : N → Bool) : X.st S ≤ X.st (fun n => S n && X.correct n) + X.byz := by
  have e := X.sum_split S X.correct X.nodes
  have : X.sum (fun n => S n && !X.correct n) X.nodes ≤ X.byz :=
    X.sum_mono (fun n h => by simp only [Bool.and_eq_true] at h; exact h.2) _
  unfold st; omega

/-! ## Votes and certificates -/

/-- Node `n` cast a vote meeting `ok` before time `t`. -/
def cast (n : N) (t : Nat) (ok : Vote H → Prop) : Prop := ∃ x u, (x, u) ∈ X.votes n ∧ u < t ∧ ok x

/-- Table 6, Definition 20: a certificate (or a count of votes) of `q` fifths of the stake for votes
meeting `ok`, before time `t`: nodes holding that stake, each correct one of which cast such a vote
before `t`. -/
def Backed (t q : Nat) (ok : Vote H → Prop) : Prop :=
  ∃ S : N → Bool, q * X.total ≤ 5 * X.st S ∧ ∀ n ∈ X.nodes, S n = true → X.correct n = true → X.cast n t ok

def notarCert (t s : Nat) (h : H) : Prop := X.Backed t 3 (· = .notar s h)
def nfCert (t s : Nat) (h : H) : Prop := X.Backed t 3 (fun x => x = .notar s h ∨ x = .notarFallback s h)
def skipCert (t s : Nat) : Prop := X.Backed t 3 (fun x => x = .skip s ∨ x = .skipFallback s)
def finalCert (t s : Nat) : Prop := X.Backed t 3 (· = .final s)
def fastCert (t s : Nat) (h : H) : Prop := X.Backed t 4 (· = .notar s h)

/-- Definition 14: block `h` of slot `s` is finalized, fast or slow, by certificates before `t`. -/
def Finalized (t s : Nat) (h : H) : Prop := X.fastCert t s h ∨ (X.finalCert t s ∧ X.notarCert t s h)

/-- Definition 15, `ParentReady(s, p)` before `t`: `p` is certified (or is the genesis block), and every
slot strictly between `p`'s and `s` is certified skipped. -/
def Ready (t s : Nat) (p : H) : Prop :=
  (p = X.genesis ∨ X.nfCert t (X.slotOf p) p) ∧ X.slotOf p < s ∧ ∀ k, X.slotOf p < k → k < s → X.skipCert t k

/-- The departure: `p` is the parent of a block `b` finalized before `t`, and every slot from `b`'s to
`s` is certified skipped. -/
def ByFinal (t s : Nat) (p : H) : Prop :=
  ∃ b, X.Finalized t (X.slotOf b) b ∧ X.parent b = p ∧ X.slotOf b ≤ s ∧
    ∀ k, X.slotOf b ≤ k → k < s → X.skipCert t k

/-- Definition 5: `b` descends from `a` (or is `a`), following parent links. -/
inductive Desc (a : H) : H → Prop
  | refl : Desc a a
  | up {b : H} : Desc a (X.parent b) → Desc a b

/-- What a correct node's votes satisfy (see the module doc). -/
structure Honest (l : VoteSet H) : Prop where
  one : ∀ x t y u, (x, t) ∈ l → (y, u) ∈ l → x.initial = true → y.initial = true → x.slot = y.slot → x = y
  finalAlone : ∀ s t y u, (Vote.final s, t) ∈ l → (y, u) ∈ l → y.slot = s → y.bad = false
  above : ∀ s h t, (Vote.notar s h, t) ∈ l → X.slotOf X.genesis < s
  notarSlot : ∀ s h t, (Vote.notar s h, t) ∈ l → X.slotOf h = s
  final : ∀ s t, (Vote.final s, t) ∈ l → ∃ h u, u ≤ t ∧ (Vote.notar s h, u) ∈ l ∧ X.notarCert t s h
  chain : ∀ s h t, (Vote.notar s h, t) ∈ l → X.first s = false → ∃ u, (Vote.notar (s - 1) (X.parent h), u) ∈ l
  ready : ∀ s h t, (Vote.notar s h, t) ∈ l → X.first s = true →
    X.Ready t s (X.parent h) ∨ X.ByFinal t s (X.parent h)
  nfStake : ∀ s h t, (Vote.notarFallback s h, t) ∈ l →
    X.Backed t 2 (· = .notar s h) ∨
      (X.Backed t 3 (fun x => x = .notar s h ∨ x = .skip s) ∧ X.Backed t 1 (· = .notar s h))
  nfParent : ∀ s h t, (Vote.notarFallback s h, t) ∈ l → X.first s = false →
    X.parent h = X.genesis ∨ X.nfCert t (X.slotOf (X.parent h)) (X.parent h)
  sfStake : ∀ s t, (Vote.skipFallback s, t) ∈ l → ∀ h0,
    X.Backed t 2 (fun x => x = .skip s ∨ ∃ h, h ≠ h0 ∧ x = .notar s h)

/-- Every correct node is `Honest`. -/
def Correct : Prop := ∀ n ∈ X.nodes, X.correct n = true → X.Honest (X.votes n)

/-! ## Lemma 21: the correct nodes behind a certificate -/

theorem backed_mono {t q : Nat} {ok ok' : Vote H → Prop} (h : ∀ x, ok x → ok' x) (hb : X.Backed t q ok) :
    X.Backed t q ok' := by
  obtain ⟨S, hq, hS⟩ := hb
  refine ⟨S, hq, fun n hn hs hc => ?_⟩
  obtain ⟨x, u, hx, hu, hok⟩ := hS n hn hs hc
  exact ⟨x, u, hx, hu, h x hok⟩

/-- **Lemma 21.** Behind a count of `q` fifths of the stake are correct nodes holding more than
`q - 1` fifths, each of which cast a matching vote. -/
theorem core (hA : X.A1) {t q : Nat} {ok : Vote H → Prop} (h : X.Backed t q ok) :
    ∃ C : N → Bool, q * X.total < 5 * X.st C + X.total ∧
      ∀ n ∈ X.nodes, C n = true → X.correct n = true ∧ X.cast n t ok := by
  obtain ⟨S, hq, hS⟩ := h
  refine ⟨fun n => S n && X.correct n, ?_, fun n hn hc => ?_⟩
  · have := X.st_core S
    unfold A1 at hA
    generalize q * X.total = Q at *
    omega
  · simp only [Bool.and_eq_true] at hc
    exact ⟨hc.2, hS n hn hc.1 hc.2⟩

/-- A count of at least a fifth of the stake has a correct node behind it. -/
theorem someone (hA : X.A1) {t q : Nat} {ok : Vote H → Prop} (h : X.Backed t q ok) (hq : 1 ≤ q) :
    ∃ n ∈ X.nodes, X.correct n = true ∧ X.cast n t ok := by
  obtain ⟨C, hC, hm⟩ := X.core hA h
  have : X.total ≤ q * X.total := Nat.le_mul_of_pos_left _ hq
  have h0 : 0 < X.st C := by generalize q * X.total = Q at *; omega
  obtain ⟨n, hn, hc⟩ := X.sum_pos _ h0
  obtain ⟨c, hcast⟩ := hm n hn hc
  exact ⟨n, hn, c, hcast⟩

/-! ## One correct node's votes -/

section
variable {X}

theorem notar_notar {l : VoteSet H} (hh : X.Honest l) {s : Nat} {h h' : H} {t u : Nat}
    (h1 : (Vote.notar s h, t) ∈ l) (h2 : (Vote.notar s h', u) ∈ l) : h = h' := by
  have := hh.one _ _ _ _ h1 h2 rfl rfl rfl
  cases this; rfl

theorem notar_skip {l : VoteSet H} (hh : X.Honest l) {s : Nat} {h : H} {t u : Nat}
    (h1 : (Vote.notar s h, t) ∈ l) (h2 : (Vote.skip s, u) ∈ l) : False := by
  have := hh.one _ _ _ _ h1 h2 rfl rfl rfl
  cases this

end

/-! ## Lemmas 23 and 25-28: what a finalized block rules out -/

variable {X}

/-- Correct nodes holding more than two fifths of the stake, each of which voted to notarize `h` in
slot `s`. -/
def Many (X : Net N H) (s : Nat) (h : H) : Prop :=
  ∃ U : N → Bool, 2 * X.total < 5 * X.st U ∧
    ∀ n ∈ X.nodes, U n = true → X.correct n = true ∧ ∃ u, (Vote.notar s h, u) ∈ X.votes n

/-- **Lemma 25.** If correct nodes with more than two fifths of the stake voted to notarize `h'`, no other
block of the slot is notarized. -/
theorem many_notar (hC : X.Correct) {t s : Nat} {h h' : H} (hn : X.notarCert t s h) (hm : Many X s h') :
    h' = h := by
  obtain ⟨T, hT, hTm⟩ := hn
  obtain ⟨U, hU, hUm⟩ := hm
  obtain ⟨n, hn, ht, hu⟩ := X.meet (A := T) (B := U) (by omega)
  obtain ⟨c, u, hv⟩ := hUm n hn hu
  obtain ⟨x, w, hx, _, rfl⟩ := hTm n hn ht c
  exact notar_notar (hC n hn c) hv hx

/-- **Lemma 26.** At most one block is notarized in a slot. -/
theorem notar_unique (hA : X.A1) (hC : X.Correct) {t t' s : Nat} {h h' : H} (h1 : X.notarCert t s h)
    (h2 : X.notarCert t' s h') : h' = h := by
  obtain ⟨C, hCs, hCm⟩ := X.core hA h2
  refine many_notar hC h1 ⟨C, by omega, fun n hn hc => ?_⟩
  obtain ⟨c, x, u, hx, _, rfl⟩ := hCm n hn hc
  exact ⟨c, u, hx⟩

theorem fin_notar {t s : Nat} {h : H} (hf : X.Finalized t s h) : X.notarCert t s h := by
  rcases hf with ⟨S, hq, hS⟩ | ⟨_, hn⟩
  · exact ⟨S, by omega, hS⟩
  · exact hn

theorem notar_nf {t s : Nat} {h : H} (hn : X.notarCert t s h) : X.nfCert t s h :=
  X.backed_mono (fun _ e => Or.inl e) hn

/-- What a correct node's notar-fallback vote is backed by, against correct nodes holding more than
three fifths of the stake who voted to notarize `h`: it is for `h`. -/
theorem fast_nfvote (hC : X.Correct) {s : Nat} {h h' : H} {V : N → Bool} (hV : 3 * X.total < 5 * X.st V)
    (hVm : ∀ n ∈ X.nodes, V n = true → X.correct n = true ∧ ∃ u, (Vote.notar s h, u) ∈ X.votes n)
    {m : N} (hm : m ∈ X.nodes) (cm : X.correct m = true) {t : Nat} (hv : (Vote.notarFallback s h', t) ∈ X.votes m) :
    h' = h := by
  rcases (hC m hm cm).nfStake s h' t hv with ⟨S, hq, hS⟩ | ⟨⟨S, hq, hS⟩, _⟩
  · obtain ⟨n, hn, hvn, hs⟩ := X.meet (A := V) (B := S) (by omega)
    obtain ⟨c, u, hu⟩ := hVm n hn hvn
    obtain ⟨x, w, hx, _, rfl⟩ := hS n hn hs c
    exact notar_notar (hC n hn c) hx hu
  · obtain ⟨n, hn, hvn, hs⟩ := X.meet (A := V) (B := S) (by omega)
    obtain ⟨c, u, hu⟩ := hVm n hn hvn
    obtain ⟨x, w, hx, _, hx'⟩ := hS n hn hs c
    rcases hx' with rfl | rfl
    · exact notar_notar (hC n hn c) hx hu
    · exact (notar_skip (hC n hn c) hu hx).elim

/-- **Lemmas 23 and 28 (ii), and (i).** Beside a finalized block, no other block of its slot has a
notarization or notar-fallback certificate. -/
theorem fin_nf (hA : X.A1) (hC : X.Correct) {t t' s : Nat} {h h' : H} (hf : X.Finalized t s h)
    (hn : X.nfCert t' s h') : h' = h := by
  rcases hf with hfast | ⟨hfin, hnot⟩
  · obtain ⟨V, hV, hVm⟩ := X.core hA hfast
    have hVm' : ∀ n ∈ X.nodes, V n = true → X.correct n = true ∧ ∃ u, (Vote.notar s h, u) ∈ X.votes n := by
      intro n hn hv
      obtain ⟨c, x, u, hx, _, rfl⟩ := hVm n hn hv
      exact ⟨c, u, hx⟩
    obtain ⟨T, hT, hTm⟩ := hn
    obtain ⟨n, hn, hvn, ht⟩ := X.meet (A := V) (B := T) (by omega)
    obtain ⟨c, u, hu⟩ := hVm' n hn hvn
    obtain ⟨x, w, hx, _, hx'⟩ := hTm n hn ht c
    rcases hx' with rfl | rfl
    · exact notar_notar (hC n hn c) hx hu
    · exact fast_nfvote hC (by omega) hVm' hn c hx
  · obtain ⟨V, hV, hVm⟩ := X.core hA hfin
    obtain ⟨T, hT, hTm⟩ := hn
    obtain ⟨n, hn, hvn, ht⟩ := X.meet (A := V) (B := T) (by omega)
    obtain ⟨c, x, u, hx, _, rfl⟩ := hVm n hn hvn
    have hh := hC n hn c
    obtain ⟨y, w, hy, _, hy'⟩ := hTm n hn ht c
    obtain ⟨h2, u2, _, hv2, hc2⟩ := hh.final s u hx
    have e2 := notar_unique hA hC hnot hc2
    subst e2
    rcases hy' with rfl | rfl
    · exact notar_notar hh hy hv2
    · have := hh.finalAlone s u _ w hx hy rfl
      simp [Vote.bad] at this

/-- **Lemmas 23 and 28 (iii).** A finalized block's slot has no skip certificate. -/
theorem fin_skip (hA : X.A1) (hC : X.Correct) {t t' s : Nat} {h : H} (hf : X.Finalized t s h)
    (hk : X.skipCert t' s) : False := by
  obtain ⟨T, hT, hTm⟩ := hk
  rcases hf with hfast | ⟨hfin, _⟩
  · obtain ⟨V, hV, hVm⟩ := X.core hA hfast
    obtain ⟨n, hn, hvn, ht⟩ := X.meet (A := V) (B := T) (by omega)
    obtain ⟨c, x, u, hx, _, rfl⟩ := hVm n hn hvn
    obtain ⟨y, w, hy, _, hy'⟩ := hTm n hn ht c
    rcases hy' with rfl | rfl
    · exact notar_skip (hC n hn c) hx hy
    · obtain ⟨S, hq, hS⟩ := (hC n hn c).sfStake s w hy h
      obtain ⟨m, hm, hvm, hs⟩ := X.meet (A := V) (B := S) (by omega)
      obtain ⟨cm, x2, u2, hx2, _, rfl⟩ := hVm m hm hvm
      obtain ⟨z, w2, hz, _, hz'⟩ := hS m hm hs cm
      rcases hz' with rfl | ⟨h3, hne, rfl⟩
      · exact notar_skip (hC m hm cm) hx2 hz
      · exact hne (notar_notar (hC m hm cm) hx2 hz).symm
  · obtain ⟨V, hV, hVm⟩ := X.core hA hfin
    obtain ⟨n, hn, hvn, ht⟩ := X.meet (A := V) (B := T) (by omega)
    obtain ⟨c, x, u, hx, _, rfl⟩ := hVm n hn hvn
    obtain ⟨y, w, hy, _, hy'⟩ := hTm n hn ht c
    have := (hC n hn c).finalAlone s u y w hx hy (by rcases hy' with rfl | rfl <;> rfl)
    rcases hy' with rfl | rfl <;> simp [Vote.bad] at this

/-- **Lemma 25, for a finalized block.** -/
theorem fin_many (hC : X.Correct) {t s : Nat} {h h' : H} (hf : X.Finalized t s h) (hm : Many X s h') :
    h' = h := many_notar hC (fin_notar hf) hm

/-- A finalized block had a correct node's vote to notarize it before. -/
theorem fin_early (hA : X.A1) (hC : X.Correct) {t s : Nat} {h : H} (hf : X.Finalized t s h) :
    ∃ n ∈ X.nodes, X.correct n = true ∧ ∃ u, u < t ∧ (Vote.notar s h, u) ∈ X.votes n := by
  rcases hf with hfast | ⟨hfin, hnot⟩
  · obtain ⟨n, hn, c, x, u, hx, hu, rfl⟩ := X.someone hA hfast (by decide)
    exact ⟨n, hn, c, u, hu, hx⟩
  · obtain ⟨n, hn, c, x, u, hx, hu, rfl⟩ := X.someone hA hfin (by decide)
    obtain ⟨h2, u2, hle, hv2, hc2⟩ := (hC n hn c).final s u hx
    have e2 := notar_unique hA hC hnot hc2
    subst e2
    exact ⟨n, hn, c, u2, by omega, hv2⟩

/-! ## Lemmas 29-31: who voted for a certified block -/

/-- **Lemma 29.** A block with a notarization or notar-fallback certificate has a correct node's vote to
notarize it. -/
theorem nf_voter (hA : X.A1) (hC : X.Correct) {t s : Nat} {h : H} (hn : X.nfCert t s h) :
    ∃ n ∈ X.nodes, X.correct n = true ∧ ∃ u, (Vote.notar s h, u) ∈ X.votes n := by
  obtain ⟨n, hn, c, x, u, hx, _, hx'⟩ := X.someone hA hn (by decide)
  rcases hx' with rfl | rfl
  · exact ⟨n, hn, c, u, hx⟩
  · rcases (hC n hn c).nfStake s h u hx with hb | ⟨_, hb⟩
    · obtain ⟨m, hm, cm, y, w, hy, _, rfl⟩ := X.someone hA hb (by decide)
      exact ⟨m, hm, cm, w, hy⟩
    · obtain ⟨m, hm, cm, y, w, hy, _, rfl⟩ := X.someone hA hb (by decide)
      exact ⟨m, hm, cm, w, hy⟩

/-- Lemma 31's two cases, for block `h` of slot `s`: correct nodes with more than two fifths of the
stake voted to notarize it, or a correct node cast a notar-fallback vote for it. -/
def Two (X : Net N H) (s : Nat) (h : H) : Prop :=
  Many X s h ∨ ∃ n ∈ X.nodes, X.correct n = true ∧ ∃ u, (Vote.notarFallback s h, u) ∈ X.votes n

theorem nf_two (hA : X.A1) {t s : Nat} {h : H} (hn : X.nfCert t s h) : Two X s h := by
  obtain ⟨C, hCs, hCm⟩ := X.core hA hn
  by_cases hf : ∃ n ∈ X.nodes, X.correct n = true ∧ ∃ u, (Vote.notarFallback s h, u) ∈ X.votes n
  · exact Or.inr hf
  · refine Or.inl ⟨C, by omega, fun n hn hc => ?_⟩
    obtain ⟨c, x, u, hx, _, hx'⟩ := hCm n hn hc
    rcases hx' with rfl | rfl
    · exact ⟨c, u, hx⟩
    · exact (hf ⟨n, hn, c, u, hx⟩).elim

/-- **Lemma 31's step.** Down a correct node's notarization votes in a window (Lemma 30), the two cases
carry over from a block to its parent. -/
theorem two_step (hA : X.A1) (hC : X.Correct) {v : N} (hv : v ∈ X.nodes) (cv : X.correct v = true)
    {s : Nat} {h : H} {t : Nat} (hvote : (Vote.notar s h, t) ∈ X.votes v) (hfirst : X.first s = false)
    (h2 : Two X s h) : Two X (s - 1) (X.parent h) := by
  rcases h2 with ⟨U, hU, hUm⟩ | ⟨n, hn, c, u, hu⟩
  · refine Or.inl ⟨U, hU, fun n hn hu => ?_⟩
    obtain ⟨c, u, hx⟩ := hUm n hn hu
    exact ⟨c, (hC n hn c).chain s h u hx hfirst⟩
  · obtain ⟨w, hw⟩ := (hC v hv cv).chain s h t hvote hfirst
    rcases (hC n hn c).nfParent s h u hu hfirst with hg | hp
    · have h1 := (hC v hv cv).notarSlot _ _ _ hw
      have h2 := (hC v hv cv).above _ _ _ hw
      rw [hg] at h1; omega
    · rw [(hC v hv cv).notarSlot _ _ _ hw] at hp
      exact nf_two hA hp

/-! ## Lemmas 32 and 33, and Theorem 1 -/

theorem Desc.trans {a b c : H} (h1 : X.Desc a b) (h2 : X.Desc b c) : X.Desc a c := by
  induction h2 with
  | refl => exact h1
  | up _ ih => exact .up ih

theorem Desc.parent {a b : H} (h : X.Desc a b) (hne : a ≠ b) : X.Desc a (X.parent b) := by
  cases h with
  | refl => exact (hne rfl).elim
  | up h => exact h

/-- Lemma 30, walked down from a correct node's vote to notarize `h` in slot `s` above `si`: either it
reaches slot `si + 1` inside the window, or a slot opening a window, above `si`. -/
theorem walk (hA : X.A1) (hC : X.Correct) {v : N} (hv : v ∈ X.nodes) (cv : X.correct v = true) (si : Nat) :
    ∀ s (h : H) t, (Vote.notar s h, t) ∈ X.votes v → Two X s h → si < s →
      (∃ h' u, (Vote.notar (si + 1) h', u) ∈ X.votes v ∧ Two X (si + 1) h' ∧ X.first (si + 1) = false ∧
          (∃ u', (Vote.notar si (X.parent h'), u') ∈ X.votes v) ∧ X.Desc h' h) ∨
      (∃ s' h' t', si < s' ∧ s' ≤ s ∧ X.first s' = true ∧ (Vote.notar s' h', t') ∈ X.votes v ∧ X.Desc h' h ∧
          (s' = s → h' = h ∧ t' = t)) := by
  intro s
  induction s with
  | zero => intro _ _ _ _ h; omega
  | succ k ih =>
    intro h t hvote h2 hlt
    cases hf : X.first (k + 1)
    · obtain ⟨u, hu⟩ := (hC v hv cv).chain (k + 1) h t hvote hf
      simp only [Nat.add_sub_cancel] at hu
      have h2' : Two X k (X.parent h) := by
        simpa using two_step hA hC hv cv hvote hf h2
      by_cases e : k = si
      · subst e
        exact Or.inl ⟨h, t, hvote, h2, hf, ⟨u, hu⟩, .refl⟩
      · rcases ih (X.parent h) u hu h2' (by omega) with ⟨h', u', a, b, c, d, e⟩ | ⟨s', h', t', a, b, c, d, e, _⟩
        · exact Or.inl ⟨h', u', a, b, c, d, .up e⟩
        · exact Or.inr ⟨s', h', t', a, by omega, c, d, .up e, fun x => by omega⟩
    · exact Or.inr ⟨k + 1, h, t, hlt, Nat.le_refl _, hf, hvote, .refl, fun _ => ⟨rfl, rfl⟩⟩

/-- **Lemmas 32 and 33.** Every block with a notarization or notar-fallback certificate in a slot at or
after a finalized block's descends from it. -/
theorem descends (hA : X.A1) (hC : X.Correct) {t0 si : Nat} {bi : H} (hf : X.Finalized t0 si bi) :
    ∀ n s (h : H) t, s < n → X.nfCert t s h → si ≤ s → X.Desc bi h := by
  -- the finalized block's slot is above the genesis block's
  obtain ⟨ni, hni, ci, ui, _, hvi⟩ := fin_early hA hC hf
  have hgi : X.slotOf X.genesis < si := (hC ni hni ci).above _ _ _ hvi
  have hsi : X.slotOf bi = si := (hC ni hni ci).notarSlot _ _ _ hvi
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ihs =>
    intro s h t hsn hcert hle
    -- the parent of a block voted for in a slot opening a window, above `si`, descends from `bi`
    have opening : ∀ s' (h' : H) t', si < s' → s' ≤ s → X.Ready t' s' (X.parent h') →
        X.Desc bi (X.parent h') := by
      intro s' h' t' hlt hle' ⟨hg, hpl, hsk⟩
      rcases Nat.lt_trichotomy (X.slotOf (X.parent h')) si with hp | hp | hp
      · exact (fin_skip hA hC hf (hsk si hp hlt)).elim
      · rcases hg with hg | hg
        · rw [hg] at hp; omega
        · rw [hp] at hg; rw [fin_nf hA hC hf hg]; exact .refl
      · rcases hg with hg | hg
        · rw [hg] at hp; omega
        · exact ihs _ _ _ (by omega) hg (by omega)
    -- the parent of a block finalized before, in a slot below `s`, descends from `bi`
    have byFinal : ∀ b t', X.Finalized t' (X.slotOf b) b → si < X.slotOf b → X.slotOf b < s →
        X.Desc bi (X.parent b) := by
      intro b t' hfb hlt hls
      have hd := ihs _ b t' (by omega) (notar_nf (fin_notar hfb)) (by omega)
      exact hd.parent (fun e => by rw [← e, hsi] at hlt; omega)
    -- now by the time of a correct node's vote to notarize `h`
    have inner : ∀ T u (v : N), u < T → v ∈ X.nodes → X.correct v = true → (Vote.notar s h, u) ∈ X.votes v →
        X.Desc bi h := by
      intro T
      induction T with
      | zero => intro _ _ h; omega
      | succ T iht =>
        intro u v hu hv cv hvote
        rcases Nat.eq_or_lt_of_le hle with e | hlt
        · subst e; rw [fin_nf hA hC hf hcert]; exact .refl
        rcases walk hA hC hv cv si s h u hvote (nf_two hA hcert) hlt with
          ⟨h', u', _, h2, hfirst, ⟨u2, hp⟩, hd⟩ | ⟨s', h', t', hlt', hle', hfirst, hvote', hd, hsame⟩
        · -- Lemma 32: inside the finalized block's window
          refine Desc.trans ?_ hd
          by_cases e : X.parent h' = bi
          · exact .up (by rw [e]; exact .refl)
          · exfalso
            rcases h2 with ⟨U, hU, hUm⟩ | ⟨m, hm, cm, w, hw⟩
            · refine e (fin_many hC hf ⟨U, hU, fun n hn hun => ?_⟩)
              obtain ⟨c, w, hw⟩ := hUm n hn hun
              obtain ⟨w', hw'⟩ := (hC n hn c).chain _ _ _ hw hfirst
              exact ⟨c, w', by simpa using hw'⟩
            · rcases (hC m hm cm).nfParent _ _ _ hw hfirst with hg | hp'
              · have h1 := (hC v hv cv).notarSlot _ _ _ hp
                have h2 := (hC v hv cv).above _ _ _ hp
                rw [hg] at h1; omega
              · rw [(hC v hv cv).notarSlot _ _ _ hp] at hp'
                exact e (fin_nf hA hC hf hp')
        · -- Lemma 33: a window opening after the finalized block's
          refine Desc.trans (.up ?_) hd
          rcases (hC v hv cv).ready _ _ _ hvote' hfirst with hr | ⟨b, hfb, hpb, hbs, hsk⟩
          · exact opening s' h' t' hlt' hle' hr
          · rw [← hpb]
            rcases Nat.eq_or_lt_of_le hbs with e | e
            · rcases Nat.eq_or_lt_of_le hle' with e' | e'
              · -- the block finalized is `h` itself: go to the first correct vote for it
                obtain ⟨rfl, rfl⟩ := hsame e'
                rw [e, e'] at hfb
                have hb := fin_nf hA hC hfb hcert
                obtain ⟨m, hm, cm, w, hw, hvm⟩ := fin_early hA hC hfb
                rw [← hb] at hvm
                have hsh := (hC v hv cv).notarSlot _ _ _ hvote
                rw [← hb]
                exact (iht w m (by omega) hm cm hvm).parent (fun x => by rw [← x, hsi] at hsh; omega)
              · exact byFinal b t' hfb (by omega) (by omega)
            · exact (fin_skip hA hC hfb (hsk _ (Nat.le_refl _) e)).elim
    obtain ⟨v, hv, cv, u, hvote⟩ := nf_voter hA hC hcert
    exact inner (u + 1) u v (by omega) hv cv hvote

/-- **Theorem 1 (safety).** If correct nodes finalize a block `b` in slot `s` and a block `b'` in a slot
`s' ≥ s`, then `b'` descends from `b`. -/
theorem safety (hA : X.A1) (hC : X.Correct) {t t' s s' : Nat} {b b' : H} (hf : X.Finalized t s b)
    (hf' : X.Finalized t' s' b') (hle : s ≤ s') : X.Desc b b' :=
  descends hA hC hf (s' + 1) s' b' t' (by omega) (notar_nf (fin_notar hf')) hle

/-- Two blocks finalized in the same slot are the same block. -/
theorem final_unique (hA : X.A1) (hC : X.Correct) {t t' s : Nat} {b b' : H} (hf : X.Finalized t s b)
    (hf' : X.Finalized t' s b') : b' = b :=
  fin_nf hA hC hf (notar_nf (fin_notar hf'))

end Net

end Alpenglow.Safety
