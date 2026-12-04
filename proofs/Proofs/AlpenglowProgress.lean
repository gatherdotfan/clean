import Proofs.AlpenglowSafety

/-!
# Alpenglow keeps going: Lemmas 36 to 42, for a network of nodes

`Proofs.AlpenglowSafety` proves that a network of correct nodes never finalizes two blocks off one chain.
Here, over the same network, are the white paper's liveness lemmas that need no timing (Section 3.2,
Lemmas 36 to 42), for nodes that, as this client does, stop working on the slots below a block they hold
final. The paper's Lemma 36 says every correct node votes in every slot; such a node does not. What
makes up for it is that each certificate a correct node holds reaches every correct node (Definition
13), so the others learn that block is final too, and go on from it.

**The result** (`keeps_going`). Assume byzantine stake under a fifth (Assumption 1), and that every vote
and every certificate a correct node has reaches every correct node some time. Then every correct node
gets to every slot: it sets the timeout of a slot from there on, or holds a block final from there on.
Nothing here says blocks are finalized; that needs the network's timing (Theorem 2).

**What a node sees** (`Live`): when each vote of each node is in its Pool (`obs`), and each certificate
(`held`), and when it set the timeout of each slot (`timeout`). `Fair` says:
* What is in a Pool stays there.
* A correct node's vote in a Pool was cast by it, before.
* Every correct node's vote reaches every correct node's Pool, some time.
* A correct node's Pool makes a certificate from votes that meet Table 6.
* A certificate in a correct node's Pool is true: nodes holding its stake signed it, each correct one
  having voted so.
* A certificate in a correct node's Pool reaches every correct node's Pool, some time.

**What a correct node does** (`LHonest`), by Algorithm 1 on its Pool:
* A timeout set for a slot leads to a vote in it, to notarize or to skip, unless the node holds a block
  final after it (Lemma 36's step; the node's root has moved past the slot).
* `SafeToSkip`: once it voted in a slot, if its Pool shows, for every block, two fifths of the stake
  voting to skip or for another block, it casts a skip or skip-fallback vote there. The exceptions are
  a slot where it cast its finalization vote, and a slot it holds a block final at or after. (For the
  block with the most votes this is Definition 16's count, and it then holds for every block.)
* `SafeToNotar`: once it voted in a slot, it votes to notarize a block or casts a notar-fallback vote
  for it, with the same exceptions. This needs its Pool to show Definition 16's stake for the block, and
  either the slot opens its window or its Pool certifies the block's parent. The node must know the
  parent, so this assumes, as the paper's proof of Lemma 39 does, that it gets hold of the block.
* A block ready for a window's first slot (Definition 15) covers the window (Lemma 34): the node sets
  the timeout of each slot of it, or holds a block final at or after the slot. This is asked only of
  slots after the genesis block's, like the next rule: a node does nothing at or below the block it
  started from, and a correct node's Pool finds nothing ready, or final, there (`ready_above`).
* A block it holds final covers its window from its slot on, or the node has a timeout in a later window
  already. This is the client's rule for a node that joins late: it takes the final block's parent as
  ready. It assumes the node gets hold of the block.
* At the start, the slot after the genesis block's covers its window.
* A timeout was set only from one of those three (Corollary 35).

These are stated here, and not yet derived from `Voter`.

**The proof.** Take the first slot `K` some correct node never gets to. Then no correct node does,
since what got one there is forwarded to the others. `K` opens a window: otherwise what got the node to
`K - 1` would cover `K` too. The paper's Lemmas 38 to 41 then run on a stage of the window before `K`,
which starts from one of three places. If some correct node holds a block of the window final, the stage
starts just after the highest such block, which every correct node then holds final. Otherwise it is the
whole window, found ready at its first slot, or the slots after the genesis block's. On the stage, every
correct node sets each timeout. Every slot gets a skip certificate, or a certificate for a block voted
for by more than two fifths of correct stake (Lemmas 38 and 39). So some block is ready for `K`
(Lemmas 40 and 41), and every correct node gets to `K`: a contradiction.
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

theorem wstart_mono {a : Nat} : ∀ b, a ≤ b → X.wstart a ≤ X.wstart b
  | 0, h => by
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | b + 1, h => by
    rcases Nat.eq_or_lt_of_le h with e | e
    · subst e; exact Nat.le_refl _
    · have ih := wstart_mono (a := a) b (by omega)
      cases hf : X.first (b + 1)
      · rw [wstart_succ hf]; exact ih
      · rw [wstart_first hf]; have := wstart_le (X := X) b; omega

theorem wstart_idem : ∀ k, X.wstart (X.wstart k) = X.wstart k
  | 0 => rfl
  | k + 1 => by
    cases hf : X.first (k + 1)
    · rw [wstart_succ hf]; exact wstart_idem k
    · rw [wstart_first hf]; exact wstart_first hf

/-- A slot between a slot's window start and it is in the same window. -/
theorem wstart_between {s w : Nat} (h1 : X.wstart s ≤ w) (h2 : w ≤ s) : X.wstart w = X.wstart s := by
  have a := wstart_mono (X := X) s h2
  have b := wstart_mono (X := X) w h1
  rw [wstart_idem] at b
  omega

/-- A window start past slot 0 opens a window. -/
theorem wstart_isFirst : ∀ k, 0 < X.wstart k → X.first (X.wstart k) = true
  | 0, h => by simp [wstart] at h
  | k + 1, h => by
    cases hf : X.first (k + 1)
    · rw [wstart_succ hf] at h ⊢; exact wstart_isFirst k h
    · rw [wstart_first hf]; exact hf

theorem lt_of_wstart_lt {a b : Nat} (h : X.wstart a < X.wstart b) : a < b :=
  Nat.lt_of_not_le (fun hle => absurd (wstart_mono (X := X) a hle) (Nat.not_le.mpr h))

/-- If a window opens just after `B`, a window that has a slot at or below `B` ends at or below it. -/
theorem le_of_wstart_eq {B w k : Nat} (hB : X.first (B + 1) = true) (hw : w ≤ B) (h : X.wstart k = X.wstart w) :
    k ≤ B := by
  refine Nat.le_of_not_lt (fun hk => ?_)
  have a := wstart_mono (X := X) k (show B + 1 ≤ k by omega)
  rw [wstart_first hB] at a
  have b := wstart_le (X := X) w
  omega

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

/-- A certificate in a Pool (Table 6): its kind, slot and block. -/
inductive Cert (B : Type) where
  | notar (s : Nat) (h : B)
  | nf (s : Nat) (h : B)
  | skip (s : Nat)
  | final (s : Nat)
  | fast (s : Nat) (h : B)

/-- The fifths of the stake a certificate needs. -/
def Cert.q : Cert H → Nat
  | .fast _ _ => 4
  | _ => 3

/-- The votes a certificate counts. -/
def Cert.ok : Cert H → Vote H → Prop
  | .notar s h => fun x => x = .notar s h
  | .nf s h => fun x => x = .notar s h ∨ x = .notarFallback s h
  | .skip s => fun x => x = .skip s ∨ x = .skipFallback s
  | .final s => fun x => x = .final s
  | .fast s h => fun x => x = .notar s h

/-- When each vote and each certificate is in each node's Pool, and when each node set the timeout of
each slot. -/
structure Live (X : Net N H) where
  obs : N → Nat → N → Vote H → Prop
  held : N → Nat → Cert H → Prop
  timeout : N → Nat → Nat → Prop

namespace Live

variable {X : Net N H} (V : Live X)

/-- A count of `q` fifths of the stake in `v`'s Pool at time `t`, for votes meeting `ok`. -/
def Seen (v : N) (t q : Nat) (ok : Vote H → Prop) : Prop :=
  ∃ S : N → Bool, q * X.total ≤ 5 * X.st S ∧ ∀ n ∈ X.nodes, S n = true → ∃ x, V.obs v t n x ∧ ok x

/-- `v`'s Pool holds a certificate that block `h` of slot `s` may be built on: notarization,
notar-fallback, or fast finalization. -/
def NfH (v : N) (t s : Nat) (h : H) : Prop :=
  V.held v t (.notar s h) ∨ V.held v t (.nf s h) ∨ V.held v t (.fast s h)

/-- `v`'s Pool holds certificates that block `b` is final (Definition 14). -/
def FinH (v : N) (t : Nat) (b : H) : Prop :=
  V.held v t (.fast (X.slotOf b) b) ∨ (V.held v t (.final (X.slotOf b)) ∧ V.held v t (.notar (X.slotOf b) b))

/-- Definition 15 in `v`'s Pool: `p` is certified (or the genesis block), and every slot strictly between
`p`'s and `w` is certified skipped. -/
def ReadyH (v : N) (t w : Nat) (p : H) : Prop :=
  (p = X.genesis ∨ V.NfH v t (X.slotOf p) p) ∧ X.slotOf p < w ∧ ∀ i, X.slotOf p < i → i < w → V.held v t (.skip i)

/-- What the network does (see the module doc). -/
structure Fair : Prop where
  mono : ∀ v t t' n x, V.obs v t n x → t ≤ t' → V.obs v t' n x
  hmono : ∀ v t t' c, V.held v t c → t ≤ t' → V.held v t' c
  sound : ∀ v t n x, V.obs v t n x → n ∈ X.nodes → X.correct n = true → X.cast n t (· = x)
  deliver : ∀ v ∈ X.nodes, X.correct v = true → ∀ n ∈ X.nodes, X.correct n = true →
    ∀ x u, (x, u) ∈ X.votes n → ∃ t, V.obs v t n x
  form : ∀ v ∈ X.nodes, X.correct v = true → ∀ t (c : Cert H), V.Seen v t c.q c.ok → V.held v t c
  sure : ∀ v ∈ X.nodes, X.correct v = true → ∀ t (c : Cert H), V.held v t c → X.Backed t c.q c.ok
  forward : ∀ v ∈ X.nodes, X.correct v = true → ∀ t (c : Cert H), V.held v t c →
    ∀ w ∈ X.nodes, X.correct w = true → ∃ t', V.held w t' c

/-- `v` voted in slot `s`, to notarize or to skip, before `t`. -/
def VotedBy (v : N) (s t : Nat) : Prop := ∃ x u, (x, u) ∈ X.votes v ∧ u < t ∧ x.initial = true ∧ x.slot = s

/-- From slot `w` to the end of its window, `v` set the timeout of each slot, or holds a block final at
it or after. -/
def Covers (v : N) (w : Nat) : Prop :=
  ∀ k, X.wstart k = X.wstart w → w ≤ k → (∃ t, V.timeout v k t) ∨ ∃ b t, k ≤ X.slotOf b ∧ V.FinH v t b

/-- `v` gets to slot `K`: it sets the timeout of a slot from `K` on, or holds a block final from `K` on. -/
def Reach (v : N) (K : Nat) : Prop :=
  (∃ k t, K ≤ k ∧ V.timeout v k t) ∨ ∃ b t, K ≤ X.slotOf b ∧ V.FinH v t b

/-- What a correct node does, on its Pool (see the module doc). -/
structure LHonest (B : Nat) (v : N) : Prop where
  tvote : ∀ s t, V.timeout v s t → (∃ x u, (x, u) ∈ X.votes v ∧ x.initial = true ∧ x.slot = s) ∨
    ∃ b t', s < X.slotOf b ∧ V.FinH v t' b
  sfire : ∀ s t, X.slotOf X.genesis < s → VotedBy (X := X) v s t →
    (∀ h0, V.Seen v t 2 (fun x => x = .skip s ∨ ∃ h, h ≠ h0 ∧ x = .notar s h)) →
    (∃ u, (Vote.skip s, u) ∈ X.votes v ∨ (Vote.skipFallback s, u) ∈ X.votes v) ∨
      (∃ u, (Vote.final s, u) ∈ X.votes v) ∨ ∃ b t', s ≤ X.slotOf b ∧ V.FinH v t' b
  nfire : ∀ s h t, X.slotOf X.genesis < s → VotedBy (X := X) v s t →
    (V.Seen v t 2 (· = .notar s h) ∨
      (V.Seen v t 3 (fun x => x = .notar s h ∨ x = .skip s) ∧ V.Seen v t 1 (· = .notar s h))) →
    (X.first s = true ∨ V.NfH v t (X.slotOf (X.parent h)) (X.parent h)) →
    (∃ u, (Vote.notar s h, u) ∈ X.votes v ∨ (Vote.notarFallback s h, u) ∈ X.votes v) ∨
      (∃ u, (Vote.final s, u) ∈ X.votes v) ∨ ∃ b t', s ≤ X.slotOf b ∧ V.FinH v t' b
  ready : ∀ w p t, X.slotOf X.genesis < w → w ≤ B → X.first w = true → V.ReadyH v t w p → V.Covers v w
  final : ∀ b t, X.slotOf X.genesis < X.slotOf b → X.slotOf b ≤ B → V.FinH v t b → V.Covers v (X.slotOf b) ∨
    ∃ k t', X.wstart (X.slotOf b) < X.wstart k ∧ V.timeout v k t'
  start : V.Covers v (X.slotOf X.genesis + 1)
  readyOf : ∀ s t, V.timeout v s t → ∃ w t', X.wstart s ≤ w ∧ w ≤ s ∧
    ((w = X.wstart s ∧ X.first w = true ∧ ∃ p, V.ReadyH v t' w p) ∨ (∃ b, X.slotOf b = w ∧ V.FinH v t' b) ∨
      w = X.slotOf X.genesis + 1)
  /-- The horizon: no timeout past `B`. -/
  bound : ∀ s t, V.timeout v s t → s ≤ B

/-- Every correct node keeps to the rules, up to the horizon `B`. -/
def LCorrect (B : Nat) : Prop := ∀ v ∈ X.nodes, X.correct v = true → V.LHonest B v

/-- Every correct node's Pool holds, some time, a skip certificate for `k`. -/
def AllSkip (k : Nat) : Prop := ∀ w ∈ X.nodes, X.correct w = true → ∃ t, V.held w t (.skip k)

/-- Every correct node's Pool holds, some time, a certificate that `h` of slot `k` may be built on. -/
def AllNf (k : Nat) (h : H) : Prop := ∀ w ∈ X.nodes, X.correct w = true → ∃ t, V.NfH w t k h

variable {V} {B : Nat}

/-! ## Pools -/

theorem Seen.mono (hF : V.Fair) {v : N} {t t' q : Nat} {ok : Vote H → Prop} (h : V.Seen v t q ok) (ht : t ≤ t') :
    V.Seen v t' q ok := by
  obtain ⟨S, hq, hS⟩ := h
  exact ⟨S, hq, fun n hn hs => by obtain ⟨x, ho, hx⟩ := hS n hn hs; exact ⟨x, hF.mono _ _ _ _ _ ho ht, hx⟩⟩

theorem NfH.mono (hF : V.Fair) {v : N} {t t' s : Nat} {h : H} (hn : V.NfH v t s h) (ht : t ≤ t') : V.NfH v t' s h := by
  rcases hn with hn | hn | hn
  · exact Or.inl (hF.hmono _ _ _ _ hn ht)
  · exact Or.inr (Or.inl (hF.hmono _ _ _ _ hn ht))
  · exact Or.inr (Or.inr (hF.hmono _ _ _ _ hn ht))

theorem FinH.mono (hF : V.Fair) {v : N} {t t' : Nat} {b : H} (hb : V.FinH v t b) (ht : t ≤ t') : V.FinH v t' b := by
  rcases hb with hb | ⟨h1, h2⟩
  · exact Or.inl (hF.hmono _ _ _ _ hb ht)
  · exact Or.inr ⟨hF.hmono _ _ _ _ h1 ht, hF.hmono _ _ _ _ h2 ht⟩

theorem FinH.nf {v : N} {t : Nat} {b : H} (hb : V.FinH v t b) : V.NfH v t (X.slotOf b) b := by
  rcases hb with hb | ⟨_, h2⟩
  · exact Or.inr (Or.inr hb)
  · exact Or.inl h2

/-- What a correct node's Pool holds final is final. -/
theorem FinH.sure (hF : V.Fair) {v : N} (hv : v ∈ X.nodes) (cv : X.correct v = true) {t : Nat} {b : H}
    (hb : V.FinH v t b) : X.Finalized t (X.slotOf b) b := by
  rcases hb with hb | ⟨h1, h2⟩
  · exact Or.inl (hF.sure v hv cv t _ hb)
  · exact Or.inr ⟨hF.sure v hv cv t _ h1, hF.sure v hv cv t _ h2⟩

/-- A block a correct node's Pool certifies is above the genesis block: behind the certificate is a
correct node's vote to notarize it. -/
theorem nf_above (hA : X.A1) (hC : X.Correct) (hF : V.Fair) {v : N} (hv : v ∈ X.nodes) (cv : X.correct v = true)
    {t s : Nat} {h : H} (hn : V.NfH v t s h) : X.slotOf X.genesis < s := by
  have notar : ∀ {t q : Nat}, 1 ≤ q → X.Backed t q (· = Vote.notar s h) → X.slotOf X.genesis < s := by
    intro t q hq hb
    obtain ⟨n, hn, c, x, u, hx, _, e⟩ := X.someone hA hb hq
    subst e
    exact (hC n hn c).above _ _ _ hx
  rcases hn with hn | hn | hn
  · exact notar (by simp [Cert.q]) (hF.sure v hv cv t _ hn)
  · obtain ⟨n, hn', c, x, u, hx, _, hok⟩ := X.someone hA (hF.sure v hv cv t _ hn) (by simp [Cert.q])
    rcases hok with e | e <;> subst e
    · exact (hC n hn' c).above _ _ _ hx
    · rcases (hC n hn' c).nfStake _ _ _ hx with hb | ⟨_, hb⟩
      · exact notar (by decide) hb
      · exact notar (by decide) hb
  · exact notar (by simp [Cert.q]) (hF.sure v hv cv t _ hn)

theorem fin_above (hA : X.A1) (hC : X.Correct) (hF : V.Fair) {v : N} (hv : v ∈ X.nodes) (cv : X.correct v = true)
    {t : Nat} {b : H} (hb : V.FinH v t b) : X.slotOf X.genesis < X.slotOf b :=
  nf_above hA hC hF hv cv hb.nf

/-- A slot a correct node's Pool finds a block ready for is after the genesis block's. -/
theorem ready_above (hA : X.A1) (hC : X.Correct) (hF : V.Fair) {v : N} (hv : v ∈ X.nodes)
    (cv : X.correct v = true) {t w : Nat} {p : H} (hp : V.ReadyH v t w p) : X.slotOf X.genesis < w := by
  obtain ⟨hg | hn, hlt, _⟩ := hp
  · subst hg; exact hlt
  · have := nf_above hA hC hF hv cv hn; omega

theorem nf_forward (hF : V.Fair) {u v : N} (hu : u ∈ X.nodes) (cu : X.correct u = true) (hv : v ∈ X.nodes)
    (cv : X.correct v = true) {t s : Nat} {h : H} (hn : V.NfH u t s h) : ∃ t', V.NfH v t' s h := by
  rcases hn with hn | hn | hn
  · obtain ⟨t', h'⟩ := hF.forward u hu cu t _ hn v hv cv; exact ⟨t', Or.inl h'⟩
  · obtain ⟨t', h'⟩ := hF.forward u hu cu t _ hn v hv cv; exact ⟨t', Or.inr (Or.inl h')⟩
  · obtain ⟨t', h'⟩ := hF.forward u hu cu t _ hn v hv cv; exact ⟨t', Or.inr (Or.inr h')⟩

theorem fin_forward (hF : V.Fair) {u v : N} (hu : u ∈ X.nodes) (cu : X.correct u = true) (hv : v ∈ X.nodes)
    (cv : X.correct v = true) {t : Nat} {b : H} (hb : V.FinH u t b) : ∃ t', V.FinH v t' b := by
  rcases hb with hb | ⟨h1, h2⟩
  · obtain ⟨t', h'⟩ := hF.forward u hu cu t _ hb v hv cv; exact ⟨t', Or.inl h'⟩
  · obtain ⟨t1, h1'⟩ := hF.forward u hu cu t _ h1 v hv cv
    obtain ⟨t2, h2'⟩ := hF.forward u hu cu t _ h2 v hv cv
    exact ⟨max t1 t2, Or.inr ⟨hF.hmono _ _ _ _ h1' (Nat.le_max_left _ _), hF.hmono _ _ _ _ h2' (Nat.le_max_right _ _)⟩⟩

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

/-- Skip certificates for the slots `a` up to `b`, each some time in `v`'s Pool, are all in it some time. -/
theorem skips_held (hF : V.Fair) {v : N} {a b : Nat} (h : ∀ i, a ≤ i → i < b → ∃ t, V.held v t (.skip i)) :
    ∃ t, ∀ i, a ≤ i → i < b → V.held v t (.skip i) := by
  obtain ⟨t, ht⟩ := eventually_lt (fun j t => V.held v t (.skip (a + j)))
    (fun _ _ _ h1 h2 => hF.hmono _ _ _ _ h1 h2) (b - a) (fun j hj => h (a + j) (by omega) (by omega))
  refine ⟨t, fun i h1 h2 => ?_⟩
  have := ht (i - a) (by omega)
  rwa [show a + (i - a) = i by omega] at this

theorem ready_forward (hF : V.Fair) {u v : N} (hu : u ∈ X.nodes) (cu : X.correct u = true) (hv : v ∈ X.nodes)
    (cv : X.correct v = true) {t w : Nat} {p : H} (hr : V.ReadyH u t w p) : ∃ t', V.ReadyH v t' w p := by
  obtain ⟨hg, hl, hs⟩ := hr
  obtain ⟨t1, h1⟩ : ∃ t1, p = X.genesis ∨ V.NfH v t1 (X.slotOf p) p := by
    rcases hg with hg | hg
    · exact ⟨0, Or.inl hg⟩
    · obtain ⟨t1, h1⟩ := nf_forward hF hu cu hv cv hg; exact ⟨t1, Or.inr h1⟩
  obtain ⟨t2, h2⟩ := skips_held hF (v := v) (a := X.slotOf p + 1) (b := w)
    (fun i e1 e2 => hF.forward u hu cu t _ (hs i (by omega) e2) v hv cv)
  exact ⟨max t1 t2, h1.imp id (fun h => h.mono hF (Nat.le_max_left _ _)), hl,
    fun i e1 e2 => hF.hmono _ _ _ _ (h2 i (by omega) e2) (Nat.le_max_right _ _)⟩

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

/-- So every correct node's Pool holds, some time, the certificate. -/
theorem all_held (hA : X.A1) (hF : V.Fair) {c : Cert H} (hq : c.q = 3)
    (h : ∀ n ∈ X.nodes, X.correct n = true → ∃ x u, (x, u) ∈ X.votes n ∧ c.ok x) :
    ∀ w ∈ X.nodes, X.correct w = true → ∃ t, V.held w t c := fun w hw cw => by
  obtain ⟨t, ht⟩ := all_seen hA hF h hw cw
  exact ⟨t, hF.form w hw cw t c (by rw [hq]; exact ht)⟩

/-- The correct nodes hold more than four fifths of the stake, so when each votes as a certificate counts,
every correct node's Pool holds it some time, whatever fifths it needs: a fast-finalization certificate too. -/
theorem all_held_any (hA : X.A1) (hF : V.Fair) {c : Cert H}
    (h : ∀ n ∈ X.nodes, X.correct n = true → ∃ x u, (x, u) ∈ X.votes n ∧ c.ok x) :
    ∀ w ∈ X.nodes, X.correct w = true → ∃ t, V.held w t c := fun w hw cw => by
  obtain ⟨t, ht⟩ := Net.eventually_all (fun n t => X.correct n = true → ∃ x, V.obs w t n x ∧ c.ok x)
    (fun n t t' h1 h2 c => by obtain ⟨x, ho, hx⟩ := h1 c; exact ⟨x, hF.mono _ _ _ _ _ ho h2, hx⟩) X.nodes
    (fun n hn => by
      by_cases cn : X.correct n = true
      · obtain ⟨x, u, hx, hok⟩ := h n hn cn
        obtain ⟨t, ho⟩ := hF.deliver w hw cw n hn cn x u hx
        exact ⟨t, fun _ => ⟨x, ho, hok⟩⟩
      · exact ⟨0, fun c' => absurd c' cn⟩)
  have h4 := Net.st_correct hA
  have hq : c.q * X.total ≤ 4 * X.total := Nat.mul_le_mul_right X.total (by cases c <;> simp [Cert.q])
  exact ⟨t, hF.form w hw cw t c ⟨X.correct, by omega, fun n hn cn => ht n hn cn⟩⟩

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

/-! ## Lemmas 36 to 38: a slot without many votes for one block is skipped -/

/-- **Lemma 36.** A correct node that set the timeout of a slot votes in it, to notarize or to skip,
unless it holds a block final after it. -/
theorem timeout_vote (hL : V.LCorrect B) {v : N} (hv : v ∈ X.nodes) (cv : X.correct v = true) {s t : Nat}
    (ht : V.timeout v s t) : (∃ x u, (x, u) ∈ X.votes v ∧ x.initial = true ∧ x.slot = s) ∨
      ∃ b t', s < X.slotOf b ∧ V.FinH v t' b :=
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

/-- **Lemma 38.** If every correct node set the timeout of slot `s`, and none holds a block final from `s`
on, every correct node's Pool holds a skip certificate for `s`, or correct nodes holding more than two
fifths of the stake voted to notarize one block in `s`. -/
theorem skip_or_many (hA : X.A1) (hC : X.Correct) (hF : V.Fair) (hL : V.LCorrect B) (s : Nat)
    (hg : X.slotOf X.genesis < s)
    (hT : ∀ v ∈ X.nodes, X.correct v = true → ∃ t, V.timeout v s t)
    (hnf : ∀ v ∈ X.nodes, X.correct v = true → ∀ b t, V.FinH v t b → X.slotOf b < s) :
    V.AllSkip s ∨ ∃ h, Net.Many X s h := by
  classical
  by_cases hm : ∃ h, Net.Many X s h
  · exact Or.inr hm
  -- every correct node votes in `s`
  have hvote : ∀ n ∈ X.nodes, X.correct n = true → ∃ x u, (x, u) ∈ X.votes n ∧ x.initial = true ∧ x.slot = s := by
    intro n hn cn
    obtain ⟨t, ht⟩ := hT n hn cn
    rcases timeout_vote hL hn cn ht with h | ⟨b, t', hlt, hb⟩
    · exact h
    · have := hnf n hn cn b t' hb; omega
  have hall : ∀ v ∈ X.nodes, X.correct v = true → ∃ x u, (x, u) ∈ X.votes v ∧ (x = .skip s ∨ x = .skipFallback s) := by
    intro v hv cv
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
    rcases (hL v hv cv).sfire s _ hg hvb hsafe with ⟨u, hu | hu⟩ | ⟨u, hu⟩ | ⟨b, t', hle, hb⟩
    · exact ⟨_, u, hu, Or.inl rfl⟩
    · exact ⟨_, u, hu, Or.inr rfl⟩
    · exact (hm (final_many hA hC hv cv hu)).elim
    · have := hnf v hv cv b t' hb; omega
  exact Or.inl (all_held (c := .skip s) hA hF rfl hall)

/-! ## Lemma 39: a block with many votes is certified -/

/-- The step of Lemma 39: a block voted for by correct nodes holding more than two fifths of the stake,
in a slot whose timeout every correct node set (none holding a block final from it on), whose parent each
correct node's Pool certifies (unless the slot opens its window), is certified in every correct node's
Pool. -/
theorem many_step (hA : X.A1) (hC : X.Correct) (hF : V.Fair) (hL : V.LCorrect B) {s : Nat} {h : H}
    (hg : X.slotOf X.genesis < s)
    (hT : ∀ v ∈ X.nodes, X.correct v = true → ∃ t, V.timeout v s t)
    (hnf : ∀ v ∈ X.nodes, X.correct v = true → ∀ b t, V.FinH v t b → X.slotOf b < s) (hm : Net.Many X s h)
    (hp : ∀ v ∈ X.nodes, X.correct v = true → X.first s = true ∨ ∃ t, V.NfH v t (X.slotOf (X.parent h)) (X.parent h)) :
    V.AllNf s h := by
  obtain ⟨U, hU, hUm⟩ := hm
  have hall : ∀ v ∈ X.nodes, X.correct v = true →
      ∃ x u, (x, u) ∈ X.votes v ∧ (x = .notar s h ∨ x = .notarFallback s h) := by
    intro v hv cv
    obtain ⟨t0, ht0⟩ := hT v hv cv
    obtain ⟨x0, u0, hx0, i0, s0⟩ : ∃ x u, (x, u) ∈ X.votes v ∧ x.initial = true ∧ x.slot = s := by
      rcases timeout_vote hL hv cv ht0 with h | ⟨b, t', hlt, hb⟩
      · exact h
      · have := hnf v hv cv b t' hb; omega
    obtain ⟨t1, ht1⟩ := some_seen hF (U := U) (ok := (· = Vote.notar s h))
      (fun n hn hu => by obtain ⟨c, u, hx⟩ := hUm n hn hu; exact ⟨c, _, u, hx, rfl⟩) hv cv
    obtain ⟨t2, hpar⟩ : ∃ t2, ∀ t, t2 ≤ t → X.first s = true ∨ V.NfH v t (X.slotOf (X.parent h)) (X.parent h) := by
      rcases hp v hv cv with hf | ⟨t2, ht2⟩
      · exact ⟨0, fun _ _ => Or.inl hf⟩
      · exact ⟨t2, fun t ht => Or.inr (ht2.mono hF ht)⟩
    have hs1 : V.Seen v (max t1 (max t2 (u0 + 1))) 2 (· = Vote.notar s h) :=
      Seen.mono hF ⟨U, by omega, ht1⟩ (Nat.le_max_left _ _)
    rcases (hL v hv cv).nfire s h (max t1 (max t2 (u0 + 1))) hg ⟨x0, u0, hx0, by omega, i0, s0⟩ (Or.inl hs1)
        (hpar _ (by omega)) with ⟨u, hu | hu⟩ | ⟨u, hu⟩ | ⟨b, t', hle, hb⟩
    · exact ⟨_, u, hu, Or.inl rfl⟩
    · exact ⟨_, u, hu, Or.inr rfl⟩
    · -- a finalization vote follows the node's own vote to notarize a notarized block: by Lemma 25, `h`
      obtain ⟨h', u', _, hv', hc'⟩ := (hC v hv cv).final s u hu
      have e := Net.many_notar hC hc' ⟨U, hU, hUm⟩
      subst e
      exact ⟨_, u', hv', Or.inl rfl⟩
    · have := hnf v hv cv b t' hb; omega
  intro w hw cw
  obtain ⟨t, ht⟩ := all_held (c := .nf s h) hA hF rfl hall w hw cw
  exact ⟨t, Or.inr (Or.inl ht)⟩

theorem many_slot (hC : X.Correct) {s : Nat} {h : H} (hm : Net.Many X s h) : X.slotOf h = s := by
  obtain ⟨U, hU, hUm⟩ := hm
  obtain ⟨n, hn, hu⟩ := X.sum_pos _ (show 0 < X.st U by omega)
  obtain ⟨c, u, hx⟩ := hUm n hn hu
  exact (hC n hn c).notarSlot s h u hx

/-- Lemma 30's step: the nodes that voted for a block past its window's first slot voted for its parent
in the slot before. -/
theorem many_parent (hC : X.Correct) {k : Nat} {h : H} (hm : Net.Many X k h) (hf : X.first k = false) :
    Net.Many X (k - 1) (X.parent h) ∧ X.slotOf (X.parent h) = k - 1 := by
  obtain ⟨U, hU, hUm⟩ := hm
  have hm' : Net.Many X (k - 1) (X.parent h) := ⟨U, hU, fun n hn hu => by
    obtain ⟨c, u, hx⟩ := hUm n hn hu
    obtain ⟨u', hx'⟩ := (hC n hn c).chain _ h u hx hf
    exact ⟨c, u', hx'⟩⟩
  exact ⟨hm', many_slot hC hm'⟩

/-- The slots `e` up to `K - 1` of one window, `K` opening the next, as the proof of Lemmas 39 to 41 needs
them: every correct node set the timeout of each, none holds a block final from `e` on, a block voted for
by many in `e` is in `e`'s window's first slot or has its parent certified at every correct node, and if
every slot is skipped some block is ready for `K` at every correct node. -/
structure Stage (V : Live X) (e K : Nat) : Prop where
  cov : ∀ k, e ≤ k → k < K → ∀ v ∈ X.nodes, X.correct v = true → ∃ t, V.timeout v k t
  nofin : ∀ v ∈ X.nodes, X.correct v = true → ∀ b t, V.FinH v t b → X.slotOf b < e
  win : ∀ k, e < k → k < K → X.first k = false
  base : ∀ h, Net.Many X e h → X.first e = true ∨ V.AllNf (X.slotOf (X.parent h)) (X.parent h)
  ready : (∀ k, e ≤ k → k < K → V.AllSkip k) → ∃ p, ∀ v ∈ X.nodes, X.correct v = true → ∃ t, V.ReadyH v t K p
  above : X.slotOf X.genesis < e

/-- **Lemma 39.** On a stage, a block voted for by correct nodes holding more than two fifths of the stake
is certified in every correct node's Pool. By induction from the stage's first slot: the nodes that voted
for a block past it voted for its parent in the slot before (Lemma 30). -/
theorem stage_nf (hA : X.A1) (hC : X.Correct) (hF : V.Fair) (hL : V.LCorrect B) {e K : Nat} (hS : Stage V e K) :
    ∀ d (h : H), e + d < K → Net.Many X (e + d) h → V.AllNf (e + d) h := by
  intro d
  induction d with
  | zero =>
    intro h hk hm
    refine many_step hA hC hF hL (by have := hS.above; omega) (hS.cov _ (by omega) hk)
      (fun v hv cv b t hb => by have := hS.nofin v hv cv b t hb; omega) hm (fun v hv cv => ?_)
    rcases hS.base h hm with hf | hn
    · exact Or.inl hf
    · exact Or.inr (hn v hv cv)
  | succ d ih =>
    intro h hk hm
    have hf : X.first (e + (d + 1)) = false := hS.win _ (by omega) hk
    obtain ⟨hmp, hsl⟩ := many_parent hC hm hf
    have e1 : e + (d + 1) - 1 = e + d := by omega
    rw [e1] at hmp hsl
    have ih' := ih (X.parent h) (by omega) hmp
    refine many_step hA hC hF hL (by have := hS.above; omega) (hS.cov _ (by omega) hk)
      (fun v hv cv b t hb => by have := hS.nofin v hv cv b t hb; omega) hm (fun v hv cv => Or.inr ?_)
    rw [hsl]; exact ih' v hv cv

/-! ## Lemmas 40 and 41: the next window becomes ready -/

/-- **Lemma 40.** On a stage, each slot gets, in every correct node's Pool, a skip certificate, or a
certificate for a block of the slot. -/
theorem stage_cert (hA : X.A1) (hC : X.Correct) (hF : V.Fair) (hL : V.LCorrect B) {e K : Nat} (hS : Stage V e K)
    {k : Nat} (h1 : e ≤ k) (h2 : k < K) : V.AllSkip k ∨ ∃ h, X.slotOf h = k ∧ V.AllNf k h := by
  rcases skip_or_many hA hC hF hL k (by have := hS.above; omega) (hS.cov k h1 h2)
      (fun v hv cv b t hb => by have := hS.nofin v hv cv b t hb; omega) with hs | ⟨h, hm⟩
  · exact Or.inl hs
  · obtain ⟨d, rfl⟩ : ∃ d, k = e + d := ⟨k - e, by omega⟩
    exact Or.inr ⟨h, many_slot hC hm, stage_nf hA hC hF hL hS d h h2 hm⟩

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

/-- **Lemma 41.** On a stage, every correct node's Pool shows, some time, a block ready for `K`: the
highest slot of the stage not skipped has a certified block, or, every slot being skipped, the stage's
own. -/
theorem stage_ready (hA : X.A1) (hC : X.Correct) (hF : V.Fair) (hL : V.LCorrect B) {e K : Nat} (hS : Stage V e K) :
    ∃ p, ∀ v ∈ X.nodes, X.correct v = true → ∃ t, V.ReadyH v t K p := by
  rcases highest V.AllSkip e K with hall | ⟨k0, h1, h2, hbad, habove⟩
  · exact hS.ready hall
  · rcases stage_cert hA hC hF hL hS h1 h2 with hs | ⟨h, hsl, hn⟩
    · exact absurd hs hbad
    · refine ⟨h, fun v hv cv => ?_⟩
      obtain ⟨t0, ht0⟩ := hn v hv cv
      obtain ⟨T, hT⟩ := skips_held hF (v := v) (a := k0 + 1) (b := K) (fun i e1 e2 => habove i (by omega) e2 v hv cv)
      refine ⟨max t0 T, Or.inr ?_, by omega, fun i e1 e2 => ?_⟩
      · rw [hsl]; exact ht0.mono hF (Nat.le_max_left _ _)
      · exact hF.hmono _ _ _ _ (hT i (by omega) e2) (Nat.le_max_right _ _)

/-! ## Lemma 42: every correct node keeps going -/

theorem covers_reach {v : N} {w k : Nat} (hc : V.Covers v w) (h1 : X.wstart k = X.wstart w) (h2 : w ≤ k) :
    V.Reach v k := by
  rcases hc k h1 h2 with ⟨t, ht⟩ | ⟨b, t, hk, hb⟩
  · exact Or.inl ⟨k, t, Nat.le_refl _, ht⟩
  · exact Or.inr ⟨b, t, hk, hb⟩

theorem reach_mono {v : N} {K K' : Nat} (h : V.Reach v K) (hK : K' ≤ K) : V.Reach v K' := by
  rcases h with ⟨k, t, hk, ht⟩ | ⟨b, t, hk, hb⟩
  · exact Or.inl ⟨k, t, by omega, ht⟩
  · exact Or.inr ⟨b, t, by omega, hb⟩

/-- Corollary 35, with what follows: a timeout comes with the rest of the window from where it was found
ready, or with a timeout in a later window. -/
theorem timeout_covers (hA : X.A1) (hC : X.Correct) (hF : V.Fair) {v : N} (hv : v ∈ X.nodes)
    (cv : X.correct v = true) (hl : V.LHonest B v) {s t : Nat} (ht : V.timeout v s t) :
    (∃ w, X.wstart s ≤ w ∧ w ≤ s ∧ V.Covers v w) ∨ ∃ k t', X.wstart s < X.wstart k ∧ V.timeout v k t' := by
  obtain ⟨w, t', h1, h2, hr⟩ := hl.readyOf s t ht
  have hsB := hl.bound s t ht
  rcases hr with ⟨_, hf, p, hp⟩ | ⟨b, hb, hfin⟩ | hg
  · exact Or.inl ⟨w, h1, h2, hl.ready w p t' (ready_above hA hC hF hv cv hp) (by omega) hf hp⟩
  · rcases hl.final b t' (fin_above hA hC hF hv cv hfin) (by omega) hfin with hc | ⟨k, t'', hk, hto⟩
    · rw [hb] at hc; exact Or.inl ⟨w, h1, h2, hc⟩
    · refine Or.inr ⟨k, t'', ?_, hto⟩
      rw [← Net.wstart_between h1 h2, ← hb]; exact hk
  · subst hg; exact Or.inl ⟨_, h1, h2, hl.start⟩

/-- Where one correct node gets to, every correct node gets to: the certificates it went on are forwarded. -/
theorem reach_spread (hA : X.A1) (hC : X.Correct) (hF : V.Fair) (hL : V.LCorrect B) {u v : N} (hu : u ∈ X.nodes) (cu : X.correct u = true)
    (hv : v ∈ X.nodes) (cv : X.correct v = true) {K : Nat} (h : V.Reach u K) : V.Reach v K := by
  rcases h with ⟨k, t, hk, ht⟩ | ⟨b, t, hk, hb⟩
  · obtain ⟨w, t', h1, h2, hr⟩ := (hL u hu cu).readyOf k t ht
    have hkB := (hL u hu cu).bound k t ht
    have hl := hL v hv cv
    have hw : X.wstart w = X.wstart k := Net.wstart_between h1 h2
    refine reach_mono (K' := K) ?_ hk
    rcases hr with ⟨_, hf, p, hp⟩ | ⟨b, hb, hfin⟩ | hg
    · obtain ⟨t'', hp'⟩ := ready_forward hF hu cu hv cv hp
      exact covers_reach (hl.ready w p t'' (ready_above hA hC hF hv cv hp') (by omega) hf hp') hw.symm h2
    · obtain ⟨t'', hfin'⟩ := fin_forward hF hu cu hv cv hfin
      rcases hl.final b t'' (fin_above hA hC hF hv cv hfin') (by omega) hfin' with hc | ⟨k', t3, hk', hto⟩
      · rw [hb] at hc; exact covers_reach hc hw.symm h2
      · refine Or.inl ⟨k', t3, ?_, hto⟩
        rw [hb, hw] at hk'
        exact Nat.le_of_lt (Net.lt_of_wstart_lt hk')
    · subst hg; exact covers_reach hl.start hw.symm h2
  · obtain ⟨t', hb'⟩ := fin_forward hF hu cu hv cv hb
    exact Or.inr ⟨b, t', hk, hb'⟩

/-- The step of Lemma 42: if every correct node gets to slot `K - 1`, every correct node gets to `K`. -/
theorem step (hA : X.A1) (hC : X.Correct) (hF : V.Fair) (hL : V.LCorrect B) {K : Nat}
    (hK : X.slotOf X.genesis + 1 < K) (hKB : K ≤ B) (hprev : ∀ u ∈ X.nodes, X.correct u = true → V.Reach u (K - 1))
    {v0 : N} (hv0 : v0 ∈ X.nodes) (cv0 : X.correct v0 = true) : V.Reach v0 K := by
  classical
  refine Classical.byContradiction (fun hno => ?_)
  -- no correct node gets to `K`
  have none : ∀ u ∈ X.nodes, X.correct u = true → ¬ V.Reach u K :=
    fun u hu cu hr => hno (reach_spread hA hC hF hL hu cu hv0 cv0 hr)
  have finK : ∀ u ∈ X.nodes, X.correct u = true → ∀ b t, V.FinH u t b → X.slotOf b < K :=
    fun u hu cu b t hb => Nat.lt_of_not_le (fun h => none u hu cu (Or.inr ⟨b, t, h, hb⟩))
  have toK : ∀ u ∈ X.nodes, X.correct u = true → ∀ k t, V.timeout u k t → k < K :=
    fun u hu cu k t ht => Nat.lt_of_not_le (fun h => none u hu cu (Or.inl ⟨k, t, h, ht⟩))
  have hl0 := hL v0 hv0 cv0
  -- `K` opens a window: else what got `v0` to `K - 1` would get it to `K`
  have hfirst : X.first K = true := by
    cases e : X.first K
    · exfalso
      have hsame : X.wstart K = X.wstart (K - 1) := by
        have := Net.wstart_succ (X := X) (k := K - 1) (by rw [show K - 1 + 1 = K by omega]; exact e)
        rwa [show K - 1 + 1 = K by omega] at this
      have cov_to : ∀ w, X.wstart (K - 1) ≤ w → w ≤ K - 1 → V.Covers v0 w → False := fun w h1 h2 hc =>
        hno (covers_reach hc (by rw [hsame, Net.wstart_between h1 h2]) (by omega))
      have later : ∀ k t, X.wstart (K - 1) < X.wstart k → V.timeout v0 k t → False := fun k t hk ht => by
        have := Net.lt_of_wstart_lt hk
        have := toK v0 hv0 cv0 k t ht
        omega
      rcases hprev v0 hv0 cv0 with ⟨k, t, hk, ht⟩ | ⟨b, t, hk, hb⟩
      · have hk' : k = K - 1 := by have := toK v0 hv0 cv0 k t ht; omega
        subst hk'
        rcases timeout_covers hA hC hF hv0 cv0 hl0 ht with ⟨w, h1, h2, hc⟩ | ⟨k', t', hk', ht'⟩
        · exact cov_to w h1 h2 hc
        · exact later k' t' hk' ht'
      · have hb' : X.slotOf b = K - 1 := by have := finK v0 hv0 cv0 b t hb; omega
        rcases hl0.final b t (fin_above hA hC hF hv0 cv0 hb) (by omega) hb with hc | ⟨k', t', hk', ht'⟩
        · rw [hb'] at hc; exact cov_to _ (Net.wstart_le _) (Nat.le_refl _) hc
        · rw [hb'] at hk'; exact later k' t' hk' ht'
    · rfl
  -- the window before `K`
  obtain ⟨ws, hws⟩ : ∃ ws, X.wstart (K - 1) = ws := ⟨_, rfl⟩
  have hwsK : ws ≤ K - 1 := by rw [← hws]; exact Net.wstart_le _
  have inW : ∀ j, ws ≤ j → j ≤ K - 1 → X.wstart j = ws := fun j h1 h2 => by
    rw [← hws]; exact Net.wstart_between (by rw [hws]; exact h1) h2
  have winF : ∀ e k, ws ≤ e → e < k → k < K → X.first k = false := fun e k h1 h2 h3 => by
    cases hf : X.first k
    · rfl
    · have := inW k (by omega) (by omega); rw [Net.wstart_first hf] at this; omega
  -- a stage up to `K` makes a block ready for it at `v0`: a contradiction
  have finish : ∀ e, Stage V e K → False := fun e hS => by
    obtain ⟨p, hp⟩ := stage_ready hA hC hF hL hS
    obtain ⟨t, ht⟩ := hp v0 hv0 cv0
    exact hno (covers_reach (hl0.ready K p t (by omega) hKB hfirst ht) rfl (Nat.le_refl _))
  by_cases hI : ∃ u ∈ X.nodes, X.correct u = true ∧ ∃ b t, V.FinH u t b ∧ ws ≤ X.slotOf b
  · -- (i) a block of the window is final: the stage is from the highest one on
    let P : Nat → Prop := fun m => ¬ ∃ u ∈ X.nodes, X.correct u = true ∧ ∃ b t, V.FinH u t b ∧ X.slotOf b = m
    rcases highest P ws K with hall | ⟨m, h1, h2, hm, habove⟩
    · obtain ⟨u, hu, cu, b, t, hb, hle⟩ := hI
      exact hall (X.slotOf b) hle (finK u hu cu b t hb) ⟨u, hu, cu, b, t, hb, rfl⟩
    · obtain ⟨u1, hu1, cu1, bs, t1, hbs, hsl⟩ := Classical.not_not.mp hm
      have nofin : ∀ v ∈ X.nodes, X.correct v = true → ∀ b t, V.FinH v t b → X.slotOf b < m + 1 := by
        intro v hv cv b t hb
        refine Nat.lt_of_not_le (fun hle => ?_)
        have hlt := finK v hv cv b t hb
        exact habove (X.slotOf b) (by omega) hlt ⟨v, hv, cv, b, t, hb, rfl⟩
      have allfin : ∀ v ∈ X.nodes, X.correct v = true → ∃ t, V.FinH v t bs :=
        fun v hv cv => fin_forward hF hu1 cu1 hv cv hbs
      have hfinal : X.Finalized t1 (X.slotOf bs) bs := FinH.sure hF hu1 cu1 hbs
      have cov : ∀ k, m + 1 ≤ k → k < K → ∀ v ∈ X.nodes, X.correct v = true → ∃ t, V.timeout v k t := by
        intro k hk1 hk2 v hv cv
        obtain ⟨t, ht⟩ := allfin v hv cv
        rcases (hL v hv cv).final bs t (fin_above hA hC hF hv cv ht) (by have := finK u1 hu1 cu1 bs t1 hbs; omega) ht with hc | ⟨k', t', hk', ht'⟩
        · rcases hc k (by rw [hsl, inW k (by omega) (by omega), inW m h1 (by omega)]) (by omega) with h | ⟨b, t'', hb1, hb2⟩
          · exact h
          · have := nofin v hv cv b t'' hb2; omega
        · exfalso
          rw [hsl, inW m h1 (by omega)] at hk'
          have h3 := toK v hv cv k' t' ht'
          have h4 : X.wstart k' ≤ ws := by rw [← hws]; exact Net.wstart_mono _ (by omega)
          omega
      have base : ∀ h, Net.Many X (m + 1) h →
          X.first (m + 1) = true ∨ V.AllNf (X.slotOf (X.parent h)) (X.parent h) := by
        intro h hmh
        cases hf : X.first (m + 1)
        · right
          obtain ⟨hmp, _⟩ := many_parent hC hmh hf
          rw [show m + 1 - 1 = m by omega, ← hsl] at hmp
          have e := Net.fin_many hC hfinal hmp
          rw [e]
          intro w hw cw
          obtain ⟨t, ht⟩ := allfin w hw cw
          exact ⟨t, ht.nf⟩
        · exact Or.inl rfl
      have ready : (∀ k, m + 1 ≤ k → k < K → V.AllSkip k) →
          ∃ p, ∀ v ∈ X.nodes, X.correct v = true → ∃ t, V.ReadyH v t K p := by
        intro hsk
        refine ⟨bs, fun v hv cv => ?_⟩
        obtain ⟨t, ht⟩ := allfin v hv cv
        obtain ⟨T, hT⟩ := skips_held hF (v := v) (a := m + 1) (b := K) (fun i e1 e2 => hsk i e1 e2 v hv cv)
        exact ⟨max t T, Or.inr ((ht.mono hF (Nat.le_max_left _ _)).nf), by omega,
          fun i e1 e2 => hF.hmono _ _ _ _ (hT i (by omega) e2) (Nat.le_max_right _ _)⟩
      exact finish (m + 1) ⟨cov, nofin, fun k e1 e2 => winF (m + 1) k (by omega) e1 e2, base, ready,
        by have := fin_above hA hC hF hu1 cu1 hbs; omega⟩
  · -- (ii) no block of the window, nor after, is final
    have nofinW : ∀ v ∈ X.nodes, X.correct v = true → ∀ b t, V.FinH v t b → X.slotOf b < ws :=
      fun v hv cv b t hb => Nat.lt_of_not_le (fun h => hI ⟨v, hv, cv, b, t, hb, h⟩)
    obtain ⟨t0, ht0⟩ : ∃ t, V.timeout v0 (K - 1) t := by
      rcases hprev v0 hv0 cv0 with ⟨k, t, hk, ht⟩ | ⟨b, t, hk, hb⟩
      · have : k = K - 1 := by have := toK v0 hv0 cv0 k t ht; omega
        subst this; exact ⟨t, ht⟩
      · exfalso; have := nofinW v0 hv0 cv0 b t hb; omega
    obtain ⟨w, t', h1, h2, hr⟩ := hl0.readyOf (K - 1) t0 ht0
    rw [hws] at h1
    rcases hr with ⟨hw, hf, p, hp⟩ | ⟨b, hb, hfin⟩ | hg
    · -- the window was found ready at its first slot: the stage is the window
      rw [hws] at hw
      rw [hw] at hf hp
      have allready : ∀ v ∈ X.nodes, X.correct v = true → ∃ t, V.ReadyH v t ws p :=
        fun v hv cv => ready_forward hF hv0 cv0 hv cv hp
      have cov : ∀ k, ws ≤ k → k < K → ∀ v ∈ X.nodes, X.correct v = true → ∃ t, V.timeout v k t := by
        intro k hk1 hk2 v hv cv
        obtain ⟨t, ht⟩ := allready v hv cv
        rcases (hL v hv cv).ready ws p t (ready_above hA hC hF hv cv ht) (by omega) hf ht k (by rw [inW k hk1 (by omega), Net.wstart_first hf]) hk1 with
          h | ⟨b, t'', hb1, hb2⟩
        · exact h
        · have := nofinW v hv cv b t'' hb2; omega
      have ready : (∀ k, ws ≤ k → k < K → V.AllSkip k) →
          ∃ p, ∀ v ∈ X.nodes, X.correct v = true → ∃ t, V.ReadyH v t K p := by
        intro hsk
        refine ⟨p, fun v hv cv => ?_⟩
        obtain ⟨t, hg, hl, hs⟩ := allready v hv cv
        obtain ⟨T, hT⟩ := skips_held hF (v := v) (a := ws) (b := K) (fun i e1 e2 => hsk i e1 e2 v hv cv)
        refine ⟨max t T, hg.imp id (fun h => h.mono hF (Nat.le_max_left _ _)), by omega, fun i e1 e2 => ?_⟩
        rcases Nat.lt_or_ge i ws with e | e
        · exact hF.hmono _ _ _ _ (hs i e1 e) (Nat.le_max_left _ _)
        · exact hF.hmono _ _ _ _ (hT i e e2) (Nat.le_max_right _ _)
      exact finish ws ⟨cov, nofinW, fun k e1 e2 => winF ws k (Nat.le_refl _) e1 e2, fun _ _ => Or.inl hf, ready,
        by obtain ⟨t, ht⟩ := allready v0 hv0 cv0; exact ready_above hA hC hF hv0 cv0 ht⟩
    · exfalso; have := nofinW v0 hv0 cv0 b t' hfin; omega
    · -- the first window, from the genesis block: the stage is from the slot after it
      have hg1 : ws ≤ X.slotOf X.genesis + 1 := hg ▸ h1
      have hg2 : X.slotOf X.genesis + 1 ≤ K - 1 := hg ▸ h2
      have cov : ∀ k, X.slotOf X.genesis + 1 ≤ k → k < K → ∀ v ∈ X.nodes, X.correct v = true →
          ∃ t, V.timeout v k t := by
        intro k hk1 hk2 v hv cv
        rcases (hL v hv cv).start k (by rw [inW k (by omega) (by omega), inW _ hg1 hg2]) hk1 with h | ⟨b, t'', hb1, hb2⟩
        · exact h
        · have := nofinW v hv cv b t'' hb2; omega
      have base : ∀ h, Net.Many X (X.slotOf X.genesis + 1) h →
          X.first (X.slotOf X.genesis + 1) = true ∨ V.AllNf (X.slotOf (X.parent h)) (X.parent h) := by
        intro h hmh
        cases hf : X.first (X.slotOf X.genesis + 1)
        · -- no vote to notarize builds on a vote in the genesis block's slot
          exfalso
          obtain ⟨hmp, _⟩ := many_parent hC hmh hf
          obtain ⟨U, hU, hUm⟩ := hmp
          obtain ⟨n, hn, hu⟩ := X.sum_pos _ (show 0 < X.st U by omega)
          obtain ⟨c, u, hx⟩ := hUm n hn hu
          have := (hC n hn c).above _ _ _ hx
          omega
        · exact Or.inl rfl
      have ready : (∀ k, X.slotOf X.genesis + 1 ≤ k → k < K → V.AllSkip k) →
          ∃ p, ∀ v ∈ X.nodes, X.correct v = true → ∃ t, V.ReadyH v t K p := by
        intro hsk
        refine ⟨X.genesis, fun v hv cv => ?_⟩
        obtain ⟨T, hT⟩ := skips_held hF (v := v) (a := X.slotOf X.genesis + 1) (b := K)
          (fun i e1 e2 => hsk i e1 e2 v hv cv)
        exact ⟨T, Or.inl rfl, by omega, fun i e1 e2 => hT i (by omega) e2⟩
      exact finish _ ⟨cov, fun v hv cv b t hb => by have := nofinW v hv cv b t hb; omega,
        fun k e1 e2 => winF _ k hg1 e1 e2, base, ready, by omega⟩

/-- **Lemma 42**, for nodes that may move on past a final block: every correct node gets to every slot, up
to the horizon. It sets the timeout of a slot from there on, or holds a block final from there on. -/
theorem keeps_going (hA : X.A1) (hC : X.Correct) (hF : V.Fair) (hL : V.LCorrect B) :
    ∀ K, K ≤ B → ∀ v ∈ X.nodes, X.correct v = true → V.Reach v K := by
  have base : ∀ K, K ≤ X.slotOf X.genesis + 1 → ∀ v ∈ X.nodes, X.correct v = true → V.Reach v K :=
    fun K hK v hv cv => reach_mono (covers_reach (hL v hv cv).start rfl (Nat.le_refl _)) hK
  have : ∀ n K, K ≤ n → K ≤ B → ∀ v ∈ X.nodes, X.correct v = true → V.Reach v K := by
    intro n
    induction n with
    | zero => intro K hK _; exact base K (by omega)
    | succ n ih =>
      intro K hK hKB
      rcases Nat.lt_or_ge n K with e | e
      · by_cases hg : K ≤ X.slotOf X.genesis + 1
        · exact base K hg
        · exact fun v hv cv => step hA hC hF hL (by omega) hKB
            (fun u hu cu => ih (K - 1) (by omega) (by omega) u hu cu) hv cv
      · exact ih K e hKB
  exact fun K hKB => this K K (Nat.le_refl _) hKB

end Live

end Alpenglow.Safety

/-! ## The hypotheses hold together

A check that `keeps_going` is not true for want of a network to apply to: one correct node, holding all
the stake, votes to notarize block `s` in slot `s` at time `2 s`, every slot from 1 on; its Pool holds a
vote from the time after it was cast, and a certificate once the votes for it are there; it sets the
timeout of slot `s` at time `2 s + 1`. Every hypothesis of `keeps_going` holds of it. -/

namespace Alpenglow.Safety.Witness

open Alpenglow Alpenglow.Safety

/-- Block `s` is in slot `s`, built on `s - 1`; the genesis block is `0`; windows of four, and slot 1. -/
def net : Net Unit Nat where
  nodes := [()]
  stake := fun _ => 1
  correct := fun _ => true
  votes := fun _ => ⟨fun p => ∃ s, 1 ≤ s ∧ p = (Vote.notar s s, 2 * s)⟩
  slotOf := id
  parent := fun h => h - 1
  genesis := 0
  first := fun k => k % 4 == 0 || k == 1

theorem mem_votes {n : Unit} {x : Vote Nat} {u : Nat} :
    (x, u) ∈ net.votes n ↔ ∃ s, 1 ≤ s ∧ x = .notar s s ∧ u = 2 * s := by
  show (∃ s, 1 ≤ s ∧ (x, u) = (Vote.notar s s, 2 * s)) ↔ _
  constructor
  · rintro ⟨s, hs, e⟩
    simp only [Prod.mk.injEq] at e
    exact ⟨s, hs, e.1, e.2⟩
  · rintro ⟨s, hs, rfl, rfl⟩
    exact ⟨s, hs, rfl⟩

theorem st_all (S : Unit → Bool) : net.st S = if S () = true then 1 else 0 := by
  cases e : S () <;> simp [Net.st, Net.sum, net, e]

theorem total : net.total = 1 := by simp [Net.total, st_all]

theorem one_in {S : Unit → Bool} {q : Nat} (hq : 1 ≤ q) (h : q * net.total ≤ 5 * net.st S) : S () = true := by
  rw [total, st_all] at h
  cases e : S ()
  · rw [e] at h; simp at h; omega
  · rfl

theorem node : () ∈ net.nodes := List.mem_singleton.mpr rfl

theorem a1 : net.A1 := by
  show 5 * net.st _ < net.total
  rw [total, st_all]; simp [net]

theorem correct : net.Correct := by
  intro n _ _
  exact {
    one := by
      intro x t y u hx hy _ _ hs
      obtain ⟨s, _, rfl, rfl⟩ := mem_votes.mp hx
      obtain ⟨s', _, rfl, rfl⟩ := mem_votes.mp hy
      simp only [Vote.slot] at hs
      subst hs; rfl
    finalAlone := by
      intro s t y u hf
      obtain ⟨_, _, e, _⟩ := mem_votes.mp hf
      cases e
    above := by
      intro s h t hm
      obtain ⟨s', hs', e, _⟩ := mem_votes.mp hm
      simp only [Vote.notar.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e2; subst e1
      show 0 < s; omega
    notarSlot := by
      intro s h t hm
      obtain ⟨s', _, e, _⟩ := mem_votes.mp hm
      simp only [Vote.notar.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e2; subst e1
      rfl
    final := by
      intro s t hf
      obtain ⟨_, _, e, _⟩ := mem_votes.mp hf
      cases e
    chain := by
      intro s h t hm hf
      obtain ⟨s', hs', e, _⟩ := mem_votes.mp hm
      simp only [Vote.notar.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e2; subst e1
      have hf' : ¬ (s % 4 = 0 ∨ s = 1) := by
        intro hc
        have : net.first s = true := by
          show (s % 4 == 0 || s == 1) = true
          rcases hc with hc | hc <;> simp [hc]
        rw [this] at hf; cases hf
      exact ⟨2 * (s - 1), mem_votes.mpr ⟨s - 1, by omega, rfl, rfl⟩⟩
    ready := by
      intro s h t hm hf
      obtain ⟨s', hs', e, et⟩ := mem_votes.mp hm
      simp only [Vote.notar.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e2; subst e1
      subst et
      left
      refine ⟨?_, show s - 1 < s by omega, fun k h1 h2 => absurd h2 (by have : s - 1 < k := h1; omega)⟩
      by_cases h1 : s = 1
      · left; subst h1; rfl
      · right
        refine ⟨fun _ => true, by rw [total, st_all]; simp, fun n _ _ _ => ?_⟩
        exact ⟨.notar (s - 1) (s - 1), 2 * (s - 1), mem_votes.mpr ⟨s - 1, by omega, rfl, rfl⟩, by omega, Or.inl rfl⟩
    nfStake := by
      intro s h t hm
      obtain ⟨_, _, e, _⟩ := mem_votes.mp hm
      cases e
    nfParent := by
      intro s h t hm
      obtain ⟨_, _, e, _⟩ := mem_votes.mp hm
      cases e
    sfStake := by
      intro s t hm
      obtain ⟨_, _, e, _⟩ := mem_votes.mp hm
      cases e }

/-- The Pool holds a vote from the time after it was cast, and a certificate once its votes are there. -/
def live (B : Nat) : Live net where
  obs := fun _ t n x => ∃ u, (x, u) ∈ net.votes n ∧ u < t
  held := fun _ t c => ∃ S : Unit → Bool, c.q * net.total ≤ 5 * net.st S ∧
    ∀ n ∈ net.nodes, S n = true → ∃ x, (∃ u, (x, u) ∈ net.votes n ∧ u < t) ∧ c.ok x
  timeout := fun _ s t => 1 ≤ s ∧ s ≤ B ∧ 2 * s < t

variable {B : Nat}

theorem fair : (live B).Fair where
  mono := fun _ _ _ _ _ ⟨u, hm, hu⟩ h => ⟨u, hm, by omega⟩
  hmono := fun _ _ _ _ ⟨S, hq, hS⟩ h => ⟨S, hq, fun n hn hs => by
    obtain ⟨x, ⟨u, hm, hu⟩, hok⟩ := hS n hn hs
    exact ⟨x, ⟨u, hm, by omega⟩, hok⟩⟩
  sound := fun _ _ _ x ⟨u, hm, hu⟩ _ _ => ⟨x, u, hm, hu, rfl⟩
  deliver := fun _ _ _ _ _ _ _ u hm => ⟨u + 1, u, hm, by omega⟩
  form := fun _ _ _ _ _ h => h
  sure := fun _ _ _ _ _ ⟨S, hq, hS⟩ => ⟨S, hq, fun n hn hs _ => by
    obtain ⟨x, ⟨u, hm, hu⟩, hok⟩ := hS n hn hs
    exact ⟨x, u, hm, hu, hok⟩⟩
  forward := fun _ _ _ t _ h _ _ _ => ⟨t, h⟩

theorem covers (hB : net.first (B + 1) = true) {w : Nat} (hw : 0 < w) (hwB : w ≤ B) : (live B).Covers () w :=
  fun k h1 hk => Or.inl ⟨2 * k + 1, by omega, Net.le_of_wstart_eq hB hwB h1, by omega⟩

theorem ws_first : ∀ s, 1 ≤ s → 1 ≤ net.wstart s ∧ net.first (net.wstart s) = true
  | 0, h => absurd h (by omega)
  | k + 1, _ => by
    cases hf : net.first (k + 1)
    · rw [Net.wstart_succ hf]
      cases k with
      | zero => cases hf
      | succ k => exact ws_first (k + 1) (by omega)
    · rw [Net.wstart_first hf]; exact ⟨by omega, hf⟩

theorem honest (hB : net.first (B + 1) = true) (h1 : 1 ≤ B) : (live B).LCorrect B := by
  intro v _ _
  exact {
    tvote := fun s _ ⟨hs, _, _⟩ => Or.inl ⟨.notar s s, 2 * s, mem_votes.mpr ⟨s, hs, rfl, rfl⟩, rfl, rfl⟩
    sfire := by
      intro s t _ _ hall
      exfalso
      obtain ⟨S, hq, hS⟩ := hall s
      obtain ⟨x, ⟨u, hm, _⟩, hok⟩ := hS () node (one_in (by decide) hq)
      obtain ⟨s', _, rfl, _⟩ := mem_votes.mp hm
      rcases hok with e | ⟨h, hne, e⟩
      · cases e
      · simp only [Vote.notar.injEq] at e
        exact hne (e.2.symm.trans e.1)
    nfire := by
      intro s h t _ _ hst _
      left
      have get : ∀ q, 1 ≤ q → (live B).Seen v t q (· = Vote.notar s h) → ∃ u, (Vote.notar s h, u) ∈ net.votes v := by
        intro q hq ⟨S, hq', hS⟩
        obtain ⟨x, ⟨u, hm, _⟩, e⟩ := hS () node (one_in hq hq')
        subst e
        exact ⟨u, hm⟩
      rcases hst with h2 | ⟨_, h1⟩
      · obtain ⟨u, hm⟩ := get 2 (by decide) h2
        exact ⟨u, Or.inl hm⟩
      · obtain ⟨u, hm⟩ := get 1 (by decide) h1
        exact ⟨u, Or.inl hm⟩
    ready := fun _ _ _ hg hwB _ _ => covers hB hg hwB
    final := fun _ _ hg hbB _ => Or.inl (covers hB hg hbB)
    start := covers hB (by show 0 < 0 + 1; omega) (by show 0 + 1 ≤ B; omega)
    bound := fun _ _ ⟨_, h, _⟩ => h
    readyOf := by
      intro s t ⟨hs, _, _⟩
      obtain ⟨h1, hf⟩ := ws_first s hs
      have hle := Net.wstart_le (X := net) s
      by_cases e : net.wstart s = 1
      · exact ⟨1, 0, by omega, by omega, Or.inr (Or.inr rfl)⟩
      · refine ⟨net.wstart s, 2 * (net.wstart s - 1) + 1, Nat.le_refl _, hle, Or.inl ⟨rfl, hf, net.wstart s - 1, ?_⟩⟩
        refine ⟨Or.inr (Or.inl ⟨fun _ => true, by rw [total, st_all]; simp [Cert.q], fun n _ _ => ?_⟩),
          show net.wstart s - 1 < net.wstart s by omega, fun i h1 h2 => ?_⟩
        · exact ⟨.notar (net.wstart s - 1) (net.wstart s - 1),
            ⟨2 * (net.wstart s - 1), mem_votes.mpr ⟨net.wstart s - 1, by omega, rfl, rfl⟩, by omega⟩, rfl⟩
        · have : net.wstart s - 1 < i := h1
          omega }

/-- **`keeps_going`'s hypotheses hold together**, of a network with a correct node. -/
theorem hypotheses_hold (B : Nat) (hB : (B + 1) % 4 = 0) :
    net.A1 ∧ net.Correct ∧ (live B).Fair ∧ (live B).LCorrect B ∧ ∃ v ∈ net.nodes, net.correct v = true :=
  ⟨a1, correct, fair, honest (by simp [net, hB]) (by omega), (), node, rfl⟩

end Alpenglow.Safety.Witness
