import Proofs.AlpenglowSafety
import Proofs.VoterModel

/-!
# A network of `Voter`s is safe

`Proofs.AlpenglowSafety` proves Theorem 1 of the white paper for any network whose correct nodes are
`Honest`. Here, checked by Lean's kernel: a node that runs `Voter`, told only true things, is `Honest`
(`voter_honest`); so a network whose correct nodes run `Voter` is safe (`voter_safety`): with byzantine
stake under a fifth, two finalized blocks are on one chain, the later descending from the earlier.

A node's votes are the acts `Voter` casts, read as the paper's votes (`Paper.ofAct`), each at the time of
the event it was cast in (`TOk`: every run has such a timing, `timed`).

What a node is told is true (`SeenOk`), at the time it is told:
* a certificate (finalization 7, fast finalization 8, notarization 9, notar-fallback 10, skip 11) was
  signed by nodes holding the stake Table 6 asks for, each correct one of which cast a matching vote
  before;
* a block held here (executed and found valid) is the block its hash names: its slot, and its parent's
  hash and slot (collision resistance, as the paper assumes);
* a stake report (`RepOk`) counts, for the slot, nodes that voted to skip and nodes that voted for each
  block, each node at most once (Definition 12), out of the network's total stake.
Every correct node starts from the same root, the network's genesis block, past slot 0; a window opens
at a slot divisible by 4, and at slot 1 (`Voter`'s departure, `Setup`).
-/

set_option linter.unusedSectionVars false

/-! ## The model casts no vote to notarize or skip at or below the slot it starts from -/

namespace Alpenglow

variable {H : Type} [DecidableEq H]

/-- From `a` to `b`: slots voted in stay so, and each vote to notarize or skip added is in a slot not voted
in at `a`. -/
def Grow (a b : State H) : Prop :=
  (∀ n, (a.slots n).voted = true → (b.slots n).voted = true) ∧
  ∃ l, b.sent = a.sent ++ l ∧ ∀ v ∈ l, v.initial = true → (a.slots v.slot).voted = false

theorem grow_refl (a : State H) : Grow a a := ⟨fun _ h => h, [], by simp, by simp⟩

theorem grow_trans {a b c : State H} (h1 : Grow a b) (h2 : Grow b c) : Grow a c := by
  obtain ⟨m1, l1, e1, n1⟩ := h1
  obtain ⟨m2, l2, e2, n2⟩ := h2
  refine ⟨fun n h => m2 n (m1 n h), l1 ++ l2, by rw [e2, e1, List.append_assoc], fun v hv hi => ?_⟩
  rcases List.mem_append.mp hv with hv | hv
  · exact n1 v hv hi
  · cases e : (a.slots v.slot).voted
    · rfl
    · have := m1 _ e
      rw [n2 v hv hi] at this
      cases this

theorem grow_same {a b : State H} (h1 : b.slots = a.slots) (h2 : b.sent = a.sent) : Grow a b :=
  ⟨fun n h => by rw [h1]; exact h, [], by simp [h2], by simp⟩

theorem grow_unpend (a : State H) (s : Nat) : Grow a (a.unpend s) := grow_same rfl rfl

theorem grow_set (a : State H) (s : Nat) (r : SlotState H) (h : (a.slots s).voted = true → r.voted = true) :
    Grow a (a.set s r) := by
  refine ⟨fun n hn => ?_, [], by simp, by simp⟩
  simp only [set_slots]
  split
  · rename_i e; subst e; exact h hn
  · exact hn

theorem grow_send (a : State H) (v : Vote H) (h : v.initial = true → (a.slots v.slot).voted = false) :
    Grow a (a.send v) :=
  ⟨fun _ hn => hn, [v], by simp, fun x hx hi => by simp at hx; subst hx; exact h hi⟩

theorem grow_foldl {α : Type} (f : State H → α → State H) (hf : ∀ st x, Grow st (f st x)) :
    ∀ (l : List α) (st : State H), Grow st (l.foldl f st)
  | [], st => grow_refl st
  | x :: xs, st => grow_trans (hf st x) (grow_foldl f hf xs _)

theorem grow_tryFinal (st : State H) (s : Nat) (h : H) : Grow st (tryFinal st s h) := by
  unfold tryFinal
  dsimp only
  split
  · exact grow_trans (grow_send _ _ (fun hi => by cases hi)) (grow_set _ _ _ (fun hv => by simpa using hv))
  · exact grow_refl _

theorem grow_tryNotar (P : Params) (st : State H) (b : Block H) : Grow st (tryNotar P st b).2 := by
  unfold tryNotar
  dsimp only
  split
  · exact grow_refl _
  · rename_i hnv
    split
    · dsimp only
      exact grow_trans (grow_trans (grow_trans (grow_send _ (.notar b.slot b.hash) (fun _ => by simpa [Vote.slot] using hnv))
        (grow_set _ _ _ (fun _ => rfl))) (grow_unpend _ _)) (grow_tryFinal _ _ _)
    · exact grow_refl _

theorem grow_skipOne (st : State H) (k : Nat) : Grow st (skipOne st k) := by
  unfold skipOne
  dsimp only
  split
  · exact grow_refl _
  · rename_i hnv
    exact grow_trans (grow_trans (grow_send _ (.skip k) (fun _ => by simpa [Vote.slot] using hnv))
      (grow_set _ _ _ (fun _ => rfl))) (grow_unpend _ _)

theorem grow_trySkipWindow (P : Params) (st : State H) (s : Nat) : Grow st (trySkipWindow P st s) :=
  grow_foldl skipOne grow_skipOne _ _

theorem grow_checkPending (P : Params) (st : State H) : Grow st (checkPending P st) := by
  unfold checkPending
  apply grow_foldl
  intro st k
  unfold checkOne
  split
  · exact grow_tryNotar P st _
  · exact grow_refl _

theorem grow_step (P : Params) (st : State H) (e : Event H) : Grow st (step P st e) := by
  cases e with
  | block b =>
    have h1 := grow_tryNotar P st b
    rcases ht : tryNotar P st b with ⟨ok, st1⟩
    rw [ht] at h1
    simp only [step, ht]
    split
    · exact grow_trans h1 (grow_checkPending P _)
    · split
      · exact grow_trans h1 (grow_same rfl rfl)
      · exact h1
  | timeout s =>
    simp only [step]
    split
    · exact grow_trySkipWindow P st s
    · exact grow_refl _
  | blockNotarized s h =>
    simp only [step]
    exact grow_trans (grow_set st s { st.slots s with blockNotarized := (st.slots s).blockNotarized ++ [h] } (fun hv => hv))
      (grow_tryFinal _ _ _)
  | parentReady s h now =>
    simp only [step]
    have h1 := grow_trans (grow_set st s { st.slots s with parentReady := (st.slots s).parentReady ++ [h] } (fun hv => hv))
      (grow_checkPending P _)
    split
    · exact grow_trans h1 (grow_same rfl rfl)
    · exact h1
  | safeToNotar s h =>
    simp only [step]
    have h1 := grow_trySkipWindow P st s
    split
    · exact grow_trans h1 (grow_trans (grow_send _ _ (fun hi => by cases hi))
        (grow_set _ _ _ (fun hv => by simpa using hv)))
    · exact h1
  | safeToSkip s =>
    simp only [step]
    have h1 := grow_trySkipWindow P st s
    split
    · exact grow_trans h1 (grow_trans (grow_send _ _ (fun hi => by cases hi))
        (grow_set _ _ _ (fun hv => by simpa using hv)))
    · exact h1

theorem grow_run (P : Params) (st : State H) (evs : List (Event H)) : Grow st (run P st evs) :=
  grow_foldl (step P) (grow_step P) evs st

/-- Slots up to `R` are voted in, and every vote to notarize or skip is in a slot after `R`. -/
def Above (R : Nat) (st : State H) : Prop :=
  (∀ n, n ≤ R → (st.slots n).voted = true) ∧ ∀ v ∈ st.sent, v.initial = true → R < v.slot

theorem above_grow {R : Nat} {a b : State H} (h : Grow a b) (ha : Above R a) : Above R b := by
  refine ⟨fun n hn => h.1 n (ha.1 n hn), fun v hv hi => ?_⟩
  obtain ⟨l, e, hl⟩ := h.2
  rw [e] at hv
  rcases List.mem_append.mp hv with hv | hv
  · exact ha.2 v hv hi
  · have h1 := hl v hv hi
    refine Nat.lt_of_not_le (fun hle => ?_)
    rw [ha.1 _ hle] at h1
    cases h1

end Alpenglow

namespace Voter.Safety

open Voter Alpenglow.Safety

theorem above_initAt (R : UInt64) : Alpenglow.Above R.toNat (Voter.Model.initAt R) := by
  refine ⟨fun n hn => ?_, fun v hv => ?_⟩
  · simp [Voter.Model.initAt, hn]
  · simp [Voter.Model.initAt, Alpenglow.State.init] at hv

/-- `Voter` casts votes to notarize only in slots after the root it started from. -/
theorem notar_above (root : Block) (T now : UInt64) (es : List Event) (h1 : 1 ≤ root.slot.toNat)
    (hids : ∀ e ∈ es, e.ids) {a : Act} (ha : a ∈ (run (start root T now) es).acts.toList) (hk : a.kind = 1) :
    root.slot.toNat < a.slot.toNat := by
  obtain ⟨evs, e⟩ := Voter.Model.voter_runs_model ⟨4, 0, 0⟩ rfl root T now es h1 hids
  have hab := Alpenglow.above_grow (Alpenglow.grow_run (⟨4, 0, 0⟩ : Alpenglow.Params) _ evs) (above_initAt root.slot)
  have hm : Alpenglow.Vote.notar a.slot.toNat (⟨a.slot, a.id⟩ : Block) ∈
      (Alpenglow.run ⟨4, 0, 0⟩ (Voter.Model.initAt root.slot) evs).sent := by
    rw [e]
    exact List.mem_filterMap.mpr ⟨a, ha, by simp [Voter.Model.conv, hk]⟩
  exact hab.2 _ hm rfl

/-! ## Each vote, with the event it was cast in -/

/-- The acts of a run, each with the event it was cast in (`0` for `start`, `i` for the `i`-th event),
each meeting its guard on what the first `i` events told and the acts before it. -/
inductive TOk (r0 : Block) (es : List Event) : List (Act × Nat) → Prop
  | nil : TOk r0 es []
  | push (l : List (Act × Nat)) (a : Act) (i : Nat) : TOk r0 es l → i ≤ es.length → (∀ x ∈ l, x.2 ≤ i) →
      (∃ c, VoteOk r0 (seenOf (es.take i)) c (l.map Prod.fst) a) → TOk r0 es (l ++ [(a, i)])

theorem TOk.extend {r0 : Block} {es : List Event} {L : List (Act × Nat)} (h : TOk r0 es L) (es' : List Event) :
    TOk r0 (es ++ es') L := by
  induction h with
  | nil => exact .nil
  | push l a i _ hi hle hok ih =>
    refine .push l a i ih (by simp; omega) hle ?_
    rw [List.take_append_of_le_length hi]
    exact hok

theorem TOk.le {r0 : Block} {es : List Event} {L : List (Act × Nat)} (h : TOk r0 es L) :
    ∀ x ∈ L, x.2 ≤ es.length := by
  induction h with
  | nil => simp
  | push l a i _ hi _ _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · simp at hx; subst hx; exact hi

theorem TOk.get {r0 : Block} {es : List Event} {L : List (Act × Nat)} (h : TOk r0 es L) {a : Act} {i : Nat}
    (ha : (a, i) ∈ L) : ∃ pre : List (Act × Nat), (∀ x ∈ pre, x ∈ L ∧ x.2 ≤ i) ∧
      ∃ c, VoteOk r0 (seenOf (es.take i)) c (pre.map Prod.fst) a := by
  induction h with
  | nil => simp at ha
  | push l a' i' _ _ hle hok ih =>
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨pre, hp, hv⟩ := ih ha
      exact ⟨pre, fun x hx => ⟨List.mem_append_left _ (hp x hx).1, (hp x hx).2⟩, hv⟩
    · simp at ha
      obtain ⟨rfl, rfl⟩ := ha
      exact ⟨l, fun x hx => ⟨List.mem_append_left _ hx, hle x hx⟩, hok⟩

theorem tok_new {r0 : Block} {sn : Seen} {c : Ctx} {es : List Event} {i : Nat} {L : List (Act × Nat)}
    {l : List Act} (hL : TOk r0 es L) (hi : i ≤ es.length) (hle : ∀ x ∈ L, x.2 ≤ i)
    (hs : sn = seenOf (es.take i)) (h : NewOk r0 sn c (L.map Prod.fst) l) :
    TOk r0 es (L ++ l.map (fun a => (a, i))) := by
  induction h with
  | nil => simpa using hL
  | push l a _ ha ih =>
    rw [List.map_append, ← List.append_assoc]
    refine .push _ a i ih hi ?_ ⟨c, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hle x hx
      · simp at hx
        obtain ⟨_, _, rfl⟩ := hx
        exact Nat.le_refl _
    · rw [← hs]
      simpa [List.map_append, List.map_map, Function.comp_def] using ha

/-- Every run has its acts timed by the events they were cast in. -/
theorem timed (root : Block) (T now : UInt64) : ∀ es : List Event, (∀ x ∈ es, x.ids) →
    ∃ L : List (Act × Nat), L.map Prod.fst = (run (start root T now) es).acts.toList ∧ TOk root es L := by
  refine Voter.Ask.snoc_ind (P := fun es : List Event => (∀ x ∈ es, x.ids) →
    ∃ L : List (Act × Nat), L.map Prod.fst = (run (start root T now) es).acts.toList ∧ TOk root es L) ?_ ?_
  · intro _
    refine ⟨(start root T now).acts.toList.map (fun a => (a, 0)), by simp [run, List.map_map, Function.comp_def], ?_⟩
    simpa using tok_new (L := []) (i := 0) (es := []) .nil (by simp) (by simp) (by simp [seenOf])
      (votes_refine_start root T now)
  · intro es e ih hids
    obtain ⟨L, hL1, hL2⟩ := ih (fun x hx => hids x (by simp [hx]))
    obtain ⟨l, el, nl⟩ := votes_refine root T now es e hids
    refine ⟨L ++ l.map (fun a => (a, es.length + 1)), ?_, ?_⟩
    · rw [Voter.Ask.run_snoc, el, List.map_append, hL1]
      simp [List.map_map, Function.comp_def]
    · refine tok_new (hL2.extend [e]) (by simp) (fun x hx => Nat.le_trans (hL2.le x hx) (by omega)) ?_
        (by rw [hL1]; exact nl)
      rw [List.take_of_length_le (by simp)]

/-! ## The votes a node sends -/

/-- A node's votes: its acts read as the paper's votes, each at the time `τ i` of the event `i` it was cast in. -/
def tv (τ : Nat → Nat) (L : List (Act × Nat)) : List (Alpenglow.Vote ByteArray × Nat) :=
  L.filterMap (fun p => (Paper.ofAct p.1).map (fun v => (v, τ p.2)))

theorem mem_tv {τ : Nat → Nat} {L : List (Act × Nat)} {v : Alpenglow.Vote ByteArray} {t : Nat}
    (h : (v, t) ∈ tv τ L) : ∃ a i, (a, i) ∈ L ∧ Paper.ofAct a = some v ∧ τ i = t := by
  obtain ⟨⟨a, i⟩, hm, he⟩ := List.mem_filterMap.mp h
  cases e : Paper.ofAct a with
  | none => rw [e] at he; cases he
  | some w => rw [e] at he; cases he; exact ⟨a, i, hm, e, rfl⟩

theorem tv_mem {τ : Nat → Nat} {L : List (Act × Nat)} {a : Act} {i : Nat} {v : Alpenglow.Vote ByteArray}
    (hm : (a, i) ∈ L) (h : Paper.ofAct a = some v) : (v, τ i) ∈ tv τ L :=
  List.mem_filterMap.mpr ⟨(a, i), hm, by simp [h]⟩

theorem ofAct_cases {a : Act} {v : Alpenglow.Vote ByteArray} (h : Paper.ofAct a = some v) :
    (a.kind = 1 ∧ v = .notar a.slot.toNat a.id) ∨ (a.kind = 2 ∧ v = .final a.slot.toNat) ∨
    (a.kind = 3 ∧ v = .skip a.slot.toNat) ∨ (a.kind = 4 ∧ v = .notarFallback a.slot.toNat a.id) ∨
    (a.kind = 5 ∧ v = .skipFallback a.slot.toNat) := by
  unfold Paper.ofAct at h
  split at h
  · cases h; exact Or.inl ⟨‹_›, rfl⟩
  split at h
  · cases h; exact Or.inr (Or.inl ⟨‹_›, rfl⟩)
  split at h
  · cases h; exact Or.inr (Or.inr (Or.inl ⟨‹_›, rfl⟩))
  split at h
  · cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨‹_›, rfl⟩)))
  split at h
  · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨‹_›, rfl⟩)))
  · cases h

theorem ofAct_notar {a : Act} {s : Nat} {h : ByteArray} (e : Paper.ofAct a = some (.notar s h)) :
    a.kind = 1 ∧ a.slot.toNat = s ∧ a.id = h := by
  rcases ofAct_cases e with ⟨k, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
  exact ⟨k, rfl, rfl⟩

theorem ofAct_final {a : Act} {s : Nat} (e : Paper.ofAct a = some (.final s)) :
    a.kind = 2 ∧ a.slot.toNat = s := by
  rcases ofAct_cases e with ⟨_, e⟩ | ⟨k, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
  exact ⟨k, rfl⟩

theorem ofAct_nf {a : Act} {s : Nat} {h : ByteArray} (e : Paper.ofAct a = some (.notarFallback s h)) :
    a.kind = 4 ∧ a.slot.toNat = s ∧ a.id = h := by
  rcases ofAct_cases e with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨k, e⟩ | ⟨_, e⟩ <;> cases e
  exact ⟨k, rfl, rfl⟩

theorem ofAct_sf {a : Act} {s : Nat} (e : Paper.ofAct a = some (.skipFallback s)) :
    a.kind = 5 ∧ a.slot.toNat = s := by
  rcases ofAct_cases e with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨k, e⟩ <;> cases e
  exact ⟨k, rfl⟩

theorem ofAct_one {a : Act} (k : a.kind = 1) : Paper.ofAct a = some (.notar a.slot.toNat a.id) := by
  simp [Paper.ofAct, k]

/-! ## What a node is told is true -/

variable {N : Type}

/-- A stake report for `rep.slot` is true at time `t`: out of the network's total stake, it counts nodes
that voted to skip (`sk`) and nodes that voted for each block (`nt`), each node at most once, each correct
one of which cast that vote before `t`. -/
structure RepOk (X : Net N ByteArray) (rep : Report) (t : Nat) : Prop where
  total : rep.total.toNat = X.total
  tally : ∃ (sk : N → Bool) (nt : ByteArray → N → Bool),
    (∀ n id, sk n = true → nt id n = false) ∧ (∀ n id id', nt id n = true → nt id' n = true → id = id') ∧
    (∀ n ∈ X.nodes, X.correct n = true → sk n = true → X.cast n t (· = .skip rep.slot.toNat)) ∧
    (∀ n ∈ X.nodes, X.correct n = true → ∀ id, nt id n = true → X.cast n t (· = .notar rep.slot.toNat id)) ∧
    rep.skip.toNat ≤ X.st sk ∧ (∀ x ∈ rep.notar, x.2.toNat ≤ X.st (nt x.1)) ∧ (rep.notar.map Prod.fst).Nodup

/-- What a node was told is true at time `t`. -/
structure SeenOk (X : Net N ByteArray) (sn : Seen) (t : Nat) : Prop where
  final : ∀ s id, (7, s, id) ∈ sn.certs → X.finalCert t s.toNat
  fast : ∀ s id, (8, s, id) ∈ sn.certs → X.fastCert t s.toNat id
  notar : ∀ s id, (9, s, id) ∈ sn.certs → X.notarCert t s.toNat id
  nf : ∀ s id, (10, s, id) ∈ sn.certs → X.nfCert t s.toNat id
  skip : ∀ s id, (11, s, id) ∈ sn.certs → X.skipCert t s.toNat
  held : ∀ h ∈ sn.held, X.slotOf h.block.id = h.block.slot.toNat ∧ X.parent h.block.id = h.parent.id ∧
    X.slotOf h.parent.id = h.parent.slot.toNat
  reports : ∀ rep ∈ sn.reports, RepOk X rep t

/-- Every correct node starts from block `r0`, the network's genesis block; windows open at slots
divisible by 4, and at slot 1. -/
structure Setup (X : Net N ByteArray) (r0 : Block) : Prop where
  genesis : X.genesis = r0.id
  gslot : X.slotOf r0.id = r0.slot.toNat
  first : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1)

section
variable {X : Net N ByteArray}

theorem sum_zero {S : N → Bool} (h : ∀ n, S n = false) : ∀ l, X.sum S l = 0
  | [] => rfl
  | n :: l => by simp [Net.sum, h n, sum_zero h l]

/-- The stake of two sets with no node in common is the sum of theirs. -/
theorem st_disj {A B : N → Bool} (h : ∀ n, A n = true → B n = false) :
    X.st (fun n => A n || B n) = X.st A + X.st B := by
  have e := X.sum_or_and A B X.nodes
  have z : X.sum (fun n => A n && B n) X.nodes = 0 :=
    sum_zero (fun n => by cases ha : A n <;> simp [h n, ha]) _
  unfold Net.st; omega

theorem rep_notar {rep : Report} {t : Nat} (hr : RepOk X rep t) {id : ByteArray} (hs : notarStake rep id) :
    X.Backed t 2 (· = .notar rep.slot.toNat id) ∨
      (X.Backed t 3 (fun x => x = .notar rep.slot.toNat id ∨ x = .skip rep.slot.toNat) ∧
        X.Backed t 1 (· = .notar rep.slot.toNat id)) := by
  obtain ⟨sk, nt, hd1, _, hsk, hnt, hskip, hnot, _⟩ := hr.tally
  obtain ⟨_, x, hx, rfl, he⟩ := hs
  have hxs := hnot x hx
  have ht := hr.total
  have hnotar : ∀ n ∈ X.nodes, nt x.1 n = true → X.correct n = true → X.cast n t (· = .notar rep.slot.toNat x.1) :=
    fun n hn hs hc => hnt n hn hc x.1 hs
  unfold enough capped at he
  rcases he with he | ⟨he1, he2⟩
  · exact Or.inl ⟨nt x.1, by rw [← ht]; omega, hnotar⟩
  · refine Or.inr ⟨⟨fun n => nt x.1 n || sk n, ?_, fun n hn hs hc => ?_⟩, ⟨nt x.1, by rw [← ht]; omega, hnotar⟩⟩
    · rw [st_disj (fun n h => by cases e : sk n; rfl; rw [hd1 n x.1 e] at h; cases h)]
      rw [← ht]; omega
    · rcases Bool.or_eq_true_iff.mp hs with hs | hs
      · obtain ⟨y, u, hy, hu, rfl⟩ := hnotar n hn hs hc
        exact ⟨_, u, hy, hu, Or.inl rfl⟩
      · obtain ⟨y, u, hy, hu, rfl⟩ := hsk n hn hc hs
        exact ⟨_, u, hy, hu, Or.inr rfl⟩

theorem foldl_max_ge (f : Nat) : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a
  | [], _ => Nat.le_refl _
  | x :: l, a => Nat.le_trans (Nat.le_max_left a x) (foldl_max_ge f l (max a x))

theorem foldl_max_mono : ∀ (l : List Nat) {a b : Nat}, a ≤ b → l.foldl max a ≤ l.foldl max b
  | [], _, _, h => h
  | x :: l, a, b, h => foldl_max_mono l (by omega)

/-- Taking away the entries for one block from a sum of stakes takes away at most the largest. -/
theorem sum_drop (f : ByteArray × UInt64 → Nat) (h0 : ByteArray) : ∀ L : List (ByteArray × UInt64),
    (L.map Prod.fst).Nodup →
    (L.map f).sum ≤ ((L.filter (fun x => decide (x.1 ≠ h0))).map f).sum + (L.map f).foldl max 0 ∧
    (h0 ∉ L.map Prod.fst → (L.map f).sum = ((L.filter (fun x => decide (x.1 ≠ h0))).map f).sum)
  | [], _ => by simp
  | x :: L, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨ih1, ih2⟩ := sum_drop f h0 L hn.2
    have m1 : f x ≤ (L.map f).foldl max (max 0 (f x)) :=
      Nat.le_trans (by omega) (foldl_max_ge 0 (L.map f) (max 0 (f x)))
    have m2 : (L.map f).foldl max 0 ≤ (L.map f).foldl max (max 0 (f x)) := foldl_max_mono _ (Nat.zero_le _)
    by_cases e : x.1 = h0
    · have hf : (x :: L).filter (fun x => decide (x.1 ≠ h0)) = L.filter (fun x => decide (x.1 ≠ h0)) := by
        simp [e]
      rw [hf]
      have := ih2 (by rw [← e]; exact hn.1)
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      refine ⟨by omega, fun hm => (hm (by simp [e])).elim⟩
    · have hf : (x :: L).filter (fun x => decide (x.1 ≠ h0)) = x :: L.filter (fun x => decide (x.1 ≠ h0)) := by
        simp [e]
      rw [hf]
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      refine ⟨by omega, fun hm => ?_⟩
      have := ih2 (fun h => hm (List.mem_cons_of_mem _ h))
      omega

/-- Over entries with distinct blocks, the stakes of their voters add up to at most the stake of all of them. -/
theorem sum_any (nt : ByteArray → N → Bool) (hd : ∀ n id id', nt id n = true → nt id' n = true → id = id') :
    ∀ L : List (ByteArray × UInt64), (L.map Prod.fst).Nodup →
      (L.map (fun x => X.st (nt x.1))).sum ≤ X.st (fun n => L.any (fun x => nt x.1 n))
  | [], _ => by simp
  | x :: L, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    have ih := sum_any nt hd L hn.2
    have e : X.st (fun n => (x :: L).any (fun y => nt y.1 n)) =
        X.st (fun n => nt x.1 n || L.any (fun y => nt y.1 n)) := by simp [List.any_cons]
    rw [e, st_disj (fun n h1 => ?_)]
    · simp only [List.map_cons, List.sum_cons]; omega
    · cases e2 : L.any (fun y => nt y.1 n)
      · rfl
      · obtain ⟨y, hy, hy2⟩ := List.any_eq_true.mp e2
        have := hd n _ _ h1 hy2
        exact (hn.1 (by rw [this]; exact List.mem_map_of_mem hy)).elim

theorem sum_map_le {α : Type} (f g : α → Nat) : ∀ L : List α, (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum
  | [], _ => by simp
  | x :: L, h => by
    simp only [List.map_cons, List.sum_cons]
    have := sum_map_le f g L (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x (List.mem_cons_self ..)
    omega

theorem rep_skip {rep : Report} {t : Nat} (hr : RepOk X rep t) (hs : skipStake rep) (h0 : ByteArray) :
    X.Backed t 2 (fun x => x = .skip rep.slot.toNat ∨ ∃ h, h ≠ h0 ∧ x = .notar rep.slot.toNat h) := by
  obtain ⟨sk, nt, hd1, hd2, hsk, hnt, hskip, hnot, hnd⟩ := hr.tally
  obtain ⟨_, hs⟩ := hs
  have ht := hr.total
  have hnd' : ((rep.notar.filter (fun x => decide (x.1 ≠ h0))).map Prod.fst).Nodup :=
    hnd.sublist (List.Sublist.map _ List.filter_sublist)
  have h1 := (sum_drop (fun x => capped x.2 rep.total) h0 rep.notar hnd).1
  have h2 := sum_map_le (fun x => capped x.2 rep.total) (fun x => X.st (nt x.1))
    (rep.notar.filter (fun x => decide (x.1 ≠ h0)))
    (fun x hx => Nat.le_trans (Nat.min_le_left _ _) (hnot x ((List.mem_filter.mp hx).1)))
  have h3 := sum_any (X := X) nt hd2 _ hnd'
  have hO : ∀ n, sk n = true → (rep.notar.filter (fun x => decide (x.1 ≠ h0))).any (fun x => nt x.1 n) = false := by
    intro n hn
    cases e : (rep.notar.filter (fun x => decide (x.1 ≠ h0))).any (fun x => nt x.1 n)
    · rfl
    · obtain ⟨y, _, hy⟩ := List.any_eq_true.mp e
      rw [hd1 n y.1 hn] at hy; cases hy
  refine ⟨fun n => sk n || (rep.notar.filter (fun x => decide (x.1 ≠ h0))).any (fun x => nt x.1 n), ?_,
    fun n hn hS hc => ?_⟩
  · rw [st_disj hO]
    unfold stakes at hs
    rw [← ht]
    omega
  · rcases Bool.or_eq_true_iff.mp hS with hS | hS
    · obtain ⟨y, u, hy, hu, rfl⟩ := hsk n hn hc hS
      exact ⟨_, u, hy, hu, Or.inl rfl⟩
    · obtain ⟨x, hx, hxn⟩ := List.any_eq_true.mp hS
      have hne : x.1 ≠ h0 := by simpa using (List.mem_filter.mp hx).2
      obtain ⟨y, u, hy, hu, rfl⟩ := hnt n hn hc x.1 hxn
      exact ⟨_, u, hy, hu, Or.inr ⟨x.1, hne, rfl⟩⟩

end

/-! ## A node running `Voter` is `Honest` -/

theorem opens_iff (s : UInt64) : opens s ↔ (s.toNat % 4 = 0 ∨ s.toNat = 1) := by
  have h4 : (s % 4).toNat = s.toNat % 4 := UInt64.toNat_mod s 4
  unfold opens
  constructor
  · rintro (h | h)
    · left; rw [← h4, h]; rfl
    · right; rw [h]; rfl
  · rintro (h | h)
    · left; apply UInt64.toNat_inj.mp; rw [h4, h]; rfl
    · right; apply UInt64.toNat_inj.mp; rw [h]; rfl

section
variable {X : Net N ByteArray}

theorem seen_certified {sn : Seen} {t : Nat} (hs : SeenOk X sn t) {p : Block} (hc : isCertified sn p) :
    X.nfCert t p.slot.toNat p.id := by
  rcases hc with h | h | h
  · exact Net.notar_nf (Net.fin_notar (Or.inl (hs.fast _ _ h)))
  · exact Net.notar_nf (hs.notar _ _ h)
  · exact hs.nf _ _ h

theorem seen_final {sn : Seen} {t : Nat} (hs : SeenOk X sn t) {b : Block} (hf : isFinal sn b) :
    X.Finalized t b.slot.toNat b.id := by
  rcases hf with h | ⟨⟨_, h7⟩, h9⟩
  · exact Or.inl (hs.fast _ _ h)
  · exact Or.inr ⟨hs.final _ _ h7, hs.notar _ _ h9⟩

theorem seen_range {sn : Seen} {t : Nat} (hs : SeenOk X sn t) (P : Nat → Prop) (s : UInt64)
    (h : ∀ x : UInt64, P x.toNat → x < s → isSkipped sn x) : ∀ k, P k → k < s.toNat → X.skipCert t k := by
  intro k hk hks
  have hk' : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_trans hks (UInt64.toNat_lt s))
  obtain ⟨id, h11⟩ := h _ (by rw [hk']; exact hk) (UInt64.lt_iff_toNat_lt.mpr (by rw [hk']; exact hks))
  have := hs.skip _ _ h11
  rwa [hk'] at this

/-- **A node that runs `Voter`, told only true things, is `Honest`.** Its votes are the acts of its run
from `r0`, each at the time `τ i` of the event `i` it was cast in (`TOk`; `timed` gives such a timing of
every run); what its first `i` events told it was true at `τ i`. -/
theorem voter_honest (X : Net N ByteArray) (r0 : Block) (hS : Setup X r0) (h1 : 1 ≤ r0.slot.toNat)
    (T now : UInt64) (es : List Event) (hids : ∀ x ∈ es, x.ids) (τ : Nat → Nat)
    (hτ : ∀ i j, i ≤ j → τ i ≤ τ j) (hsn : ∀ i, i ≤ es.length → SeenOk X (seenOf (es.take i)) (τ i))
    (L : List (Act × Nat)) (hL1 : L.map Prod.fst = (run (start r0 T now) es).acts.toList) (hL2 : TOk r0 es L) :
    X.Honest (VoteSet.ofList (tv τ L)) := by
  have hv := Paper.voter_votes r0 T now es hids
  have acts_mem : ∀ a i, (a, i) ∈ L → a ∈ (run (start r0 T now) es).acts.toList := fun a i hm => by
    rw [← hL1]; exact List.mem_map_of_mem (f := Prod.fst) hm
  have inacts : ∀ v t, (v, t) ∈ tv τ L → v ∈ (run (start r0 T now) es).acts.toList.filterMap Paper.ofAct := by
    intro v t h
    obtain ⟨a, i, hm, ho, _⟩ := mem_tv h
    exact List.mem_filterMap.mpr ⟨a, acts_mem a i hm, ho⟩
  have get : ∀ a i, (a, i) ∈ L → ∃ pre : List (Act × Nat), (∀ x ∈ pre, x ∈ L ∧ x.2 ≤ i) ∧
      (∃ c, VoteOk r0 (seenOf (es.take i)) c (pre.map Prod.fst) a) ∧ SeenOk X (seenOf (es.take i)) (τ i) := by
    intro a i hm
    obtain ⟨pre, hp, hok⟩ := hL2.get hm
    exact ⟨pre, hp, hok, hsn i (hL2.le _ hm)⟩
  have pre_notar : ∀ (pre : List (Act × Nat)) i, (∀ x ∈ pre, x ∈ L ∧ x.2 ≤ i) → ∀ s id,
      (⟨1, s, id⟩ : Act) ∈ pre.map Prod.fst → ∃ u, u ≤ τ i ∧ (Alpenglow.Vote.notar s.toNat id, u) ∈ tv τ L := by
    intro pre i hp s id hm
    obtain ⟨⟨b, j⟩, hb, e⟩ := List.mem_map.mp hm
    simp only at e
    subst e
    obtain ⟨hbL, hj⟩ := hp _ hb
    exact ⟨τ j, hτ _ _ hj, tv_mem hbL (ofAct_one rfl)⟩
  have notOpens : ∀ (a : Act) s, a.slot.toNat = s → X.first s = false → ¬ opens a.slot := by
    intro a s hs hf ho
    have := hS.first s
    rw [hf, ← hs] at this
    rw [opens_iff] at ho
    simp [ho] at this
  have isOpens : ∀ (a : Act) s, a.slot.toNat = s → X.first s = true → opens a.slot := by
    intro a s hs hf
    have := hS.first s
    rw [hf, ← hs] at this
    exact (opens_iff _).mpr (of_decide_eq_true this.symm)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Lemma 22
    intro x t y u hx hy ix iy hs
    exact hv.notarOrSkip x (inacts _ _ hx) y (inacts _ _ hy) ix iy hs
  · -- Lemma 24
    intro s t y u hx hy hs
    exact hv.finalAlone s (inacts _ _ hx) y (inacts _ _ hy) hs
  · -- above the root
    intro s h t hm
    obtain ⟨a, i, hai, ho, _⟩ := mem_tv hm
    obtain ⟨k, hs, _⟩ := ofAct_notar ho
    rw [hS.genesis, hS.gslot, ← hs]
    exact notar_above r0 T now es h1 hids (acts_mem _ _ hai) k
  · -- a block of its slot
    intro s h t hm
    obtain ⟨a, i, hai, ho, _⟩ := mem_tv hm
    obtain ⟨k, hs, hid⟩ := ofAct_notar ho
    obtain ⟨pre, _, ⟨c, hok⟩, hsn'⟩ := get a i hai
    obtain ⟨_, p, hp, _⟩ := hok.notar k
    rw [← hs, ← hid]
    exact (hsn'.held _ hp).1
  · -- finalization after notarization, with a certificate
    intro s t hm
    obtain ⟨a, i, hai, ho, rfl⟩ := mem_tv hm
    obtain ⟨k, hs⟩ := ofAct_final ho
    obtain ⟨pre, hp, ⟨c, hok⟩, hsn'⟩ := get a i hai
    obtain ⟨_, id, h9, hn⟩ := hok.final k
    obtain ⟨u, hu, hvote⟩ := pre_notar pre i hp a.slot id hn
    refine ⟨id, u, hu, ?_, ?_⟩
    · rw [← hs]; exact hvote
    · rw [← hs]; exact hsn'.notar _ _ h9
  · -- Lemma 30's step
    intro s h t hm hf
    obtain ⟨a, i, hai, ho, rfl⟩ := mem_tv hm
    obtain ⟨k, hs, hid⟩ := ofAct_notar ho
    obtain ⟨pre, hp, ⟨c, hok⟩, hsn'⟩ := get a i hai
    have hno := notOpens a s hs hf
    obtain ⟨_, p, hph, hcase⟩ := hok.notar k
    rcases hcase with ⟨ho', _⟩ | ⟨_, hps, hpv⟩
    · exact (hno ho').elim
    obtain ⟨u, _, hvote⟩ := pre_notar pre i hp p.slot p.id hpv
    have e1 : a.slot.toNat = (p.slot.toNat + 1) % 2 ^ 64 := by rw [← hps, UInt64.toNat_add]; rfl
    have e2 : a.slot.toNat = p.slot.toNat + 1 := by
      rcases Nat.lt_or_ge (p.slot.toNat + 1) (2 ^ 64) with h | h
      · rw [e1, Nat.mod_eq_of_lt h]
      · exfalso
        apply hno
        rw [opens_iff]
        left
        have hp' := UInt64.toNat_lt p.slot
        have : p.slot.toNat + 1 = 2 ^ 64 := by omega
        rw [e1, this]
    refine ⟨u, ?_⟩
    rw [← hid, (hsn'.held _ hph).2.1, ← hs, e2]
    simpa using hvote
  · -- Definition 15, or the departure
    intro s h t hm hf
    obtain ⟨a, i, hai, ho, rfl⟩ := mem_tv hm
    obtain ⟨k, hs, hid⟩ := ofAct_notar ho
    obtain ⟨pre, _, ⟨c, hok⟩, hsn'⟩ := get a i hai
    have hop := isOpens a s hs hf
    obtain ⟨_, p, hph, hcase⟩ := hok.notar k
    have hra : ReadyAt r0 (seenOf (es.take i)) a.slot p := by
      rcases hcase with ⟨_, hra⟩ | ⟨hno, _⟩
      · exact hra
      · exact (hno hop).elim
    have hh := hsn'.held _ hph
    rw [← hid, hh.2.1]
    rcases hra with ⟨hc, hlt, hsk⟩ | ⟨b, hfb, hb, hbs, hsk⟩
    · refine Or.inl ⟨?_, ?_, ?_⟩
      · rcases hc with hc | hc
        · exact Or.inr (by rw [hh.2.2]; exact seen_certified hsn' hc)
        · exact Or.inl (by rw [hc, hS.genesis])
      · rw [hh.2.2, ← hs]; exact UInt64.lt_iff_toNat_lt.mp hlt
      · intro k hk hks
        rw [hh.2.2] at hk
        rw [← hs] at hks
        exact seen_range hsn' (fun k => p.slot.toNat < k) a.slot
          (fun x hx hxs => hsk x (UInt64.lt_iff_toNat_lt.mpr hx) hxs) k hk hks
    · have hbh := hsn'.held _ hb
      refine Or.inr ⟨b.id, ?_, hbh.2.1, ?_, ?_⟩
      · rw [hbh.1]; exact seen_final hsn' hfb
      · rw [hbh.1, ← hs]; exact UInt64.le_iff_toNat_le.mp hbs
      · intro k hk hks
        rw [hbh.1] at hk
        rw [← hs] at hks
        exact seen_range hsn' (fun k => b.slot.toNat ≤ k) a.slot
          (fun x hx hxs => hsk x (UInt64.le_iff_toNat_le.mpr hx) hxs) k hk hks
  · -- SafeToNotar's stake
    intro s h t hm
    obtain ⟨a, i, hai, ho, rfl⟩ := mem_tv hm
    obtain ⟨k, hs, hid⟩ := ofAct_nf ho
    obtain ⟨pre, _, ⟨c, hok⟩, hsn'⟩ := get a i hai
    obtain ⟨_, ⟨⟨rep, hrep, hslot, hns⟩, _, _⟩, _⟩ := hok.nf k
    have hslot' : rep.slot = a.slot := hslot
    have := rep_notar (hsn'.reports rep hrep) (id := a.id) hns
    rw [hslot'] at this
    rw [← hs, ← hid]
    exact this
  · -- SafeToNotar's parent
    intro s h t hm hf
    obtain ⟨a, i, hai, ho, rfl⟩ := mem_tv hm
    obtain ⟨k, hs, hid⟩ := ofAct_nf ho
    obtain ⟨pre, _, ⟨c, hok⟩, hsn'⟩ := get a i hai
    obtain ⟨_, _, hpo⟩ := hok.nf k
    obtain ⟨p, hph, hpk⟩ := hpo (notOpens a s hs hf)
    have hh := hsn'.held _ hph
    rw [← hid, hh.2.1, hh.2.2]
    rcases hpk with hc | hc | hc
    · exact Or.inr (seen_certified hsn' hc)
    · exact Or.inr (Net.notar_nf (Net.fin_notar (seen_final hsn' hc)))
    · exact Or.inl (by rw [hc, hS.genesis])
  · -- SafeToSkip's stake
    intro s t hm h0
    obtain ⟨a, i, hai, ho, rfl⟩ := mem_tv hm
    obtain ⟨k, hs⟩ := ofAct_sf ho
    obtain ⟨pre, _, ⟨c, hok⟩, hsn'⟩ := get a i hai
    obtain ⟨_, ⟨rep, hrep, hslot, hss⟩, _⟩ := hok.sf k
    have := rep_skip (hsn'.reports rep hrep) hss h0
    rw [hslot] at this
    rw [← hs]
    exact this

end

/-- **Theorem 1 for a network of `Voter`s.** Byzantine nodes hold less than a fifth of the stake; every
correct node runs `Voter` from the network's genesis block `r0`, its votes timed by the events they were
cast in, and is told only true things. Then two finalized blocks are on one chain: the one in the later (or
same) slot descends from the other. -/
theorem voter_safety (X : Net N ByteArray) (hA : X.A1) (r0 : Block) (hS : Setup X r0) (h1 : 1 ≤ r0.slot.toNat)
    (hrun : ∀ n ∈ X.nodes, X.correct n = true → ∃ (T now : UInt64) (es : List Event) (τ : Nat → Nat)
      (L : List (Act × Nat)), (∀ x ∈ es, x.ids) ∧ (∀ i j, i ≤ j → τ i ≤ τ j) ∧
      (∀ i, i ≤ es.length → SeenOk X (seenOf (es.take i)) (τ i)) ∧
      L.map Prod.fst = (run (start r0 T now) es).acts.toList ∧ TOk r0 es L ∧ X.votes n = VoteSet.ofList (tv τ L))
    {t t' s s' : Nat} {b b' : ByteArray} (hf : X.Finalized t s b) (hf' : X.Finalized t' s' b') (hle : s ≤ s') :
    X.Desc b b' := by
  refine Net.safety hA (fun n hn hc => ?_) hf hf' hle
  obtain ⟨T, now, es, τ, L, hids, hτ, hsn, hL1, hL2, hv⟩ := hrun n hn hc
  rw [hv]
  exact voter_honest X r0 hS h1 T now es hids τ hτ hsn L hL1 hL2

end Voter.Safety
