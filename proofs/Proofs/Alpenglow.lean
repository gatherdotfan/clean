/-!
# Alpenglow's voting rules, as the white paper states them

A specification, written from *Solana Alpenglow Consensus*, White Paper v1.2 (Kniep, Sliwinski,
Wattenhofer, July 29, 2026), and from nothing else: not from this client's code. Section numbers,
definitions, algorithms and line numbers below are the paper's.

* Table 5 (Definition 11): the votes.
* Definition 18: the state Votor keeps for each slot, and the pending blocks.
* Algorithm 2: `windowSlots`, `setTimeouts`, `tryNotar`, `tryFinal`, `trySkipWindow`,
  `checkPendingBlocks`.
* Algorithm 1: what Votor does on each event: `Block`, `Timeout`, `BlockNotarized`, `ParentReady`,
  `SafeToNotar`, `SafeToSkip`.

The events come from Blokstor (Definition 10), the Pool (Definitions 15 and 16) and the clock
(Definition 17). Here they are inputs: a run is Votor's state after any sequence of them, so what is
proven of every run holds whatever the Pool and the network do.

What is proven here, of every run, is what the paper's safety analysis (Section 3.1) uses about the
votes of one correct node:

* `Votes.notarOrSkip`, Lemma 22: in each slot a correct node casts one notarization vote or one skip
  vote, never both and never two different ones.
* `Votes.finalAlone`, Lemma 24 (and the skip vote, which `Voted` rules out): a node that cast the
  finalization vote in a slot cast no skip, skip-fallback or notar-fallback vote in it.
* `Votes.finalNotarized`, used by Lemmas 27 and 28: a finalization vote in a slot comes with the
  node's notarization vote for a block whose notarization certificate it holds.

`Proofs.AlpenglowGuard` then shows that the votes this client's guard lets through have the first
two properties, whatever `Voter` decides.
-/

set_option linter.unusedSectionVars false

namespace Alpenglow

/-- Table 5: the votes, about a block (its slot and hash) or a slot. -/
inductive Vote (H : Type) where
  | notar (s : Nat) (h : H)
  | notarFallback (s : Nat) (h : H)
  | skip (s : Nat)
  | skipFallback (s : Nat)
  | final (s : Nat)
  deriving DecidableEq

variable {H : Type} [DecidableEq H]

def Vote.slot : Vote H → Nat
  | .notar s _ => s
  | .notarFallback s _ => s
  | .skip s => s
  | .skipFallback s => s
  | .final s => s

/-- The votes Lemma 22 is about: a notarization vote or a skip vote. -/
def Vote.initial : Vote H → Bool
  | .notar _ _ => true
  | .skip _ => true
  | _ => false

/-- The votes that put `BadWindow` in a slot's state (Definition 18): skip, skip-fallback,
notar-fallback. -/
def Vote.bad : Vote H → Bool
  | .skip _ => true
  | .skipFallback _ => true
  | .notarFallback _ _ => true
  | _ => false

/-- What Blokstor reports of a block: `Block(slot(b), hash(b), hash(parent(b)))`. -/
structure Block (H : Type) where
  slot : Nat
  hash : H
  parent : H

/-- Definition 18: the objects that can be added to a slot's state (each only ever added). -/
structure SlotState (H : Type) where
  parentReady : List H
  voted : Bool
  votedNotar : List H
  blockNotarized : List H
  itsOver : Bool
  badWindow : Bool

def SlotState.empty : SlotState H := ⟨[], false, [], [], false, false⟩

/-- The protocol's constants: how many slots a leader window has (Solana: 4), and the delays of
Definition 17. -/
structure Params where
  window : Nat
  timeout : Nat
  block : Nat

/-- Whether `s` is the first slot of its leader window. -/
def Params.first (P : Params) (s : Nat) : Bool := s % P.window == 0

/-- Algorithm 2, line 1: `windowSlots(s)`, the slots of the leader window with slot `s`. -/
def Params.windowSlots (P : Params) (s : Nat) : List Nat :=
  (List.range P.window).map (fun i => s - s % P.window + i)

/-- Votor's state: Definition 18's state of every slot (initially empty), the pending blocks
(initially ⊥), the timeouts scheduled (slot, time), and the votes broadcast, in order. `horizon` bounds
the slots that have ever had a pending block, so that `checkPendingBlocks` can go through them. -/
structure State (H : Type) where
  slots : Nat → SlotState H
  pending : Nat → Option (Block H)
  horizon : Nat
  timeouts : List (Nat × Nat)
  sent : List (Vote H)

def State.init : State H := ⟨fun _ => SlotState.empty, fun _ => none, 0, [], []⟩

def State.set (st : State H) (s : Nat) (r : SlotState H) : State H :=
  { st with slots := fun k => if k = s then r else st.slots k }

def State.send (st : State H) (v : Vote H) : State H := { st with sent := st.sent ++ [v] }

def State.unpend (st : State H) (s : Nat) : State H :=
  { st with pending := fun k => if k = s then none else st.pending k }

/-- Algorithm 2, lines 3-5: `setTimeouts(s)`, `s` the first slot of a window: `Timeout(i)` at
`clock() + ∆timeout + (i − s + 1)·∆block` for every slot `i` of the window. -/
def setTimeouts (P : Params) (st : State H) (s now : Nat) : State H :=
  { st with timeouts := st.timeouts ++ (P.windowSlots s).map (fun i => (i, now + P.timeout + (i - s + 1) * P.block)) }

/-- Algorithm 2, lines 18-21: `tryFinal(s, hash(b))`. -/
def tryFinal (st : State H) (s : Nat) (h : H) : State H :=
  let r := st.slots s
  if h ∈ r.blockNotarized ∧ h ∈ r.votedNotar ∧ r.badWindow = false then
    (st.send (.final s)).set s { r with itsOver := true }
  else st

/-- Algorithm 2, lines 7-17: `tryNotar(Block(s, hash, hashparent))`. -/
def tryNotar (P : Params) (st : State H) (b : Block H) : Bool × State H :=
  let s := b.slot
  let r := st.slots s
  if r.voted then (false, st)
  else if (P.first s = true ∧ b.parent ∈ r.parentReady) ∨
      (P.first s = false ∧ b.parent ∈ (st.slots (s - 1)).votedNotar) then
    let st1 := ((st.send (.notar s b.hash)).set s { r with voted := true, votedNotar := r.votedNotar ++ [b.hash] }).unpend s
    (true, tryFinal st1 s b.hash)
  else (false, st)

/-- Algorithm 2, lines 24-27, for one slot `k` of the window. -/
def skipOne (st : State H) (k : Nat) : State H :=
  let r := st.slots k
  if r.voted then st
  else (((st.send (.skip k)).set k { r with voted := true, badWindow := true })).unpend k

/-- Algorithm 2, lines 22-27: `trySkipWindow(s)`. -/
def trySkipWindow (P : Params) (st : State H) (s : Nat) : State H :=
  (P.windowSlots s).foldl skipOne st

/-- One step of `checkPendingBlocks()`: `tryNotar(pendingBlocks[k])` if there is one. -/
def checkOne (P : Params) (st : State H) (k : Nat) : State H :=
  match st.pending k with
  | some b => (tryNotar P st b).2
  | none => st

/-- Algorithm 2, lines 28-30: `checkPendingBlocks()`, with increasing slot. -/
def checkPending (P : Params) (st : State H) : State H :=
  (List.range st.horizon).foldl (checkOne P) st

/-- The events Algorithm 1 handles. `ParentReady` carries the time it is emitted at, for the timeouts. -/
inductive Event (H : Type) where
  | block (b : Block H)
  | timeout (s : Nat)
  | blockNotarized (s : Nat) (h : H)
  | parentReady (s : Nat) (h : H) (now : Nat)
  | safeToNotar (s : Nat) (h : H)
  | safeToSkip (s : Nat)

/-- Algorithm 1. On `ParentReady` the timeouts are set the first time only (Definition 17: "the first
event ParentReady(s, ...)"; Algorithm 1's line 15 does not say so, the definition does). -/
def step (P : Params) (st : State H) : Event H → State H
  | .block b =>
    let (ok, st1) := tryNotar P st b
    if ok then checkPending P st1
    else if (st1.slots b.slot).voted = false then
      { st1 with pending := fun k => if k = b.slot then some b else st1.pending k,
                 horizon := max st1.horizon (b.slot + 1) }
    else st1
  | .timeout s =>
    if (st.slots s).voted = false then trySkipWindow P st s else st
  | .blockNotarized s h =>
    let r := st.slots s
    tryFinal (st.set s { r with blockNotarized := r.blockNotarized ++ [h] }) s h
  | .parentReady s h now =>
    let r := st.slots s
    let st1 := checkPending P (st.set s { r with parentReady := r.parentReady ++ [h] })
    if r.parentReady = [] then setTimeouts P st1 s now else st1
  | .safeToNotar s h =>
    let st1 := trySkipWindow P st s
    let r := st1.slots s
    if r.itsOver = false then (st1.send (.notarFallback s h)).set s { r with badWindow := true } else st1
  | .safeToSkip s =>
    let st1 := trySkipWindow P st s
    let r := st1.slots s
    if r.itsOver = false then (st1.send (.skipFallback s)).set s { r with badWindow := true } else st1

/-- Votor after a sequence of events. -/
def run (P : Params) (st : State H) (events : List (Event H)) : State H := events.foldl (step P) st

/-! ## What the safety analysis uses about one node's votes -/

/-- Lemmas 22 and 24 and what Lemmas 27 and 28 use, of a list of votes. -/
structure Votes (l : List (Vote H)) : Prop where
  /-- Lemma 22: one notarization or skip vote per slot. -/
  notarOrSkip : ∀ v ∈ l, ∀ w ∈ l, v.initial = true → w.initial = true → v.slot = w.slot → v = w
  /-- Lemma 24: a node that cast the finalization vote in a slot cast no skip, skip-fallback or
  notar-fallback vote in it. -/
  finalAlone : ∀ s, Vote.final s ∈ l → ∀ v ∈ l, v.slot = s → v.bad = false

/-! ## The invariant -/

structure Inv (st : State H) : Prop where
  voted : ∀ v ∈ st.sent, v.initial = true → (st.slots v.slot).voted = true
  initial : ∀ v ∈ st.sent, ∀ w ∈ st.sent, v.initial = true → w.initial = true → v.slot = w.slot → v = w
  votedNotar : ∀ s h, h ∈ (st.slots s).votedNotar → Vote.notar s h ∈ st.sent
  itsOver : ∀ s, Vote.final s ∈ st.sent → (st.slots s).itsOver = true
  bad : ∀ v ∈ st.sent, v.bad = true → (st.slots v.slot).badWindow = true
  final : ∀ s, Vote.final s ∈ st.sent → ∀ v ∈ st.sent, v.slot = s → v.bad = false
  finalNotar : ∀ s, Vote.final s ∈ st.sent → ∃ h, Vote.notar s h ∈ st.sent ∧ h ∈ (st.slots s).blockNotarized

theorem inv_init : Inv (State.init : State H) where
  voted := by simp [State.init]
  initial := by simp [State.init]
  votedNotar := by simp [State.init, SlotState.empty]
  itsOver := by simp [State.init]
  bad := by simp [State.init]
  final := by simp [State.init]
  finalNotar := by simp [State.init]

@[simp] theorem set_slots (st : State H) (s k : Nat) (r : SlotState H) :
    (st.set s r).slots k = if k = s then r else st.slots k := rfl
@[simp] theorem set_sent (st : State H) (s : Nat) (r : SlotState H) : (st.set s r).sent = st.sent := rfl
@[simp] theorem send_slots (st : State H) (v : Vote H) : (st.send v).slots = st.slots := rfl
@[simp] theorem send_sent (st : State H) (v : Vote H) : (st.send v).sent = st.sent ++ [v] := rfl
@[simp] theorem unpend_slots (st : State H) (s : Nat) : (st.unpend s).slots = st.slots := rfl
@[simp] theorem unpend_sent (st : State H) (s : Nat) : (st.unpend s).sent = st.sent := rfl

/-- The invariant depends only on the slots' state and the votes sent. -/
theorem inv_congr {st st' : State H} (h1 : st'.slots = st.slots) (h2 : st'.sent = st.sent) (hi : Inv st) : Inv st' := by
  obtain ⟨a, b, c, d, e, f, g⟩ := hi
  exact ⟨by rw [h1, h2]; exact a, by rw [h2]; exact b, by rw [h1, h2]; exact c, by rw [h1, h2]; exact d,
    by rw [h1, h2]; exact e, by rw [h2]; exact f, by rw [h1, h2]; exact g⟩

theorem inv_unpend {st : State H} (hi : Inv st) (s : Nat) : Inv (st.unpend s) := inv_congr (st := st) rfl rfl hi

theorem inv_setTimeouts (P : Params) {st : State H} (hi : Inv st) (s now : Nat) : Inv (setTimeouts P st s now) :=
  inv_congr (st := st) rfl rfl hi

theorem inv_tryFinal {st : State H} (hi : Inv st) (s : Nat) (h : H) : Inv (tryFinal st s h) := by
  unfold tryFinal
  dsimp only
  split
  · rename_i hc
    obtain ⟨hn, hv, hb⟩ := hc
    have hnotar := hi.votedNotar s h hv
    constructor
    · intro v hv' hin
      simp only [set_sent, send_sent, List.mem_append, List.mem_singleton] at hv'
      rcases hv' with hv' | rfl
      · have := hi.voted v hv' hin
        simp only [set_slots, send_slots]; split <;> simp_all
      · simp [Vote.initial] at hin
    · intro v hv' w hw' iv iw hs
      simp only [set_sent, send_sent, List.mem_append, List.mem_singleton] at hv' hw'
      rcases hv' with hv' | rfl
      · rcases hw' with hw' | rfl
        · exact hi.initial v hv' w hw' iv iw hs
        · simp [Vote.initial] at iw
      · simp [Vote.initial] at iv
    · intro k x hx
      simp only [set_slots, send_slots] at hx
      simp only [set_sent, send_sent, List.mem_append, List.mem_singleton]
      split at hx
      · subst_vars; exact Or.inl (hi.votedNotar _ _ hx)
      · exact Or.inl (hi.votedNotar _ _ hx)
    · intro k hk
      simp only [set_sent, send_sent, List.mem_append, List.mem_singleton] at hk
      simp only [set_slots, send_slots]
      rcases hk with hk | hk
      · split
        · rfl
        · exact hi.itsOver k hk
      · cases hk; simp
    · intro v hv' hbad
      simp only [set_sent, send_sent, List.mem_append, List.mem_singleton] at hv'
      simp only [set_slots, send_slots]
      rcases hv' with hv' | rfl
      · have := hi.bad v hv' hbad
        split
        · subst_vars; simpa using this
        · exact this
      · simp [Vote.bad] at hbad
    · intro k hk v hv' hvs
      simp only [set_sent, send_sent, List.mem_append, List.mem_singleton] at hk hv'
      rcases hv' with hv' | rfl
      · rcases hk with hk | hk
        · exact hi.final k hk v hv' hvs
        · -- the new finalization vote: `BadWindow ∉ state[s]`, so no bad vote of slot `s` was sent
          cases hk
          cases hbv : v.bad
          · rfl
          · have := hi.bad v hv' hbv
            rw [hvs] at this
            simp_all
      · simp [Vote.bad]
    · intro k hk
      simp only [set_sent, send_sent, List.mem_append, List.mem_singleton] at hk
      simp only [set_sent, send_sent, set_slots, send_slots, List.mem_append, List.mem_singleton]
      rcases hk with hk | hk
      · obtain ⟨x, hx1, hx2⟩ := hi.finalNotar k hk
        refine ⟨x, Or.inl hx1, ?_⟩
        split
        · subst_vars; simpa using hx2
        · exact hx2
      · cases hk
        exact ⟨h, Or.inl hnotar, by simpa using hn⟩
  · exact hi

/-- A slot's state that only gains: flags set stay set, certificates held stay held, and the
notarization votes recorded are the same. No vote is sent. -/
theorem inv_grow {st : State H} (hi : Inv st) (s : Nat) (r' : SlotState H)
    (hv : (st.slots s).voted = true → r'.voted = true) (hb : (st.slots s).badWindow = true → r'.badWindow = true)
    (ho : (st.slots s).itsOver = true → r'.itsOver = true) (hvn : r'.votedNotar = (st.slots s).votedNotar)
    (hbn : ∀ x ∈ (st.slots s).blockNotarized, x ∈ r'.blockNotarized) : Inv (st.set s r') := by
  constructor
  · intro v hv' hin
    simp only [set_slots, set_sent] at hv' ⊢
    by_cases hk : v.slot = s
    · simp only [hk, ite_true]; exact hv (hk ▸ hi.voted v hv' hin)
    · simp only [hk, ite_false]; exact hi.voted v hv' hin
  · simpa using hi.initial
  · intro k x hx
    simp only [set_slots, set_sent] at hx ⊢
    by_cases hk : k = s
    · subst hk; simp only [ite_true, hvn] at hx; exact hi.votedNotar _ _ hx
    · simp only [hk, ite_false] at hx; exact hi.votedNotar _ _ hx
  · intro k hk'
    simp only [set_slots, set_sent] at hk' ⊢
    by_cases hk : k = s
    · subst hk; simp only [ite_true]; exact ho (hi.itsOver _ hk')
    · simp only [hk, ite_false]; exact hi.itsOver _ hk'
  · intro v hv' hbad
    simp only [set_slots, set_sent] at hv' ⊢
    by_cases hk : v.slot = s
    · simp only [hk, ite_true]; exact hb (hk ▸ hi.bad v hv' hbad)
    · simp only [hk, ite_false]; exact hi.bad v hv' hbad
  · simpa using hi.final
  · intro k hk'
    simp only [set_slots, set_sent] at hk' ⊢
    obtain ⟨x, hx1, hx2⟩ := hi.finalNotar k hk'
    refine ⟨x, hx1, ?_⟩
    by_cases hk : k = s
    · subst hk; simp only [ite_true]; exact hbn x hx2
    · simp only [hk, ite_false]; exact hx2

/-- Algorithm 2, lines 12-13: the notarization vote, in a slot not voted in yet. -/
theorem inv_notar {st : State H} (hi : Inv st) (s : Nat) (h : H) (hnv : (st.slots s).voted = false) :
    Inv ((st.send (.notar s h)).set s { st.slots s with voted := true, votedNotar := (st.slots s).votedNotar ++ [h] }) := by
  have fresh : ∀ v ∈ st.sent, v.initial = true → v.slot ≠ s := by
    intro v hv hin hs
    have := hi.voted v hv hin
    rw [hs, hnv] at this
    exact Bool.false_ne_true this
  constructor
  · intro v hv' hin
    simp only [set_slots, set_sent, send_slots, send_sent, List.mem_append, List.mem_singleton] at hv' ⊢
    by_cases hk : v.slot = s
    · simp [hk]
    · simp only [hk, ite_false]
      rcases hv' with hv' | rfl
      · exact hi.voted v hv' hin
      · exact absurd rfl hk
  · intro v hv' w hw' iv iw hvw
    simp only [set_sent, send_sent, List.mem_append, List.mem_singleton] at hv' hw'
    rcases hv' with hv' | rfl <;> rcases hw' with hw' | rfl
    · exact hi.initial v hv' w hw' iv iw hvw
    · exact absurd hvw (fresh v hv' iv)
    · exact absurd hvw.symm (fresh w hw' iw)
    · rfl
  · intro k x hx
    simp only [set_slots, send_slots, set_sent, send_sent, List.mem_append, List.mem_singleton] at hx ⊢
    by_cases hk : k = s
    · subst hk
      simp only [ite_true, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact Or.inl (hi.votedNotar _ _ hx)
      · exact Or.inr rfl
    · simp only [hk, ite_false] at hx; exact Or.inl (hi.votedNotar _ _ hx)
  · intro k hk'
    simp only [set_slots, send_slots, set_sent, send_sent, List.mem_append, List.mem_singleton] at hk' ⊢
    rcases hk' with hk' | hk'
    · by_cases hk : k = s
      · subst hk; simp only [ite_true]; exact hi.itsOver _ hk'
      · simp only [hk, ite_false]; exact hi.itsOver _ hk'
    · cases hk'
  · intro v hv' hbad
    simp only [set_slots, send_slots, set_sent, send_sent, List.mem_append, List.mem_singleton] at hv' ⊢
    rcases hv' with hv' | rfl
    · by_cases hk : v.slot = s
      · simp only [hk, ite_true]; exact hk ▸ hi.bad v hv' hbad
      · simp only [hk, ite_false]; exact hi.bad v hv' hbad
    · simp [Vote.bad] at hbad
  · intro k hk' v hv' hvs
    simp only [set_sent, send_sent, List.mem_append, List.mem_singleton] at hk' hv'
    rcases hk' with hk' | hk'
    · rcases hv' with hv' | rfl
      · exact hi.final k hk' v hv' hvs
      · rfl
    · cases hk'
  · intro k hk'
    simp only [set_slots, send_slots, set_sent, send_sent, List.mem_append, List.mem_singleton] at hk' ⊢
    rcases hk' with hk' | hk'
    · obtain ⟨x, hx1, hx2⟩ := hi.finalNotar k hk'
      refine ⟨x, Or.inl hx1, ?_⟩
      by_cases hk : k = s
      · subst hk; simpa using hx2
      · simp only [hk, ite_false]; exact hx2
    · cases hk'

/-- Algorithm 2, lines 25-26: the skip vote, in a slot not voted in yet. -/
theorem inv_skip {st : State H} (hi : Inv st) (s : Nat) (hnv : (st.slots s).voted = false) :
    Inv ((st.send (.skip s)).set s { st.slots s with voted := true, badWindow := true }) := by
  have fresh : ∀ v ∈ st.sent, v.initial = true → v.slot ≠ s := by
    intro v hv hin hs
    have := hi.voted v hv hin
    rw [hs, hnv] at this
    exact Bool.false_ne_true this
  -- no finalization vote in the slot: it would have come with a notarization vote, so with `Voted`
  have nofinal : Vote.final s ∉ st.sent := by
    intro hf
    obtain ⟨x, hx, _⟩ := hi.finalNotar s hf
    exact fresh _ hx rfl rfl
  constructor
  · intro v hv' hin
    simp only [set_slots, set_sent, send_slots, send_sent, List.mem_append, List.mem_singleton] at hv' ⊢
    by_cases hk : v.slot = s
    · simp [hk]
    · simp only [hk, ite_false]
      rcases hv' with hv' | rfl
      · exact hi.voted v hv' hin
      · exact absurd rfl hk
  · intro v hv' w hw' iv iw hvw
    simp only [set_sent, send_sent, List.mem_append, List.mem_singleton] at hv' hw'
    rcases hv' with hv' | rfl <;> rcases hw' with hw' | rfl
    · exact hi.initial v hv' w hw' iv iw hvw
    · exact absurd hvw (fresh v hv' iv)
    · exact absurd hvw.symm (fresh w hw' iw)
    · rfl
  · intro k x hx
    simp only [set_slots, send_slots, set_sent, send_sent, List.mem_append, List.mem_singleton] at hx ⊢
    by_cases hk : k = s
    · subst hk; simp only [ite_true] at hx; exact Or.inl (hi.votedNotar _ _ hx)
    · simp only [hk, ite_false] at hx; exact Or.inl (hi.votedNotar _ _ hx)
  · intro k hk'
    simp only [set_slots, send_slots, set_sent, send_sent, List.mem_append, List.mem_singleton] at hk' ⊢
    rcases hk' with hk' | hk'
    · by_cases hk : k = s
      · subst hk; simp only [ite_true]; exact hi.itsOver _ hk'
      · simp only [hk, ite_false]; exact hi.itsOver _ hk'
    · cases hk'
  · intro v hv' hbad
    simp only [set_slots, send_slots, set_sent, send_sent, List.mem_append, List.mem_singleton] at hv' ⊢
    by_cases hk : v.slot = s
    · simp [hk]
    · simp only [hk, ite_false]
      rcases hv' with hv' | rfl
      · exact hi.bad v hv' hbad
      · exact absurd rfl hk
  · intro k hk' v hv' hvs
    simp only [set_sent, send_sent, List.mem_append, List.mem_singleton] at hk' hv'
    rcases hk' with hk' | hk'
    · rcases hv' with hv' | rfl
      · exact hi.final k hk' v hv' hvs
      · simp only [Vote.slot] at hvs; subst hvs; exact absurd hk' nofinal
    · cases hk'
  · intro k hk'
    simp only [set_slots, send_slots, set_sent, send_sent, List.mem_append, List.mem_singleton] at hk' ⊢
    rcases hk' with hk' | hk'
    · obtain ⟨x, hx1, hx2⟩ := hi.finalNotar k hk'
      refine ⟨x, Or.inl hx1, ?_⟩
      by_cases hk : k = s
      · subst hk; simpa using hx2
      · simp only [hk, ite_false]; exact hx2
    · cases hk'

/-- Algorithm 1, lines 19-20 and 24-25: a fallback vote, in a slot with no finalization vote cast. -/
theorem inv_fallback {st : State H} (hi : Inv st) (v : Vote H) (hin : v.initial = false) (hb : v.bad = true)
    (hnf : ∀ k, v ≠ Vote.final k) (hno : (st.slots v.slot).itsOver = false) :
    Inv ((st.send v).set v.slot { st.slots v.slot with badWindow := true }) := by
  constructor
  · intro w hw iw
    simp only [set_slots, set_sent, send_slots, send_sent, List.mem_append, List.mem_singleton] at hw ⊢
    rcases hw with hw | rfl
    · by_cases hk : w.slot = v.slot
      · simp only [hk, ite_true]; exact hk ▸ hi.voted w hw iw
      · simp only [hk, ite_false]; exact hi.voted w hw iw
    · rw [hin] at iw; cases iw
  · intro a ha b hb' ia ib hab
    simp only [set_sent, send_sent, List.mem_append, List.mem_singleton] at ha hb'
    rcases ha with ha | rfl
    · rcases hb' with hb' | rfl
      · exact hi.initial a ha b hb' ia ib hab
      · rw [hin] at ib; cases ib
    · rw [hin] at ia; cases ia
  · intro k x hx
    simp only [set_slots, send_slots, set_sent, send_sent, List.mem_append, List.mem_singleton] at hx ⊢
    by_cases hk : k = v.slot
    · simp only [hk, ite_true] at hx; exact Or.inl (hk ▸ hi.votedNotar _ _ hx)
    · simp only [hk, ite_false] at hx; exact Or.inl (hi.votedNotar _ _ hx)
  · intro k hk'
    simp only [set_slots, send_slots, set_sent, send_sent, List.mem_append, List.mem_singleton] at hk' ⊢
    rcases hk' with hk' | hk'
    · by_cases hk : k = v.slot
      · simp only [hk, ite_true]; exact hk ▸ hi.itsOver _ hk'
      · simp only [hk, ite_false]; exact hi.itsOver _ hk'
    · exact absurd hk'.symm (hnf k)
  · intro w hw hbad
    simp only [set_slots, send_slots, set_sent, send_sent, List.mem_append, List.mem_singleton] at hw ⊢
    by_cases hk : w.slot = v.slot
    · simp [hk]
    · simp only [hk, ite_false]
      rcases hw with hw | rfl
      · exact hi.bad w hw hbad
      · exact absurd rfl hk
  · intro k hk' w hw hws
    simp only [set_sent, send_sent, List.mem_append, List.mem_singleton] at hk' hw
    rcases hk' with hk' | hk'
    · rcases hw with hw | rfl
      · exact hi.final k hk' w hw hws
      · -- the fallback vote's slot has no finalization vote: `ItsOver ∉ state[s]`
        have := hi.itsOver k hk'
        rw [← hws, hno] at this
        cases this
    · exact absurd hk'.symm (hnf k)
  · intro k hk'
    simp only [set_slots, send_slots, set_sent, send_sent, List.mem_append, List.mem_singleton] at hk' ⊢
    rcases hk' with hk' | hk'
    · obtain ⟨x, hx1, hx2⟩ := hi.finalNotar k hk'
      refine ⟨x, Or.inl hx1, ?_⟩
      by_cases hk : k = v.slot
      · simp only [hk, ite_true]; exact hk ▸ hx2
      · simp only [hk, ite_false]; exact hx2
    · exact absurd hk'.symm (hnf k)

theorem inv_foldl {α : Type} (f : State H → α → State H) (hf : ∀ st x, Inv st → Inv (f st x)) :
    ∀ (l : List α) (st : State H), Inv st → Inv (l.foldl f st)
  | [], _, hi => hi
  | x :: xs, st, hi => inv_foldl f hf xs (f st x) (hf st x hi)

theorem inv_tryNotar (P : Params) {st : State H} (hi : Inv st) (b : Block H) : Inv (tryNotar P st b).2 := by
  unfold tryNotar
  dsimp only
  split
  · exact hi
  · rename_i hnv
    split
    · exact inv_tryFinal (inv_unpend (inv_notar hi b.slot b.hash (by simpa using hnv)) _) _ _
    · exact hi

theorem inv_skipOne {st : State H} (hi : Inv st) (k : Nat) : Inv (skipOne st k) := by
  unfold skipOne
  dsimp only
  split
  · exact hi
  · rename_i hnv
    exact inv_unpend (inv_skip hi k (by simpa using hnv)) _

theorem inv_trySkipWindow (P : Params) {st : State H} (hi : Inv st) (s : Nat) : Inv (trySkipWindow P st s) :=
  inv_foldl skipOne (fun _ k h => inv_skipOne h k) _ _ hi

theorem inv_checkPending (P : Params) {st : State H} (hi : Inv st) : Inv (checkPending P st) := by
  unfold checkPending
  apply inv_foldl (checkOne P) _ _ _ hi
  intro st k h
  unfold checkOne
  split
  · exact inv_tryNotar P h _
  · exact h

theorem inv_step (P : Params) {st : State H} (hi : Inv st) (e : Event H) : Inv (step P st e) := by
  cases e with
  | block b =>
    have h1 := inv_tryNotar P hi b
    rcases ht : tryNotar P st b with ⟨ok, st1⟩
    rw [ht] at h1
    simp only [step, ht]
    split
    · exact inv_checkPending P h1
    · split
      · exact inv_congr (st := st1) rfl rfl h1
      · exact h1
  | timeout s =>
    simp only [step]
    split
    · exact inv_trySkipWindow P hi s
    · exact hi
  | blockNotarized s h =>
    simp only [step]
    apply inv_tryFinal
    exact inv_grow hi s { st.slots s with blockNotarized := (st.slots s).blockNotarized ++ [h] } id id id rfl
      (fun x hx => List.mem_append_left _ hx)
  | parentReady s h now =>
    simp only [step]
    split
    · apply inv_setTimeouts
      apply inv_checkPending
      exact inv_grow hi s { st.slots s with parentReady := (st.slots s).parentReady ++ [h] } id id id rfl (fun _ hx => hx)
    · apply inv_checkPending
      exact inv_grow hi s { st.slots s with parentReady := (st.slots s).parentReady ++ [h] } id id id rfl (fun _ hx => hx)
  | safeToNotar s h =>
    simp only [step]
    have h1 := inv_trySkipWindow P hi s
    split
    · rename_i hno
      exact inv_fallback h1 (.notarFallback s h) rfl rfl (fun _ hc => by cases hc) (by simpa [Vote.slot] using hno)
    · exact h1
  | safeToSkip s =>
    simp only [step]
    have h1 := inv_trySkipWindow P hi s
    split
    · rename_i hno
      exact inv_fallback h1 (.skipFallback s) rfl rfl (fun _ hc => by cases hc) (by simpa [Vote.slot] using hno)
    · exact h1

theorem inv_run (P : Params) (events : List (Event H)) : Inv (run P (State.init : State H) events) :=
  inv_foldl (step P) (fun _ e h => inv_step P h e) events _ inv_init

/-- **Lemmas 22 and 24**, of every run of Algorithms 1 and 2: whatever the events, the votes a correct
node broadcasts have one notarization or skip vote per slot, and none of skip, skip-fallback or
notar-fallback in a slot it cast its finalization vote in. -/
theorem votes_run (P : Params) (events : List (Event H)) : Votes (run P (State.init : State H) events).sent :=
  let hi := inv_run P events
  ⟨hi.initial, hi.final⟩

/-- What Lemmas 27 and 28 use: a finalization vote in a slot comes with the node's notarization vote
for a block whose notarization certificate it holds (`BlockNotarized`). -/
theorem final_notarized (P : Params) (events : List (Event H)) (s : Nat)
    (hf : Vote.final s ∈ (run P (State.init : State H) events).sent) :
    ∃ h, Vote.notar s h ∈ (run P State.init events).sent ∧ h ∈ ((run P State.init events).slots s).blockNotarized :=
  (inv_run P events).finalNotar s hf

end Alpenglow
