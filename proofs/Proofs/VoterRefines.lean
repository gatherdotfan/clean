import Proofs.Voter

/-!
# `Voter`'s votes are Algorithm 1's

The white paper's Algorithm 1 (v1.2) puts a guard on each vote it casts. Here, checked by Lean's
kernel, every vote `Voter` casts from `start` on, whatever the events, meets the guard of its kind:
`votes_refine`. Each event appends to the acts, and every vote it appends meets its guard, given what
the rules were told up to and including that event (`Seen`: certificates, blocks, the stake that voted
in a slot) and the votes cast before it.

* **Notarize** (`TRYNOTAR`, `NotarOk`): no vote in the slot yet (`Voted`); if the slot is the first of its
  leader window, the block's parent is ready for it (Definition 15, `ParentReady`: the parent has a
  notarization or notar-fallback certificate, and every slot between has a skip certificate); otherwise
  the parent is the block of the slot before, which this validator voted to notarize.
* **Finalize** (`TRYFINAL`, `FinalOk`): no finalization, skip or fallback vote in the slot yet (`ItsOver`,
  `BadWindow`); a notarization certificate for a block (`BlockNotarized`) this validator voted to
  notarize (`VotedNotar`).
* **Skip** (`TRYSKIPWINDOW`, `SkipOk`): no vote in the slot yet, and a reason in its window (`Why`): a
  deadline has passed (`Timeout`, Definition 17: deadlines are set only for a window found ready, for the
  slots from the ready one on), for a slot that had no vote when the event began; or a fallback vote is
  due in the window (`SafeToNotar`, `SafeToSkip`).
* **Notar-fallback** (`SafeToNotar`, Definition 16, `NotarFallbackOk`): no finalization vote in the slot yet,
  nor a notar-fallback vote for this block; this validator voted in the slot, but not to notarize this
  block; the stake that voted for it was two fifths, or one fifth with three fifths voting for it or to
  skip; and, in a slot that does not open its window, the block's parent is certified (or final, or the
  block this validator started from).
* **Skip-fallback** (`SafeToSkip`, Definition 16, `SkipFallbackOk`): no finalization or skip-fallback vote
  in the slot yet; this validator voted to notarize a block there; and the stake that voted to skip, or
  for other blocks than the most voted for, was two fifths.

Stake is counted as reported to the rules, each block's at most the total (`capped`).

Where `Voter` departs from the paper on purpose, as Agave does, the statement says so:

* **Slot 1** counts as the first slot of a window: slot 0 is genesis, so the first window starts there.
* **A final block's window** (`State.armFinal`): when a block `b` held here is final and nothing was
  ready in its window, `b`'s parent counts as ready for `b`'s slot, and for later slots while they are
  certified skipped (`ByFinal`).
* **The root's block** counts as ready for the slot after it at `start`, and as certified for a
  notar-fallback vote (`ParentOk`).

Assumptions (`Event.ids`): block ids, and the block ids in notarization certificates, are not empty.
They are 32-byte hashes; an empty id would make `voted` look unset.
-/

namespace Voter

/-! ## What the rules were told -/

/-- The stake that voted in a slot, as the vote service reported it: for each block, and to skip, of
`total`. -/
structure Report where
  slot : UInt64
  notar : List (ByteArray × UInt64)
  skip : UInt64
  total : UInt64

/-- What the vote service has told the rules so far: the certificates (kind, slot, block id), the blocks
executed and found valid (each with the block it is built on), and the stake reports. -/
structure Seen where
  certs : List (UInt8 × UInt64 × ByteArray)
  held : List Held
  reports : List Report

def Seen.add (sn : Seen) : Event → Seen
  | .block b p _ => { sn with held := ⟨b, p⟩ :: sn.held }
  | .certificate k s id _ => { sn with certs := (k, s, id) :: sn.certs }
  | .weigh s notar skip total => { sn with reports := ⟨s, notar.toList, skip, total⟩ :: sn.reports }
  | .stall _ => sn
  | .tick _ => sn

def Seen.none : Seen := ⟨[], [], []⟩

/-- What a run of events told the rules. -/
def seenOf (es : List Event) : Seen := es.foldl Seen.add Seen.none

def Seen.le (a b : Seen) : Prop :=
  (∀ c ∈ a.certs, c ∈ b.certs) ∧ (∀ h ∈ a.held, h ∈ b.held) ∧ (∀ r ∈ a.reports, r ∈ b.reports)

/-- Block ids are not empty, in blocks and in notarization certificates. -/
def Event.ids : Event → Prop
  | .block b p _ => b.id.size ≠ 0 ∧ p.id.size ≠ 0
  | .certificate k _ id _ => k = 9 → id.size ≠ 0
  | _ => True

/-- A certificate that `b` is notarized: notarization, notar-fallback, or fast finalization (which
implies notarization). -/
def isCertified (sn : Seen) (b : Block) : Prop :=
  (8, b.slot, b.id) ∈ sn.certs ∨ (9, b.slot, b.id) ∈ sn.certs ∨ (10, b.slot, b.id) ∈ sn.certs

def isSkipped (sn : Seen) (s : UInt64) : Prop := ∃ id, (11, s, id) ∈ sn.certs

/-- Definition 14: fast-finalized, or notarized with a finalization certificate for its slot. -/
def isFinal (sn : Seen) (b : Block) : Prop :=
  (8, b.slot, b.id) ∈ sn.certs ∨ ((∃ id, (7, b.slot, id) ∈ sn.certs) ∧ (9, b.slot, b.id) ∈ sn.certs)

/-- Definition 15, `ParentReady(s, p)`: `p` is certified (or is the block the node started from), and
every slot strictly between `p`'s and `s` is certified skipped. -/
def Ready (r0 : Block) (sn : Seen) (s : UInt64) (p : Block) : Prop :=
  (isCertified sn p ∨ p = r0) ∧ p.slot < s ∧ ∀ x, p.slot < x → x < s → isSkipped sn x

/-- The departure for a final block's window: a final block `b` held here built on `p` makes `p` ready
for `b`'s slot, and for the slots after it while they are certified skipped. -/
def ByFinal (sn : Seen) (s : UInt64) (p : Block) : Prop :=
  ∃ b, isFinal sn b ∧ (⟨b, p⟩ : Held) ∈ sn.held ∧ b.slot ≤ s ∧ ∀ x, b.slot ≤ x → x < s → isSkipped sn x

def ReadyAt (r0 : Block) (sn : Seen) (s : UInt64) (p : Block) : Prop := Ready r0 sn s p ∨ ByFinal sn s p

/-- The first slot of a leader window (slot 1 for the first window, slot 0 being genesis). -/
def opens (s : UInt64) : Prop := s % 4 = 0 ∨ s = 1

/-- `Voted ∈ state[s]`: a vote to notarize or to skip `s` among `before`. -/
def Voted (s : UInt64) (before : List Act) : Prop := ∃ v ∈ before, v.slot = s ∧ (v.kind = 1 ∨ v.kind = 3)

/-- A block's stake as reported, counted up to the total. -/
def capped (x total : UInt64) : Nat := min x.toNat total.toNat

/-- Definition 16's stake for a block `x` (its id and stake): two fifths, or one fifth with three fifths
for it or to skip. -/
def enough (skip total : UInt64) (x : ByteArray × UInt64) : Prop :=
  5 * capped x.2 total ≥ 2 * total.toNat ∨
    (5 * capped x.2 total ≥ total.toNat ∧ 5 * (skip.toNat + capped x.2 total) ≥ 3 * total.toNat)

def notarStake (rep : Report) (id : ByteArray) : Prop :=
  rep.total ≠ 0 ∧ ∃ x ∈ rep.notar, x.1 = id ∧ enough rep.skip rep.total x

def stakes (rep : Report) : List Nat := rep.notar.map (fun x => capped x.2 rep.total)

/-- Definition 16's stake to skip: what voted to skip, or for other blocks than the most voted for, is two
fifths. -/
def skipStake (rep : Report) : Prop :=
  rep.total ≠ 0 ∧ 5 * (rep.skip.toNat + ((stakes rep).sum - (stakes rep).foldl max 0)) ≥ 2 * rep.total.toNat

/-- `SafeToNotar(s, b)`: the stake for `b`, and this validator voted in `s`, but not to notarize `b`. -/
def SafeNotar (sn : Seen) (before : List Act) (b : Block) : Prop :=
  (∃ rep ∈ sn.reports, rep.slot = b.slot ∧ notarStake rep b.id) ∧ Voted b.slot before ∧
    (⟨1, b.slot, b.id⟩ : Act) ∉ before

/-- `SafeToSkip(s)`: the stake to skip, and this validator voted to notarize a block of `s`. -/
def SafeSkip (sn : Seen) (before : List Act) (s : UInt64) : Prop :=
  (∃ rep ∈ sn.reports, rep.slot = s ∧ skipStake rep) ∧ ∃ id, (⟨1, s, id⟩ : Act) ∈ before

/-- Where a window is found ready, for its deadlines: at its first slot (by Definition 15, or the
final-block departure), at the slot of a final block held here (the final-block rule, `armFinal`), or
just after the block this validator started from (`start`). -/
def Origin (r0 : Block) (sn : Seen) (w : UInt64) : Prop :=
  w % 4 = 0 ∨ (∃ b p, isFinal sn b ∧ (⟨b, p⟩ : Held) ∈ sn.held ∧ b.slot = w) ∨ w = r0.slot + 1

/-- Definition 17: a deadline is set for a window found ready, for a slot of it from the ready one on. -/
def Deadline (r0 : Block) (sn : Seen) (t : Timer) : Prop :=
  (∃ p, ReadyAt r0 sn t.ready p) ∧ first t.slot = first t.ready ∧ t.ready ≤ t.slot ∧ Origin r0 sn t.ready

/-- The event a vote is cast in: the time, if it is a tick, and the votes cast, the deadlines set and the
root, before it. -/
structure Ctx where
  tick : Option UInt64
  acts0 : List Act
  timers0 : List Timer
  root0 : UInt64

/-- A reason to skip the window that starts at `w`: a deadline of it has passed for a slot not voted in
when the event began (`Timeout`), or a fallback vote is due in it (`SafeToNotar`, `SafeToSkip`). -/
def Why (r0 : Block) (sn : Seen) (c : Ctx) (before : List Act) (w : UInt64) : Prop :=
  (∃ now, c.tick = some now ∧ ∃ t, Deadline r0 sn t ∧ first t.slot = w ∧ t.at_ ≤ now ∧ ¬ Voted t.slot c.acts0 ∧
    t ∈ c.timers0 ∧ c.root0 < t.slot) ∨
  (∃ s, first s = w ∧ ((∃ b : Block, b.slot = s ∧ SafeNotar sn before b) ∨ SafeSkip sn before s))

/-- `TRYNOTAR`'s guard on a vote to notarize `a`, given the votes cast `before` it. -/
def NotarOk (r0 : Block) (sn : Seen) (before : List Act) (a : Act) : Prop :=
  ¬ Voted a.slot before ∧
  ∃ p, (⟨⟨a.slot, a.id⟩, p⟩ : Held) ∈ sn.held ∧
    ((opens a.slot ∧ ReadyAt r0 sn a.slot p) ∨
     (¬ opens a.slot ∧ p.slot + 1 = a.slot ∧ (⟨1, p.slot, p.id⟩ : Act) ∈ before))

/-- `TRYFINAL`'s guard on a vote to finalize `a.slot`. -/
def FinalOk (sn : Seen) (before : List Act) (a : Act) : Prop :=
  (∀ v ∈ before, v.slot = a.slot → v.kind ≠ 2 ∧ v.kind ≠ 3 ∧ v.kind ≠ 4 ∧ v.kind ≠ 5) ∧
  ∃ id, (9, a.slot, id) ∈ sn.certs ∧ (⟨1, a.slot, id⟩ : Act) ∈ before

/-- `TRYSKIPWINDOW`'s guard on a vote to skip `a.slot`. -/
def SkipOk (r0 : Block) (sn : Seen) (c : Ctx) (before : List Act) (a : Act) : Prop :=
  ¬ Voted a.slot before ∧ Why r0 sn c before (first a.slot)

/-- A parent a notar-fallback vote may build on: certified, final, or the block this validator started from. -/
def ParentOk (r0 : Block) (sn : Seen) (p : Block) : Prop := isCertified sn p ∨ isFinal sn p ∨ p = r0

/-- The guard on a notar-fallback vote for block `⟨a.slot, a.id⟩`. -/
def NotarFallbackOk (r0 : Block) (sn : Seen) (before : List Act) (a : Act) : Prop :=
  (∀ v ∈ before, v.slot = a.slot → v.kind ≠ 2 ∧ ¬ (v.kind = 4 ∧ v.id = a.id)) ∧
  SafeNotar sn before ⟨a.slot, a.id⟩ ∧
  (¬ opens a.slot → ∃ p, (⟨⟨a.slot, a.id⟩, p⟩ : Held) ∈ sn.held ∧ ParentOk r0 sn p)

/-- The guard on a skip-fallback vote in `a.slot`. -/
def SkipFallbackOk (sn : Seen) (before : List Act) (a : Act) : Prop :=
  (∀ v ∈ before, v.slot = a.slot → v.kind ≠ 2 ∧ v.kind ≠ 5) ∧ SafeSkip sn before a.slot

/-- Algorithm 1's guard on an act of its kind (the rest are not votes). -/
structure VoteOk (r0 : Block) (sn : Seen) (c : Ctx) (before : List Act) (a : Act) : Prop where
  notar : a.kind = 1 → NotarOk r0 sn before a
  final : a.kind = 2 → FinalOk sn before a
  skip : a.kind = 3 → SkipOk r0 sn c before a
  nf : a.kind = 4 → NotarFallbackOk r0 sn before a
  sf : a.kind = 5 → SkipFallbackOk sn before a

/-- Acts appended after `base`, each meeting its guard given the acts before it. -/
inductive NewOk (r0 : Block) (sn : Seen) (c : Ctx) (base : List Act) : List Act → Prop
  | nil : NewOk r0 sn c base []
  | push (l : List Act) (a : Act) : NewOk r0 sn c base l → VoteOk r0 sn c (base ++ l) a →
      NewOk r0 sn c base (l ++ [a])

theorem NewOk.trans {r0 : Block} {sn : Seen} {c : Ctx} {base l1 l2 : List Act} (h1 : NewOk r0 sn c base l1)
    (h2 : NewOk r0 sn c (base ++ l1) l2) : NewOk r0 sn c base (l1 ++ l2) := by
  induction h2 with
  | nil => simpa using h1
  | push l a _ ha ih =>
    rw [← List.append_assoc]
    exact NewOk.push _ _ ih (by simpa [List.append_assoc] using ha)

/-! ## What the state holds -/

/-- What one slot's record may hold, given what was seen and the acts so far. -/
structure RecOk (r0 : Block) (sn : Seen) (acts : List Act) (r : Slot) : Prop where
  ready : ∀ p ∈ r.ready.toList, ReadyAt r0 sn r.slot p
  skipCert : r.skipCert = true → isSkipped sn r.slot ∧ r.slot ≠ 0
  notarized : ∀ b ∈ r.notarized.toList, b.slot = r.slot ∧ (9, b.slot, b.id) ∈ sn.certs
  finalCert : r.finalCert = true → ∃ id, (7, r.slot, id) ∈ sn.certs
  held : ∀ h ∈ r.held.toList, h ∈ sn.held
  voted : r.voted.size ≠ 0 → (⟨1, r.slot, r.voted⟩ : Act) ∈ acts
  skipped : r.skipped = true → (⟨3, r.slot, ByteArray.empty⟩ : Act) ∈ acts
  certified : ∀ b ∈ r.certified.toList, isCertified sn b
  safe : ∀ b ∈ r.safe.toList, b.slot = r.slot ∧ SafeNotar sn acts b

/-- A vote cast in a slot is noted in its record. -/
structure Marks (r : Slot) (v : Act) : Prop where
  any : v.kind = 1 ∨ v.kind = 3 → r.any = true
  over : v.kind = 2 → r.over = true
  bad : v.kind = 3 ∨ v.kind = 4 ∨ v.kind = 5 → r.bad = true
  voted : v.kind = 1 → r.voted = v.id ∧ v.id.size ≠ 0
  fb : v.kind = 4 → has r.fallbacks v.id = true
  sf : v.kind = 5 → r.skipFallback = true

/-- A record put in place of `a` keeps what `a` notes. -/
structure Mono (a b : Slot) : Prop where
  any : a.any = true → b.any = true
  over : a.over = true → b.over = true
  bad : a.bad = true → b.bad = true
  voted : a.voted.size ≠ 0 → b.voted = a.voted
  fb : ∀ id, has a.fallbacks id = true → has b.fallbacks id = true
  sf : a.skipFallback = true → b.skipFallback = true

structure Inv (r0 : Block) (sn : Seen) (st : State) : Prop where
  ids : ∀ h ∈ sn.held, h.block.id.size ≠ 0 ∧ h.parent.id.size ≠ 0
  cids : ∀ c ∈ sn.certs, c.1 = 9 → c.2.2.size ≠ 0
  since : st.since = 0
  recs : ∀ r ∈ st.slots.toList, RecOk r0 sn st.acts.toList r
  final : ∀ b ∈ st.final.toList, isFinal sn b
  marks : ∀ v ∈ st.acts.toList, st.root < v.slot → Marks (st.about v.slot) v
  timers : ∀ t ∈ st.timers.toList, Deadline r0 sn t
  root : (⟨st.root, st.rootId⟩ : Block) = r0 ∨ isFinal sn ⟨st.root, st.rootId⟩

/-- From `a` to `b`: the invariant holds of `b`, and `b`'s acts are `a`'s and more, each meeting its guard. -/
def Good (r0 : Block) (sn : Seen) (c : Ctx) (a b : State) : Prop :=
  Inv r0 sn b ∧ ∃ l, b.acts.toList = a.acts.toList ++ l ∧ NewOk r0 sn c a.acts.toList l

/-- Acts that grow from `A` to `B`, with no new vote to notarize in a slot already voted in. -/
def Grows (A B : List Act) : Prop :=
  (∀ v ∈ A, v ∈ B) ∧ ∀ v ∈ B, v.kind = 1 → v ∉ A → ¬ Voted v.slot A

section
variable {r0 : Block} {sn : Seen} {c : Ctx}

theorem good_refl {a : State} (h : Inv r0 sn a) : Good r0 sn c a a := ⟨h, [], by simp, NewOk.nil⟩

theorem good_trans {a b d : State} (h1 : Good r0 sn c a b) (h2 : Good r0 sn c b d) : Good r0 sn c a d := by
  obtain ⟨_, l1, e1, n1⟩ := h1
  obtain ⟨hc, l2, e2, n2⟩ := h2
  refine ⟨hc, l1 ++ l2, by rw [e2, e1, List.append_assoc], NewOk.trans n1 ?_⟩
  rw [← e1]; exact n2

theorem grows_refl (A : List Act) : Grows A A := ⟨fun _ h => h, fun _ h _ hn => absurd h hn⟩

theorem voted_mono {s : UInt64} {A B : List Act} (h : Voted s A) (hs : ∀ v ∈ A, v ∈ B) : Voted s B := by
  obtain ⟨v, hv, he, hk⟩ := h; exact ⟨v, hs v hv, he, hk⟩

theorem grows_trans {A B C : List Act} (h1 : Grows A B) (h2 : Grows B C) : Grows A C := by
  refine ⟨fun v hv => h2.1 v (h1.1 v hv), fun v hv hk hn => ?_⟩
  by_cases hb : v ∈ B
  · exact h1.2 v hb hk hn
  · exact fun hA => h2.2 v hv hk hb (voted_mono hA h1.1)

theorem grows_push (A : List Act) (a : Act) (h : a.kind = 1 → ¬ Voted a.slot A) : Grows A (A ++ [a]) := by
  refine ⟨fun v hv => by simp [hv], fun v hv hk hn => ?_⟩
  simp only [List.mem_append, List.mem_singleton] at hv
  rcases hv with hv | rfl
  · exact absurd hv hn
  · exact h hk

theorem newOk_grows {base l : List Act} (h : NewOk r0 sn c base l) : Grows base (base ++ l) := by
  induction h with
  | nil => simpa using grows_refl base
  | push l a _ ha ih =>
    have := grows_trans ih (grows_push (base ++ l) a (fun hk => (ha.notar hk).1))
    simpa [List.append_assoc] using this

theorem good_grows {a b : State} (g : Good r0 sn c a b) : Grows a.acts.toList b.acts.toList := by
  obtain ⟨_, l, e, n⟩ := g
  rw [e]; exact newOk_grows n

theorem safeNotar_grow {A B : List Act} {b : Block} (h : SafeNotar sn A b) (g : Grows A B) : SafeNotar sn B b := by
  obtain ⟨hr, hv, hn⟩ := h
  refine ⟨hr, voted_mono hv g.1, fun hB => ?_⟩
  by_cases hA : (⟨1, b.slot, b.id⟩ : Act) ∈ A
  · exact hn hA
  · exact g.2 _ hB rfl hA hv

theorem safeSkip_grow {A B : List Act} {s : UInt64} (h : SafeSkip sn A s) (g : Grows A B) : SafeSkip sn B s := by
  obtain ⟨hr, id, hv⟩ := h
  exact ⟨hr, id, g.1 _ hv⟩

theorem why_grow {A B : List Act} {w : UInt64} (h : Why r0 sn c A w) (g : Grows A B) : Why r0 sn c B w := by
  rcases h with h | ⟨s, hs, ⟨b, hb, hn⟩ | hk⟩
  · exact Or.inl h
  · exact Or.inr ⟨s, hs, Or.inl ⟨b, hb, safeNotar_grow hn g⟩⟩
  · exact Or.inr ⟨s, hs, Or.inr (safeSkip_grow hk g)⟩

theorem rec_grow {A B : List Act} {r : Slot} (h : RecOk r0 sn A r) (g : Grows A B) : RecOk r0 sn B r :=
  { h with
    voted := fun hv => g.1 _ (h.voted hv)
    skipped := fun hs => g.1 _ (h.skipped hs)
    safe := fun b hb => ⟨(h.safe b hb).1, safeNotar_grow (h.safe b hb).2 g⟩ }

/-! ## Small facts -/

theorem about_mem (st : State) (x : UInt64) : st.about x = blank x ∨ st.about x ∈ st.slots.toList := by
  rw [about_eq]
  cases h : st.slots.toList.find? (fun s => s.slot == x) with
  | none => left; rfl
  | some s => right; simpa using List.mem_of_find?_eq_some h

theorem rec_blank (acts : List Act) (x : UInt64) : RecOk r0 sn acts (blank x) where
  ready := by simp [blank]
  skipCert := by simp [blank]
  notarized := by simp [blank]
  finalCert := by simp [blank]
  held := by simp [blank]
  voted := by simp [blank]
  skipped := by simp [blank]
  certified := by simp [blank]
  safe := by simp [blank]

theorem Inv.about {st : State} (h : Inv r0 sn st) (x : UInt64) : RecOk r0 sn st.acts.toList (st.about x) := by
  rcases about_mem st x with e | e
  · rw [e]; exact rec_blank _ _
  · exact h.recs _ e

theorem Inv.unmarked {st : State} (h : Inv r0 sn st) {x : UInt64} (hx : st.root < x) {v : Act}
    (hv : v ∈ st.acts.toList) (he : v.slot = x) : Marks (st.about x) v := by
  have := h.marks v hv (he ▸ hx); rwa [he] at this

/-- A slot after the root whose record is not voted in has no vote to notarize or skip. -/
theorem Inv.not_voted {st : State} (h : Inv r0 sn st) {x : UInt64} (hx : st.root < x)
    (ha : (st.about x).any = false) : ¬ Voted x st.acts.toList := by
  intro ⟨v, hv, he, hk⟩
  have := (h.unmarked hx hv he).any hk
  rw [ha] at this; simp at this

/-- A slot voted in has a vote to notarize or skip. -/
theorem Inv.voted_of {st : State} (h : Inv r0 sn st) (x : UInt64) (ha : (st.about x).any = true) :
    Voted x st.acts.toList := by
  have hr := h.about x
  unfold Slot.any at ha
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at ha
  rcases ha with hv | hs
  · have := hr.voted hv
    rw [about_slot] at this
    exact ⟨_, this, rfl, Or.inl rfl⟩
  · have := hr.skipped hs
    rw [about_slot] at this
    exact ⟨_, this, rfl, Or.inr rfl⟩

theorem same_eq {a b : Block} (h : a.same b = true) : a = b := by
  unfold Block.same at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  cases a; cases b; simp_all

theorem among_eq (bs : Array Block) (b : Block) : among bs b = bs.toList.any (fun x => x.same b) := by
  unfold among
  rw [← Array.forIn_toList]
  induction bs.toList with
  | nil => simp
  | cons x rest ih =>
    by_cases hx : x.same b = true
    · simp [hx]
    · have hb : x.same b = false := by simpa using hx
      simp [hb] at ih ⊢
      exact ih

theorem among_mem (bs : Array Block) (b : Block) (h : among bs b = true) : ∃ x ∈ bs.toList, x = b := by
  rw [among_eq, List.any_eq_true] at h
  obtain ⟨x, hx, hs⟩ := h
  exact ⟨x, hx, same_eq hs⟩

theorem has_eq (ids : Array ByteArray) (id : ByteArray) : has ids id = ids.toList.any (fun x => x == id) := by
  unfold has
  rw [← Array.forIn_toList]
  induction ids.toList with
  | nil => simp
  | cons x rest ih =>
    by_cases hx : x = id
    · subst hx; simp
    · have hb : (x == id) = false := by
        cases e : (x == id)
        · rfl
        · exact absurd (beq_iff_eq.mp e) hx
      rw [List.any_cons, hb, Bool.false_or]
      simpa [hx] using ih

theorem has_push_self (ids : Array ByteArray) (id : ByteArray) : has (ids.push id) id = true := by
  rw [has_eq]; simp

theorem has_push_of (ids : Array ByteArray) (id x : ByteArray) (h : has ids id = true) : has (ids.push x) id = true := by
  rw [has_eq] at h ⊢
  simp only [Array.toList_push, List.any_append, Bool.or_eq_true]
  exact Or.inl h

theorem u64_succ (s : UInt64) (h : s + 1 ≠ 0) : (s + 1).toNat = s.toNat + 1 := by
  have hs := s.toNat_lt
  have hne : s.toNat + 1 ≠ 18446744073709551616 := by
    intro he; apply h; apply UInt64.toNat_inj.mp; rw [UInt64.toNat_add]; simp [he]
  rw [UInt64.toNat_add]; simp; omega

theorem lt_succ (s : UInt64) (h : s + 1 ≠ 0) : s < s + 1 := by
  rw [UInt64.lt_iff_toNat_lt, u64_succ s h]; omega

theorem le_of_lt_succ (s x : UInt64) (h : s + 1 ≠ 0) (hx : x < s + 1) : x ≤ s := by
  rw [UInt64.lt_iff_toNat_lt, u64_succ s h] at hx
  rw [UInt64.le_iff_toNat_le]; omega

theorem readyAt_step {s : UInt64} {p : Block} (h : ReadyAt r0 sn s p) (hs : isSkipped sn s) (hn : s + 1 ≠ 0) :
    ReadyAt r0 sn (s + 1) p := by
  rcases h with ⟨hc, hlt, hx⟩ | ⟨b, hf, hh, hle, hx⟩
  · refine Or.inl ⟨hc, UInt64.lt_trans hlt (lt_succ s hn), fun x h1 h2 => ?_⟩
    rcases UInt64.lt_or_eq_of_le (le_of_lt_succ s x hn h2) with h3 | h3
    · exact hx x h1 h3
    · rw [h3]; exact hs
  · refine Or.inr ⟨b, hf, hh, UInt64.le_trans hle (UInt64.le_of_lt (lt_succ s hn)), fun x h1 h2 => ?_⟩
    rcases UInt64.lt_or_eq_of_le (le_of_lt_succ s x hn h2) with h3 | h3
    · exact hx x h1 h3
    · rw [h3]; exact hs

/-- A slot `k` after `s` and within its window is in the same window. -/
theorem first_shift (s k : UInt64) (hk : k.toNat + s.toNat % 4 ≤ 3) : first (s + k) = first s ∧ s ≤ s + k := by
  have hs := s.toNat_lt
  have hno : s.toNat + k.toNat < 18446744073709551616 := by omega
  have hadd : (s + k).toNat = s.toNat + k.toNat := by rw [UInt64.toNat_add]; omega
  constructor
  · apply UInt64.toNat_inj.mp
    unfold first
    have h1 : (s % 4).toNat ≤ s.toNat := by simp [UInt64.toNat_mod]; omega
    have h2 : ((s + k) % 4).toNat ≤ (s + k).toNat := by simp [UInt64.toNat_mod]; omega
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h2), UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)]
    simp [UInt64.toNat_mod, hadd]
    omega
  · rw [UInt64.le_iff_toNat_le, hadd]; omega

theorem first_mod (s : UInt64) : (first s).toNat % 4 = 0 ∧ first (first s) = first s := by
  have h1 : (s % 4).toNat ≤ s.toNat := by simp [UInt64.toNat_mod]; omega
  have e : (first s).toNat = s.toNat - s.toNat % 4 := by
    unfold first; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)]; simp [UInt64.toNat_mod]
  have m : (first s).toNat % 4 = 0 := by rw [e]; omega
  refine ⟨m, ?_⟩
  apply UInt64.toNat_inj.mp
  have h2 : ((first s) % 4).toNat ≤ (first s).toNat := by simp [UInt64.toNat_mod]; omega
  show (first s - first s % 4).toNat = _
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h2)]
  simp [UInt64.toNat_mod, m]

theorem window_first (s k : UInt64) (hk : k.toNat ≤ 3) : first (first s + k) = first s := by
  obtain ⟨m, f⟩ := first_mod s
  rw [(first_shift (first s) k (by omega)).1, f]

/-! ## Frames -/

theorem put_since (st : State) (r : Slot) : (st.put r).since = st.since := by
  unfold State.put; simp only [Id.run]
  generalize forIn (m := Id) st.slots _ _ = res
  rcases res with ⟨a, b⟩
  cases b <;> rfl

theorem put_acts (st : State) (r : Slot) : (st.put r).acts = st.acts := by
  unfold State.put; simp only [Id.run]
  generalize forIn (m := Id) st.slots _ _ = res
  rcases res with ⟨a, b⟩
  cases b <;> rfl

theorem put_final (st : State) (r : Slot) : (st.put r).final = st.final := by
  unfold State.put; simp only [Id.run]
  generalize forIn (m := Id) st.slots _ _ = res
  rcases res with ⟨a, b⟩
  cases b <;> rfl

theorem put_rootId (st : State) (r : Slot) : (st.put r).rootId = st.rootId := by
  unfold State.put; simp only [Id.run]
  generalize forIn (m := Id) st.slots _ _ = res
  rcases res with ⟨a, b⟩
  cases b <;> rfl

theorem mem_putList (r : Slot) (l : List Slot) (y : Slot) (hy : y ∈ putList r l) : y = r ∨ y ∈ l := by
  induction l with
  | nil => simp [putList] at hy; left; exact hy
  | cons s rest ih =>
    unfold putList at hy
    split at hy
    · rcases List.mem_cons.mp hy with h | h
      · left; exact h
      · right; exact (List.mem_filter.mp h).1
    · rcases List.mem_cons.mp hy with h | h
      · right; rw [h]; simp
      · rcases ih h with h' | h'
        · left; exact h'
        · right; exact List.mem_cons_of_mem _ h'

theorem mem_put (st : State) (r y : Slot) (hy : y ∈ (st.put r).slots.toList) : y = r ∨ y ∈ st.slots.toList := by
  rw [put_slots] at hy; exact mem_putList r _ y hy

theorem does_push (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) (h : st.since = 0) :
    st.does k s id = { st with acts := st.acts.push ⟨k, s, id⟩ } := by
  unfold State.does
  have : ¬ s < st.since := by rw [h, UInt64.lt_iff_toNat_lt]; simp
  simp [this]

theorem about_of_slots {a b : State} (h : b.slots = a.slots) (x : UInt64) : b.about x = a.about x := by
  rw [about_eq, about_eq, h]

theorem good_frame (st st' : State) (h : Inv r0 sn st) (hs : st'.since = st.since) (hsl : st'.slots = st.slots)
    (hf : st'.final = st.final) (ha : st'.acts = st.acts) (hr : st'.root = st.root) (hid : st'.rootId = st.rootId)
    (ht : ∀ t ∈ st'.timers.toList, Deadline r0 sn t) : Good r0 sn c st st' := by
  refine ⟨{ ids := h.ids, cids := h.cids, since := (by rw [hs]; exact h.since), recs := ?_, final := (by rw [hf]; exact h.final), marks := ?_, timers := ht, root := (by rw [hr, hid]; exact h.root) }, [], by rw [ha]; simp, NewOk.nil⟩
  · intro r hr; rw [ha]; rw [hsl] at hr; exact h.recs r hr
  · intro v hv hlt
    rw [hr] at hlt; rw [about_of_slots hsl]; rw [ha] at hv
    exact h.marks v hv hlt

/-! ## The steps every rule is made of -/

theorem mono_at (st : State) (x : UInt64) (r : Slot) (hs : r.slot = x) (h : Mono (st.about x) r) :
    Mono (st.about r.slot) r := by
  rw [hs]; exact h

/-- A record put in that changes no vote. -/
theorem mono_same {a b : Slot} (h1 : b.voted = a.voted) (h2 : b.skipped = a.skipped) (h3 : b.over = a.over)
    (h4 : b.fallbacks = a.fallbacks) (h5 : b.skipFallback = a.skipFallback) : Mono a b where
  any := by unfold Slot.any; rw [h1, h2]; exact id
  over := by rw [h3]; exact id
  bad := by unfold Slot.bad; rw [h2, h4, h5]; exact id
  voted := fun _ => h1
  fb := fun _ h => by rw [h4]; exact h
  sf := by rw [h5]; exact id

theorem marks_mono {a b : Slot} {v : Act} (hm : Mono a b) (h : Marks a v) : Marks b v where
  any := fun k => hm.any (h.any k)
  over := fun k => hm.over (h.over k)
  bad := fun k => hm.bad (h.bad k)
  voted := fun k => by
    obtain ⟨e, hs⟩ := h.voted k
    exact ⟨by rw [hm.voted (by rw [e]; exact hs), e], hs⟩
  fb := fun k => hm.fb _ (h.fb k)
  sf := fun k => hm.sf (h.sf k)

theorem marks_other {k : UInt8} (r : Slot) (s : UInt64) (id : ByteArray)
    (h : k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 4 ∧ k ≠ 5) : Marks r ⟨k, s, id⟩ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun e => ?_, fun e => absurd e h2, fun e => ?_, fun e => absurd e h1, fun e => absurd e h4,
    fun e => absurd e h5⟩
  · rcases e with e | e
    · exact absurd e h1
    · exact absurd e h3
  · rcases e with e | e | e
    · exact absurd e h3
    · exact absurd e h4
    · exact absurd e h5

theorem vote_other {k : UInt8} (before : List Act) (s : UInt64) (id : ByteArray)
    (h : k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 4 ∧ k ≠ 5) : VoteOk r0 sn c before ⟨k, s, id⟩ :=
  ⟨fun e => absurd e h.1, fun e => absurd e h.2.1, fun e => absurd e h.2.2.1, fun e => absurd e h.2.2.2.1,
    fun e => absurd e h.2.2.2.2⟩

theorem inv_put (st : State) (r : Slot) (h : Inv r0 sn st) (hr : RecOk r0 sn st.acts.toList r)
    (hmono : Mono (st.about r.slot) r) : Good r0 sn c st (st.put r) := by
  have hacts : (st.put r).acts = st.acts := put_acts st r
  refine ⟨{ ids := h.ids, cids := h.cids, since := (by rw [put_since]; exact h.since), recs := ?_, final := (by rw [put_final]; exact h.final), marks := ?_, timers := (by rw [put_timers]; exact h.timers), root := (by rw [put_root, put_rootId]; exact h.root) }, [], by rw [hacts]; simp, NewOk.nil⟩
  · intro y hy; rw [hacts]
    rcases mem_put st r y hy with rfl | hm
    · exact hr
    · exact h.recs _ hm
  · intro v hv hlt
    rw [put_root] at hlt; rw [hacts] at hv
    by_cases hxr : v.slot = r.slot
    · have := h.marks v hv hlt
      rw [hxr] at this ⊢
      rw [put_about_same]
      exact marks_mono hmono this
    · rw [put_about_other _ _ _ hxr]; exact h.marks v hv hlt

theorem inv_does (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) (h : Inv r0 sn st)
    (hj : VoteOk r0 sn c st.acts.toList ⟨k, s, id⟩)
    (hf : st.root < s → Marks (st.about s) ⟨k, s, id⟩) : Good r0 sn c st (st.does k s id) := by
  rw [does_push st k s id h.since]
  have g := grows_push st.acts.toList ⟨k, s, id⟩ (fun hk => (hj.notar hk).1)
  refine ⟨{ ids := h.ids, cids := h.cids, since := h.since, recs := ?_, final := h.final, marks := ?_, timers := h.timers, root := h.root },
    [⟨k, s, id⟩], by simp, NewOk.push [] _ NewOk.nil (by simpa using hj)⟩
  · intro r hr
    exact rec_grow (h.recs r hr) (by simpa using g)
  · intro v hv hlt
    change st.root < v.slot at hlt
    show Marks (st.about v.slot) v
    change v ∈ (st.acts.push ⟨k, s, id⟩).toList at hv
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact h.marks v hv hlt
    · exact hf hlt

/-- A record put in, and the vote it notes sent with it. -/
theorem inv_mark (st : State) (r : Slot) (a : Act) (h : Inv r0 sn st)
    (hr : RecOk r0 sn (st.acts.toList ++ [a]) r)
    (hmono : Mono (st.about r.slot) r)
    (hj : VoteOk r0 sn c st.acts.toList a)
    (hf : st.root < a.slot → a.slot = r.slot ∧ Marks r a) :
    Good r0 sn c st ((st.put r).does a.kind a.slot a.id) := by
  rw [does_push _ _ _ _ (by rw [put_since]; exact h.since)]
  have e : ((st.put r).acts.push ⟨a.kind, a.slot, a.id⟩).toList = st.acts.toList ++ [a] := by
    rw [Array.toList_push, put_acts]
  have g := grows_push st.acts.toList a (fun hk => (hj.notar hk).1)
  refine ⟨{ ids := h.ids, cids := h.cids, since := (by show (st.put r).since = 0; rw [put_since]; exact h.since), recs := ?_, final := (by show ∀ b ∈ (st.put r).final.toList, _; rw [put_final]; exact h.final), marks := ?_, timers := (by show ∀ t ∈ (st.put r).timers.toList, _; rw [put_timers]; exact h.timers), root := (by show (⟨(st.put r).root, (st.put r).rootId⟩ : Block) = r0 ∨ _; rw [put_root, put_rootId]; exact h.root) }, [a], e, NewOk.push [] _ NewOk.nil (by simpa using hj)⟩
  · intro y hy
    rw [e]
    rcases mem_put st r y hy with rfl | hm
    · exact hr
    · exact rec_grow (h.recs _ hm) g
  · intro v hv hlt
    change (st.put r).root < v.slot at hlt
    rw [put_root] at hlt
    show Marks ((st.put r).about v.slot) v
    change v ∈ ((st.put r).acts.push ⟨a.kind, a.slot, a.id⟩).toList at hv
    rw [e] at hv
    simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · by_cases hxr : v.slot = r.slot
      · have := h.marks v hv hlt
        rw [hxr] at this ⊢
        rw [put_about_same]
        exact marks_mono hmono this
      · rw [put_about_other _ _ _ hxr]; exact h.marks v hv hlt
    · obtain ⟨hs, hm⟩ := hf hlt
      rw [hs, put_about_same]; exact hm

theorem inv_wants (st : State) (b : Block) (h : Inv r0 sn st) : Good r0 sn c st (st.wants b) := by
  unfold State.wants; split
  · exact good_refl h
  · exact inv_does _ _ _ _ h (vote_other _ _ _ (by decide)) (fun _ => marks_other _ _ _ (by decide))

theorem inv_tryFinal (st : State) (b : Block) (h : Inv r0 sn st) (hlt : st.root < b.slot) :
    Good r0 sn c st (st.tryFinal b) := by
  unfold State.tryFinal; dsimp only; split
  · exact good_refl h
  · rename_i hc
    have h1 : among (st.about b.slot).notarized b = true := by
      cases e : among (st.about b.slot).notarized b
      · simp [e] at hc
      · rfl
    have h2 : (st.about b.slot).over = false := by
      cases e : (st.about b.slot).over
      · rfl
      · simp [e] at hc
    have h3 : (st.about b.slot).bad = false := by
      cases e : (st.about b.slot).bad
      · rfl
      · simp [e] at hc
    have h4 : (st.about b.slot).voted = b.id := by
      by_cases e : (st.about b.slot).voted = b.id
      · exact e
      · exact absurd (by simp [e]) hc
    refine inv_mark (c := c) st { st.about b.slot with over := true } ⟨2, b.slot, ByteArray.empty⟩ h
      { rec_grow (h.about b.slot) (grows_push _ _ (fun e => by simp at e)) with }
      (mono_at st b.slot _ (about_slot _ _)
        ⟨fun h => h, fun _ => rfl, fun h => h, fun _ => rfl, fun _ h => h, fun h => h⟩)
      ⟨fun e => by simp at e, fun _ => ?_, fun e => by simp at e, fun e => by simp at e, fun e => by simp at e⟩
      (fun _ => ⟨(about_slot st b.slot).symm, fun e => by rcases e with e | e <;> simp at e, fun _ => rfl,
        fun e => by rcases e with e | e | e <;> simp at e, fun e => by simp at e, fun e => by simp at e,
        fun e => by simp at e⟩)
    refine ⟨fun v hv he => ?_, ?_⟩
    · have m := h.unmarked hlt hv he
      refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
      · have := m.over k; rw [h2] at this; simp at this
      · have := m.bad (Or.inl k); rw [h3] at this; simp at this
      · have := m.bad (Or.inr (Or.inl k)); rw [h3] at this; simp at this
      · have := m.bad (Or.inr (Or.inr k)); rw [h3] at this; simp at this
    · obtain ⟨x, hx, rfl⟩ := among_mem _ _ h1
      have hr := h.about x.slot
      obtain ⟨_, h9⟩ := hr.notarized x hx
      have hne := h.cids _ h9 rfl
      have hv := hr.voted (by rw [h4]; exact hne)
      rw [about_slot, h4] at hv
      exact ⟨x.id, h9, hv⟩

theorem inv_skip (st : State) (x : UInt64) (h : Inv r0 sn st) (hw : Why r0 sn c st.acts.toList (first x)) :
    Good r0 sn c st (st.skip x) := by
  unfold State.skip; dsimp only; split
  · rename_i hc
    have hlt : st.root < x := by simp at hc; exact hc.1
    have hna : (st.about x).any = false := by simp at hc; simpa using hc.2
    refine inv_mark (c := c) st { st.about x with skipped := true } ⟨3, x, ByteArray.empty⟩ h
      { rec_grow (h.about x) (grows_push _ _ (fun e => by simp at e)) with
        skipped := fun _ => by
          show (⟨3, (st.about x).slot, ByteArray.empty⟩ : Act) ∈ _
          rw [about_slot]; simp }
      (mono_at st x _ (about_slot _ _)
        ⟨fun _ => by simp [Slot.any], fun h => h, fun _ => by simp [Slot.bad], fun _ => rfl, fun _ h => h, fun h => h⟩)
      ⟨fun e => by simp at e, fun e => by simp at e, fun _ => ⟨h.not_voted hlt hna, hw⟩,
        fun e => by simp at e, fun e => by simp at e⟩
      (fun _ => ⟨(about_slot st x).symm, fun _ => by simp [Slot.any], fun e => by simp at e,
        fun _ => by simp [Slot.bad], fun e => by simp at e, fun e => by simp at e, fun e => by simp at e⟩)
  · exact good_refl h

theorem inv_skipWindow (st : State) (s : UInt64) (h : Inv r0 sn st) (hw : Why r0 sn c st.acts.toList (first s)) :
    Good r0 sn c st (st.skipWindow s) := by
  unfold State.skipWindow
  have f0 : first (first s) = first s := (first_mod s).2
  have g1 := inv_skip st (first s) h (by rw [f0]; exact hw)
  have g2 := inv_skip _ (first s + 1) g1.1 (by rw [window_first s 1 (by decide)]; exact why_grow hw (good_grows g1))
  have g3 := inv_skip _ (first s + 2) g2.1 (by
    rw [window_first s 2 (by decide)]; exact why_grow hw (grows_trans (good_grows g1) (good_grows g2)))
  have g4 := inv_skip _ (first s + 3) g3.1 (by
    rw [window_first s 3 (by decide)]
    exact why_grow hw (grows_trans (grows_trans (good_grows g1) (good_grows g2)) (good_grows g3)))
  exact good_trans g1 (good_trans g2 (good_trans g3 g4))

theorem inv_notarFallback (st : State) (b : Block) (h : Inv r0 sn st) (hs : SafeNotar sn st.acts.toList b)
    (hp : ¬ opens b.slot → ∃ p, (⟨b, p⟩ : Held) ∈ sn.held ∧ ParentOk r0 sn p) :
    Good r0 sn c st (st.notarFallback b) := by
  unfold State.notarFallback
  split
  · exact good_refl h
  rename_i hroot
  dsimp only
  have g1 := inv_skipWindow (c := c) st b.slot h (Or.inr ⟨b.slot, rfl, Or.inl ⟨b, rfl, hs⟩⟩)
  have hs1 := safeNotar_grow hs (good_grows g1)
  have hlt : (st.skipWindow b.slot).root < b.slot := by rw [skipWindow_root]; exact UInt64.not_le.mp hroot
  generalize st.skipWindow b.slot = s1 at g1 hs1 hlt ⊢
  refine good_trans g1 ?_
  split
  · exact good_refl g1.1
  · rename_i hn
    have hov : (s1.about b.slot).over = false := by
      cases e : (s1.about b.slot).over
      · rfl
      · simp [e] at hn
    have hhas : has (s1.about b.slot).fallbacks b.id = false := by
      cases e : has (s1.about b.slot).fallbacks b.id
      · rfl
      · simp [e] at hn
    refine inv_mark (c := c) s1 { s1.about b.slot with fallbacks := (s1.about b.slot).fallbacks.push b.id }
      ⟨4, b.slot, b.id⟩ g1.1
      { rec_grow (g1.1.about b.slot) (grows_push _ _ (fun e => by simp at e)) with }
      (mono_at s1 b.slot _ (about_slot _ _)
        ⟨fun h => h, fun h => h, fun _ => by simp [Slot.bad], fun _ => rfl, fun _ h => has_push_of _ _ _ h, fun h => h⟩)
      ⟨fun e => by simp at e, fun e => by simp at e, fun e => by simp at e, fun _ => ?_, fun e => by simp at e⟩
      (fun _ => ⟨(about_slot s1 b.slot).symm, fun e => by rcases e with e | e <;> simp at e, fun e => by simp at e,
        fun _ => by simp [Slot.bad], fun e => by simp at e, fun _ => has_push_self _ _, fun e => by simp at e⟩)
    refine ⟨fun v hv he => ⟨fun k => ?_, fun ⟨k, ki⟩ => ?_⟩, hs1, hp⟩
    · have := (g1.1.unmarked hlt hv he).over k; rw [hov] at this; simp at this
    · have := (g1.1.unmarked hlt hv he).fb k; rw [ki, hhas] at this; simp at this

theorem inv_skipFallbackVote (st : State) (s : UInt64) (h : Inv r0 sn st) (hs : SafeSkip sn st.acts.toList s) :
    Good r0 sn c st (st.skipFallbackVote s) := by
  unfold State.skipFallbackVote; dsimp only
  have g1 := inv_skipWindow (c := c) st s h (Or.inr ⟨s, rfl, Or.inr hs⟩)
  have hs1 := safeSkip_grow hs (good_grows g1)
  generalize st.skipWindow s = s1 at g1 hs1 ⊢
  refine good_trans g1 ?_
  split
  · exact good_refl g1.1
  · rename_i hn
    have hlt : s1.root < s := by
      cases e : decide (s ≤ s1.root)
      · simpa using e
      · simp at e; simp [e] at hn
    have hov : (s1.about s).over = false := by
      cases e : (s1.about s).over
      · rfl
      · simp [e] at hn
    have hsf : (s1.about s).skipFallback = false := by
      cases e : (s1.about s).skipFallback
      · rfl
      · simp [e] at hn
    refine inv_mark (c := c) s1 { s1.about s with skipFallback := true } ⟨5, s, ByteArray.empty⟩ g1.1
      { rec_grow (g1.1.about s) (grows_push _ _ (fun e => by simp at e)) with }
      (mono_at s1 s _ (about_slot _ _)
        ⟨fun h => h, fun h => h, fun _ => by simp [Slot.bad], fun _ => rfl, fun _ h => h, fun _ => rfl⟩)
      ⟨fun e => by simp at e, fun e => by simp at e, fun e => by simp at e, fun e => by simp at e, fun _ => ?_⟩
      (fun _ => ⟨(about_slot s1 s).symm, fun e => by rcases e with e | e <;> simp at e, fun e => by simp at e,
        fun _ => by simp [Slot.bad], fun e => by simp at e, fun e => by simp at e, fun _ => rfl⟩)
    refine ⟨fun v hv he => ⟨fun k => ?_, fun k => ?_⟩, hs1⟩
    · have := (g1.1.unmarked hlt hv he).over k; rw [hov] at this; simp at this
    · have := (g1.1.unmarked hlt hv he).sf k; rw [hsf] at this; simp at this

/-- A loop each of whose steps keeps `P` of the elements it runs over keeps `P`. -/
theorem forIn_mem {α β : Type} (P : β → Prop) (l : List α) (init : β) (f : α → β → Id (ForInStep β))
    (hf : ∀ a ∈ l, ∀ b, P b → P (f a b).value) (h0 : P init) : P (forIn (m := Id) l init f) := by
  induction l generalizing init with
  | nil => exact h0
  | cons a rest ih =>
    rw [List.forIn_cons]
    have h1 := hf a (by simp) init h0
    generalize f a init = s at h1
    cases s with
    | done c => exact h1
    | yield c => exact ih c (fun x hx => hf x (by simp [hx])) h1

theorem parentOk_of (st : State) (h : Inv r0 sn st) (q : Block) (hq : st.certifiedParent q = true) : ParentOk r0 sn q := by
  unfold State.certifiedParent at hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hq
  rcases hq with ⟨h1, h2⟩ | hc
  · have e : q = ⟨st.root, st.rootId⟩ := by cases q; simp_all
    rcases h.root with hr | hr
    · exact Or.inr (Or.inr (e.trans hr))
    · exact Or.inr (Or.inl (e ▸ hr))
  · obtain ⟨x, hx, rfl⟩ := among_mem _ _ hc
    exact Or.inl ((h.about x.slot).certified x hx)

theorem opens_of {s : UInt64} (h : (s % 4 == 0 || s == 1) = true) : opens s := by
  simpa [opens] using h

theorem inv_trySafe (st0 : State) (h : Inv r0 sn st0) : Good r0 sn c st0 st0.trySafe := by
  unfold State.trySafe
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s => Good r0 sn c st0 s) _ _ _ ?_ (good_refl h)
  intro r hr s hs
  show Good r0 sn c st0 (forIn (m := Id) r.safe s _)
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s => Good r0 sn c st0 s) _ _ _ ?_ hs
  intro b hb s hs
  have hrec := h.recs r hr
  have hsafe0 := (hrec.safe b hb).2
  split
  · rename_i hop
    exact good_trans hs (inv_notarFallback _ _ hs.1 (safeNotar_grow hsafe0 (good_grows hs))
      (fun hn => absurd (opens_of hop) hn))
  split
  · rw [← Array.forIn_toList]
    have inner := forIn_mem (fun p : State × Bool => Good r0 sn c st0 p.1) r.held.toList (s, false)
      (fun h p => if h.block.same b = true then
          if p.fst.certifiedParent h.parent = true then pure (ForInStep.yield (p.fst.notarFallback b, true))
          else pure (ForInStep.yield (p.fst, true))
        else pure (ForInStep.yield (p.fst, p.snd)))
      (by
        intro hh hm p hp
        split
        · rename_i hsame
          split
          · rename_i hcp
            have e := same_eq hsame
            have hheld : (⟨b, hh.parent⟩ : Held) ∈ sn.held := by rw [← e]; exact hrec.held hh hm
            exact good_trans hp (inv_notarFallback _ _ hp.1 (safeNotar_grow hsafe0 (good_grows hp))
              (fun _ => ⟨hh.parent, hheld, parentOk_of _ hp.1 _ hcp⟩))
          · exact hp
        · exact hp) hs
    generalize forIn (m := Id) r.held.toList (s, false) _ = res at inner ⊢
    show Good r0 sn c st0 (if (!res.snd) = true then pure (ForInStep.yield (res.fst.wants b)) else pure (ForInStep.yield res.fst) : Id _).value
    split
    · exact good_trans inner (inv_wants _ _ inner.1)
    · exact inner
  · exact hs

/-! ## The vote to notarize -/

theorem inv_tryNotarize (st : State) (b p : Block) (h : Inv r0 sn st) (hb : (⟨b, p⟩ : Held) ∈ sn.held) :
    Good r0 sn c st (st.tryNotarize b p).1 := by
  unfold State.tryNotarize
  simp only [Id.run]
  split
  · exact good_refl h
  · rename_i hn
    have hna : (st.about b.slot).any = false := by simp at hn; simpa using hn.1
    have hroot : st.root < b.slot := by simp at hn; exact hn.2
    have hids := h.ids _ hb
    have hv0 : (st.about b.slot).voted.size = 0 := by
      unfold Slot.any at hna; simp at hna; rw [hna.1]; rfl
    have key : ((opens b.slot ∧ ReadyAt r0 sn b.slot p) ∨
        (¬ opens b.slot ∧ p.slot + 1 = b.slot ∧ (⟨1, p.slot, p.id⟩ : Act) ∈ st.acts.toList)) →
        Good r0 sn c st (((st.put { st.about b.slot with voted := b.id }).does 1 b.slot b.id).tryFinal b) := by
      intro hpar
      have hr := h.about b.slot
      have g1 := inv_mark (c := c) st { st.about b.slot with voted := b.id } ⟨1, b.slot, b.id⟩ h
        { rec_grow hr (grows_push st.acts.toList ⟨1, b.slot, b.id⟩ (fun _ => h.not_voted hroot hna)) with
          voted := fun _ => by
            show (⟨1, (st.about b.slot).slot, b.id⟩ : Act) ∈ _
            rw [about_slot]; simp }
        (mono_at st b.slot _ (about_slot _ _)
          ⟨fun hc => by rw [hna] at hc; simp at hc, fun h => h, fun h => h,
            fun hv => absurd hv0 hv, fun _ h => h, fun h => h⟩)
        ⟨fun _ => ⟨h.not_voted hroot hna, p, hb, hpar⟩, fun e => by simp at e, fun e => by simp at e,
          fun e => by simp at e, fun e => by simp at e⟩
        (fun _ => ⟨(about_slot st b.slot).symm, fun _ => by simp [Slot.any, hids.1],
          fun e => by simp at e, fun e => by rcases e with e | e | e <;> simp at e, fun _ => ⟨rfl, hids.1⟩,
          fun e => by simp at e, fun e => by simp at e⟩)
      exact good_trans g1 (inv_tryFinal _ _ g1.1 (by rw [does_root, put_root]; exact hroot))
    split
    · rename_i hfirst
      split
      · exact good_refl h
      · rename_i hamong
        apply key
        left
        refine ⟨by simpa [opens] using hfirst, ?_⟩
        have hm : among (st.about b.slot).ready p = true := by simpa using hamong
        obtain ⟨x, hx, rfl⟩ := among_mem _ _ hm
        have := (h.about b.slot).ready x hx
        rwa [about_slot] at this
    · rename_i hfirst
      split
      · exact good_refl h
      · rename_i hpar
        apply key
        right
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hpar
        refine ⟨by simpa [opens] using hfirst, hpar.1, ?_⟩
        have hv := (h.about p.slot).voted
        rw [about_slot, hpar.2] at hv
        exact hv hids.2

theorem inv_tryWaiting (st0 : State) (h : Inv r0 sn st0) : Good r0 sn c st0 st0.tryWaiting := by
  unfold State.tryWaiting
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s => Good r0 sn c st0 s) _ _ _ ?_ (good_refl h)
  intro r hr s hs
  show Good r0 sn c st0 (forIn (m := Id) r.held s _)
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s => Good r0 sn c st0 s) _ _ _ ?_ hs
  intro hh hm s hs
  exact good_trans hs (inv_tryNotarize _ _ _ hs.1 ((h.recs r hr).held hh hm))

/-! ## Readiness and deadlines -/

theorem arm_mem (ts : Array Timer) (slot start T : UInt64) (t : Timer) (ht : t ∈ (arm ts slot start T).toList) :
    t ∈ ts.toList ∨ (t.ready = slot ∧ first t.slot = first slot ∧ slot ≤ t.slot) := by
  have hm : slot.toNat % 4 < 4 := Nat.mod_lt _ (by decide)
  have k1 : slot % 4 ≤ 2 → first (slot + 1) = first slot ∧ slot ≤ slot + 1 := fun h =>
    first_shift slot 1 (by rw [UInt64.le_iff_toNat_le] at h; simp [UInt64.toNat_mod] at h; simp; omega)
  have k2 : slot % 4 ≤ 1 → first (slot + 2) = first slot ∧ slot ≤ slot + 2 := fun h =>
    first_shift slot 2 (by rw [UInt64.le_iff_toNat_le] at h; simp [UInt64.toNat_mod] at h; simp; omega)
  have k3 : slot % 4 = 0 → first (slot + 3) = first slot ∧ slot ≤ slot + 3 := fun h =>
    first_shift slot 3 (by
      have := congrArg UInt64.toNat h; simp [UInt64.toNat_mod] at this; simp; omega)
  have step : ∀ (q : Prop) [Decidable q] (a : Array Timer) (x : Timer),
      t ∈ (if q then a.push x else a).toList → t ∈ a.toList ∨ (q ∧ t = x) := by
    intro q _ a x hm
    split at hm
    · rename_i hq
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact Or.inl hm
      · exact Or.inr ⟨hq, hm⟩
    · exact Or.inl hm
  unfold arm at ht
  dsimp only at ht
  rcases step _ _ _ ht with ht | ⟨c3, rfl⟩
  · rcases step _ _ _ ht with ht | ⟨c2, rfl⟩
    · rcases step _ _ _ ht with ht | ⟨c1, rfl⟩
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · exact Or.inl ht
        · exact Or.inr ⟨rfl, rfl, UInt64.le_refl _⟩
      · exact Or.inr ⟨rfl, k1 c1⟩
    · exact Or.inr ⟨rfl, k2 c2⟩
  · exact Or.inr ⟨rfl, k3 (by simpa using c3)⟩

theorem inv_startTimers (st : State) (slot now : UInt64) (h : Inv r0 sn st) (hp : ∃ p, ReadyAt r0 sn slot p)
    (ho : Origin r0 sn slot) : Good r0 sn c st (st.startTimers slot now) := by
  rw [startTimers_eq]; split
  · exact good_refl h
  · refine good_frame _ _ h rfl rfl rfl rfl rfl rfl (fun t ht => ?_)
    rcases arm_mem _ _ _ _ t ht with ht | ⟨hr, hf, hle⟩
    · exact h.timers t ht
    · exact ⟨by rw [hr]; exact hp, by rw [hr]; exact hf, by rw [hr]; exact hle, by rw [hr]; exact ho⟩

theorem inv_parentReady (st : State) (slot : UInt64) (p : Block) (now : UInt64) (h : Inv r0 sn st)
    (hp : st.root < slot → ReadyAt r0 sn slot p) (ho : st.root < slot → Origin r0 sn slot) :
    Good r0 sn c st (st.parentReady slot p now) := by
  unfold State.parentReady
  split
  · exact good_refl h
  · rename_i hn
    have hlt : st.root < slot := UInt64.not_le.mp hn
    dsimp only
    have h1 : Good r0 sn c st (if among (st.about slot).ready p then st else st.put { st.about slot with ready := (st.about slot).ready.push p }) := by
      split
      · exact good_refl h
      · have hr := h.about slot
        refine inv_put _ _ h { hr with ready := fun q hq => ?_ }
          (mono_at st slot _ (about_slot _ _) (mono_same rfl rfl rfl rfl rfl))
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
        show ReadyAt r0 sn (st.about slot).slot q
        rw [about_slot]
        rcases hq with hq | rfl
        · have := hr.ready q hq; rwa [about_slot] at this
        · exact hp hlt
    have h2 := good_trans h1 (inv_tryWaiting _ h1.1)
    have h3 := good_trans h2 (inv_startTimers _ slot now h2.1 ⟨p, hp hlt⟩ (ho hlt))
    generalize ((if among (st.about slot).ready p then st else st.put { st.about slot with ready := (st.about slot).ready.push p }).tryWaiting).startTimers slot now = s at h3 ⊢
    exact good_trans h3 (good_frame _ _ h3.1 rfl rfl rfl rfl rfl rfl (fun t ht => h3.1.timers t ht))

/-! ## The root moves -/

def keepFinal (r : UInt64) (b : Block) (acc : Array Block) : Id (ForInStep (Array Block)) :=
  if b.slot > r then pure (ForInStep.yield (acc.push b)) else pure (ForInStep.yield acc)

theorem keep_final (r : UInt64) (l : List Block) (acc : Array Block) :
    (forIn (m := Id) l acc (keepFinal r)).toList = acc.toList ++ l.filter (fun b => decide (b.slot > r)) := by
  induction l generalizing acc with
  | nil => simp; rfl
  | cons b rest ih =>
    rw [List.forIn_cons]
    by_cases hb : b.slot > r
    · have : keepFinal r b acc = pure (ForInStep.yield (acc.push b)) := by simp [keepFinal, hb]
      rw [this]; show (forIn rest (acc.push b) (keepFinal r)).toList = _
      rw [ih]; simp [hb]
    · have : keepFinal r b acc = pure (ForInStep.yield acc) := by simp [keepFinal, hb]
      rw [this]; show (forIn rest acc (keepFinal r)).toList = _
      rw [ih]; simp [hb]

theorem best_loop_mem (st : State) (l : List Block) (init : Block) :
    forIn (m := Id) l init (bestStep st) = init ∨ forIn (m := Id) l init (bestStep st) ∈ l := by
  induction l generalizing init with
  | nil => left; rfl
  | cons b rest ih =>
    rw [List.forIn_cons]
    by_cases hc : (decide (b.slot > init.slot) && (st.about b.slot).any && (st.about b.slot).holds b) = true
    · have : bestStep st b init = pure (ForInStep.yield b) := by simp only [bestStep, hc, ite_true]
      rw [this]
      show forIn rest b (bestStep st) = init ∨ forIn rest b (bestStep st) ∈ b :: rest
      rcases ih b with e | e
      · right; rw [e]; simp
      · right; exact List.mem_cons_of_mem _ e
    · have : bestStep st b init = pure (ForInStep.yield init) := by simp only [bestStep, hc]; rfl
      rw [this]
      show forIn rest init (bestStep st) = init ∨ forIn rest init (bestStep st) ∈ b :: rest
      rcases ih init with e | e
      · left; exact e
      · right; exact List.mem_cons_of_mem _ e

theorem best_mem (st : State) (h : st.root < st.best.slot) : st.best ∈ st.final.toList := by
  have e : st.best = forIn (m := Id) st.final.toList ⟨st.root, ByteArray.empty⟩ (bestStep st) := by
    unfold State.best; simp only [Id.run]; rw [← Array.forIn_toList]; rfl
  rcases best_loop_mem st st.final.toList ⟨st.root, ByteArray.empty⟩ with e' | e'
  · rw [e, e'] at h; exact absurd h (UInt64.lt_irrefl _)
  · rw [e]; exact e'

theorem tryRoot_eq (st : State) (hb : ¬ st.best.slot ≤ st.root) :
    st.tryRoot = ({ st with root := st.best.slot, rootId := st.best.id, slots := forIn (m := Id) st.slots (Array.emptyWithCapacity st.slots.size) (keepStep st.best.slot), final := forIn (m := Id) st.final (Array.emptyWithCapacity 4) (keepFinal st.best.slot), timers := forIn (m := Id) st.timers (Array.emptyWithCapacity st.timers.size) (keepTimer st.best.slot) } : State).does
        20 st.best.slot st.best.id := by
  unfold State.tryRoot
  simp only [Id.run, hb, ite_false]
  rfl

theorem inv_tryRoot (st : State) (h : Inv r0 sn st) : Good r0 sn c st st.tryRoot := by
  by_cases hb : st.best.slot ≤ st.root
  · have : st.tryRoot = st := by
      unfold State.tryRoot; simp only [Id.run, hb, ite_true]; rfl
    rw [this]; exact good_refl h
  · rw [tryRoot_eq st hb]
    have hlt : st.root < st.best.slot := UInt64.not_le.mp hb
    have hbest := h.final _ (best_mem st hlt)
    have hs : (forIn (m := Id) st.slots (Array.emptyWithCapacity st.slots.size) (keepStep st.best.slot)).toList =
        st.slots.toList.filter (fun s => decide (s.slot ≥ st.best.slot)) := by
      rw [← Array.forIn_toList, keep_slots]; simp
    have hf : (forIn (m := Id) st.final (Array.emptyWithCapacity 4) (keepFinal st.best.slot)).toList =
        st.final.toList.filter (fun b => decide (b.slot > st.best.slot)) := by
      rw [← Array.forIn_toList, keep_final]; simp
    have ht : (forIn (m := Id) st.timers (Array.emptyWithCapacity st.timers.size) (keepTimer st.best.slot)).toList =
        st.timers.toList.filter (fun t => decide (t.slot > st.best.slot)) := by
      rw [← Array.forIn_toList, keep_timers]; simp
    generalize forIn (m := Id) st.slots (Array.emptyWithCapacity st.slots.size) (keepStep st.best.slot) = S at hs
    generalize forIn (m := Id) st.final (Array.emptyWithCapacity 4) (keepFinal st.best.slot) = F at hf
    generalize forIn (m := Id) st.timers (Array.emptyWithCapacity st.timers.size) (keepTimer st.best.slot) = T at ht
    have i1 : Inv r0 sn ({ st with root := st.best.slot, rootId := st.best.id, slots := S, final := F, timers := T } : State) := by
      refine { ids := h.ids, cids := h.cids, since := h.since, recs := ?_, final := ?_, marks := ?_, timers := ?_, root := Or.inr hbest }
      · intro r hr
        change r ∈ S.toList at hr
        rw [hs] at hr
        exact h.recs r (List.mem_filter.mp hr).1
      · intro b hb'
        change b ∈ F.toList at hb'
        rw [hf] at hb'
        exact h.final b (List.mem_filter.mp hb').1
      · intro v hv hx
        change st.best.slot < v.slot at hx
        have he : ({ st with root := st.best.slot, rootId := st.best.id, slots := S, final := F, timers := T } : State).about v.slot = st.about v.slot := by
          rw [about_eq, about_eq]
          show (S.toList.find? _).getD _ = _
          rw [hs, find_keep _ _ _ (UInt64.le_of_lt hx)]
        rw [he]
        exact h.marks v hv (UInt64.lt_trans hlt hx)
      · intro t ht'
        change t ∈ T.toList at ht'
        rw [ht] at ht'
        exact h.timers t (List.mem_filter.mp ht').1
    have g1 : Good r0 sn c st ({ st with root := st.best.slot, rootId := st.best.id, slots := S, final := F, timers := T } : State) :=
      ⟨i1, [], by simp, NewOk.nil⟩
    exact good_trans g1 (inv_does _ _ _ _ i1 (vote_other _ _ _ (by decide)) (fun _ => marks_other _ _ _ (by decide)))

/-! ## Finality -/

theorem final_of_among (st : State) (b : Block) (h : Inv r0 sn st) (hm : among st.final b = true) : isFinal sn b := by
  obtain ⟨x, hx, rfl⟩ := among_mem _ _ hm
  exact h.final x hx

theorem inv_armFinal (st0 : State) (b : Block) (now : UInt64) (h : Inv r0 sn st0) (hb : isFinal sn b) :
    Good r0 sn c st0 (st0.armFinal b now) := by
  unfold State.armFinal
  simp only [Id.run]
  split
  · rw [← Array.forIn_toList]
    refine forIn_mem (fun s => Good r0 sn c st0 s) _ _ _ ?_ (good_refl h)
    intro hh hm s hs
    split
    · rename_i hsame
      have e := same_eq hsame
      have hheld : (⟨b, hh.parent⟩ : Held) ∈ sn.held := by
        rw [← e]; exact (h.about b.slot).held hh hm
      exact good_trans hs (inv_parentReady _ _ _ _ hs.1 (fun _ => Or.inr
        ⟨b, hb, hheld, UInt64.le_refl _, fun x h1 h2 => absurd h2 (UInt64.not_lt.mpr h1)⟩)
        (fun _ => Or.inr (Or.inl ⟨b, _, hb, hheld, rfl⟩)))
    · exact hs
  · exact good_refl h

theorem inv_settle (st0 : State) (b : Block) (now : UInt64) (h : Inv r0 sn st0) : Good r0 sn c st0 (st0.settle b now) := by
  unfold State.settle
  dsimp only
  have g := inv_tryRoot (c := c) st0 h
  split
  · rename_i hm
    exact good_trans g (inv_armFinal _ _ _ g.1 (final_of_among _ _ g.1 hm))
  · exact g

theorem inv_pushFinal (st : State) (b : Block) (h : Inv r0 sn st) (hb : isFinal sn b) :
    Good r0 sn c st ({ st with final := st.final.push b } : State) := by
  refine ⟨{ ids := h.ids, cids := h.cids, since := h.since, recs := h.recs, final := ?_, marks := h.marks, timers := h.timers, root := h.root }, [], by simp, NewOk.nil⟩
  intro x hx
  change x ∈ (st.final.push b).toList at hx
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact h.final x hx
  · exact hb

theorem inv_finalized (st0 : State) (b : Block) (now : UInt64) (h : Inv r0 sn st0) (hb : isFinal sn b) :
    Good r0 sn c st0 (st0.finalized b now) := by
  unfold State.finalized
  dsimp only
  have h0 : Good r0 sn c st0 (if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0) := by
    split
    · exact good_frame _ _ h rfl rfl rfl rfl rfl rfl (fun t ht => h.timers t ht)
    · exact good_refl h
  generalize (if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0) = st at h0 ⊢
  split
  · exact h0
  · split
    · exact good_trans h0 (inv_settle _ _ _ h0.1)
    · have e1 := inv_pushFinal (c := c) st b h0.1 hb
      have e2 := inv_wants (c := c) _ b e1.1
      have e3 := inv_settle (c := c) _ b now e2.1
      exact good_trans h0 (good_trans (good_trans e1 e2) e3)

/-! ## Certificates -/

theorem inv_spread (st0 : State) (from_ : UInt64) (parents : Array Block) (now : UInt64) (h : Inv r0 sn st0)
    (hp : ∀ q ∈ parents.toList, ReadyAt r0 sn from_ q ∨ from_ = 0) : Good r0 sn c st0 (st0.spread from_ parents now) := by
  rw [spread_flat]
  refine (forIn_value (fun p : State × UInt64 => Good r0 sn c st0 p.1 ∧ ∀ q ∈ parents.toList, ReadyAt r0 sn p.2 q ∨ p.2 = 0)
    _ (st0, from_) _ ?_ ⟨good_refl h, hp⟩).1
  intro _ p hp
  dsimp only [spreadStep]
  rw [← Array.forIn_toList]
  have inner := forIn_mem (fun s => Good r0 sn c st0 s) parents.toList p.1
    (fun q s => if (!among (s.about p.2).ready q) = true then
        pure (ForInStep.yield (if (p.2 % 4 == 0) = true then s.parentReady p.2 q now
          else s.put { s.about p.2 with ready := (s.about p.2).ready.push q }))
      else pure (ForInStep.yield s))
    (by
      intro q hq s hs
      split
      · show Good r0 sn c st0 (if (p.2 % 4 == 0) = true then s.parentReady p.2 q now
          else s.put { s.about p.2 with ready := (s.about p.2).ready.push q })
        split
        · rename_i h4
          refine good_trans hs (inv_parentReady _ _ _ _ hs.1 (fun hlt => ?_) (fun _ => Or.inl (by simpa using h4)))
          rcases hp.2 q hq with hr | hz
          · exact hr
          · rw [hz] at hlt; exact absurd hlt (by simp [UInt64.lt_iff_toNat_lt])
        · rename_i h4
          have hr := hs.1.about p.2
          refine good_trans hs (inv_put _ _ hs.1 { hr with ready := fun x hx => ?_ }
            (mono_at s p.2 _ (about_slot _ _) (mono_same rfl rfl rfl rfl rfl)))
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          show ReadyAt r0 sn (s.about p.2).slot x
          rw [about_slot]
          rcases hx with hx | rfl
          · have := hr.ready x hx; rwa [about_slot] at this
          · rcases hp.2 x hq with hr' | hz
            · exact hr'
            · rw [hz] at h4; exact absurd rfl h4
      · exact hs) hp.1
  generalize forIn (m := Id) parents.toList p.1 _ = res at inner ⊢
  show (fun p : State × UInt64 => Good r0 sn c st0 p.1 ∧ ∀ q ∈ parents.toList, ReadyAt r0 sn p.2 q ∨ p.2 = 0)
    ((if (!(res.about p.2).skipCert) = true then pure (ForInStep.done (res, p.2)) else pure (ForInStep.yield (res, p.2 + 1)) : Id _).value)
  split
  · exact ⟨inner, hp.2⟩
  · rename_i hsc
    have hsk : (res.about p.2).skipCert = true := by simpa using hsc
    have hrec := (inner.1.about p.2).skipCert hsk
    rw [about_slot] at hrec
    refine ⟨inner, fun q hq => ?_⟩
    by_cases hz : p.2 + 1 = 0
    · right; exact hz
    · left
      rcases hp.2 q hq with hr | h0
      · exact readyAt_step hr hrec.1 hz
      · exact absurd h0 hrec.2

theorem inv_certifiedAbove (st : State) (b : Block) (now floor : UInt64) (h : Inv r0 sn st) (hb : isCertified sn b) :
    Good r0 sn c st (st.certifiedAbove b now floor) := by
  unfold State.certifiedAbove
  dsimp only
  split
  · exact good_refl h
  · have hr := h.about b.slot
    have hcx : ∀ x ∈ ((st.about b.slot).certified.push b).toList, isCertified sn x := by
      intro x hx
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hr.certified x hx
      · exact hb
    have g1 := inv_put (c := c) st { st.about b.slot with certified := (st.about b.slot).certified.push b } h
      { hr with certified := hcx }
      (mono_at st b.slot _ (about_slot _ _) (mono_same rfl rfl rfl rfl rfl))
    have g2 := inv_spread (c := c) _ (b.slot + 1) ((Array.emptyWithCapacity 1 : Array Block).push b) now g1.1 (by
      intro q hq
      simp at hq
      subst hq
      by_cases hz : q.slot + 1 = 0
      · right; exact hz
      · left; left
        exact ⟨Or.inl hb, lt_succ _ hz, fun x h1 h2 =>
          absurd h1 (UInt64.not_lt.mpr (le_of_lt_succ _ _ hz h2))⟩)
    have h1 := good_trans g1 g2
    generalize (st.put { st.about b.slot with certified := (st.about b.slot).certified.push b }).spread (b.slot + 1) ((Array.emptyWithCapacity 1 : Array Block).push b) now = s at h1 ⊢
    split
    · exact good_trans h1 (inv_trySafe _ h1.1)
    · exact h1

theorem inv_certifiedBlock (st : State) (b : Block) (now : UInt64) (h : Inv r0 sn st) (hb : isCertified sn b) :
    Good r0 sn c st (st.certifiedBlock b now) :=
  inv_certifiedAbove _ _ _ _ h hb

theorem inv_certificate (st0 : State) (kind : UInt8) (slot : UInt64) (id : ByteArray) (now : UInt64)
    (h : Inv r0 sn st0) (hc : (kind, slot, id) ∈ sn.certs) : Good r0 sn c st0 (st0.certificate kind slot id now) := by
  unfold State.certificate
  simp only [Id.run]
  have hr := h.about slot
  have q1 := hr.ready
  have q3 := hr.notarized
  have q4 := hr.finalCert
  rw [about_slot] at q1 q4
  split
  · exact good_refl h
  · rename_i hroot
    split
    · -- 10
      rename_i hk
      have hk : kind = 10 := by simpa using hk
      subst hk
      have hcert : isCertified sn ⟨slot, id⟩ := Or.inr (Or.inr hc)
      split
      · have g := inv_wants (c := c) st0 ⟨slot, id⟩ h
        exact good_trans g (inv_certifiedBlock _ _ _ g.1 hcert)
      · exact inv_certifiedBlock _ _ _ h hcert
    · split
      · -- 9
        rename_i _ hk
        have hk : kind = 9 := by simpa using hk
        subst hk
        split
        · exact good_refl h
        · have hnx : ∀ x ∈ ((st0.about slot).notarized.push ⟨slot, id⟩).toList,
              x.slot = (st0.about slot).slot ∧ (9, x.slot, x.id) ∈ sn.certs := by
            intro x hx
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
            rw [about_slot]
            rcases hx with hx | rfl
            · have := q3 x hx; rw [about_slot] at this; exact this
            · exact ⟨rfl, hc⟩
          have g1 := inv_put (c := c) st0 { st0.about slot with notarized := (st0.about slot).notarized.push ⟨slot, id⟩ } h
            { hr with notarized := hnx }
            (mono_at st0 slot _ (about_slot _ _) (mono_same rfl rfl rfl rfl rfl))
          have g2 := inv_tryFinal (c := c) _ ⟨slot, id⟩ g1.1 (by rw [put_root]; exact UInt64.not_le.mp hroot)
          have g3 := inv_wants (c := c) _ ⟨slot, id⟩ g2.1
          have g4 := inv_certifiedBlock (c := c) _ ⟨slot, id⟩ now g3.1 (Or.inr (Or.inl hc))
          have h1 := good_trans g1 (good_trans g2 (good_trans g3 g4))
          split
          · rename_i hfc
            exact good_trans h1 (inv_finalized _ _ _ h1.1 (Or.inr ⟨q4 hfc, hc⟩))
          · exact h1
      · split
        · -- 7
          rename_i _ _ hk
          have hk : kind = 7 := by simpa using hk
          subst hk
          split
          · exact good_refl h
          · rw [← Array.forIn_toList]
            have g0 := inv_put (c := c) st0 { st0.about slot with finalCert := true } h
              { hr with finalCert := fun _ => (by show ∃ i, (7, (st0.about slot).slot, i) ∈ sn.certs; rw [about_slot]; exact ⟨id, hc⟩) }
              (mono_at st0 slot _ (about_slot _ _) (mono_same rfl rfl rfl rfl rfl))
            refine forIn_mem (fun s => Good r0 sn c st0 s) _ _ _ ?_ g0
            intro x hx s hs
            obtain ⟨e, h9⟩ := q3 x hx
            rw [about_slot] at e
            exact good_trans hs (inv_finalized _ _ _ hs.1 (Or.inr ⟨⟨id, by rw [e]; exact hc⟩, h9⟩))
        · split
          · -- 8
            rename_i _ _ _ hk
            have hk : kind = 8 := by simpa using hk
            subst hk
            have g := inv_finalized (c := c) st0 ⟨slot, id⟩ now h (Or.inl hc)
            exact good_trans g (inv_certifiedAbove _ _ _ _ g.1 (Or.inl hc))
          · split
            · -- 11
              rename_i _ _ _ _ hk
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hk
              obtain ⟨⟨hk, _⟩, hgt⟩ := hk
              subst hk
              have hsk : isSkipped sn slot := ⟨id, hc⟩
              have hnz : slot ≠ 0 := by
                intro hz; rw [hz] at hgt; exact absurd hgt (by simp [UInt64.lt_iff_toNat_lt])
              have g1 := inv_put (c := c) st0 { st0.about slot with skipCert := true } h
                { hr with skipCert := fun _ => by show isSkipped sn (st0.about slot).slot ∧ (st0.about slot).slot ≠ 0; rw [about_slot]; exact ⟨hsk, hnz⟩ }
                (mono_at st0 slot _ (about_slot _ _) (mono_same rfl rfl rfl rfl rfl))
              refine good_trans g1 (inv_spread _ _ _ _ g1.1 (fun q hq => ?_))
              by_cases hz : slot + 1 = 0
              · right; exact hz
              · left; exact readyAt_step (q1 q hq) hsk hz
            · exact good_refl h

/-! ## The stake that voted in a slot -/

def cap (x total : UInt64) : UInt64 := if x > total then total else x

theorem cap_toNat (x total : UInt64) : (cap x total).toNat = min x.toNat total.toNat := by
  unfold cap; split <;> rename_i hc <;> simp [UInt64.lt_iff_toNat_lt] at hc <;> omega

/-- The body of `safeBlocks`'s loop. -/
def sbStep (r : Slot) (slot skip total : UInt64) (x : ByteArray × UInt64) (s : UInt64 × UInt64 × Array Block) :
    Id (ForInStep (UInt64 × UInt64 × Array Block)) :=
  if (r.voted != x.1 && (decide (5 * cap x.2 total ≥ 2 * total) || decide (5 * cap x.2 total ≥ total) &&
      decide (5 * cap (skip + cap x.2 total) total ≥ 3 * total)) && !among s.2.2 ⟨slot, x.1⟩) = true then
    pure (ForInStep.yield (cap (s.1 + cap x.2 total) total, if cap x.2 total > s.2.1 then cap x.2 total else s.2.1,
      s.2.2.push ⟨slot, x.1⟩))
  else
    pure (ForInStep.yield (cap (s.1 + cap x.2 total) total, if cap x.2 total > s.2.1 then cap x.2 total else s.2.1,
      s.2.2))

theorem safeBlocks_eq (r : Slot) (slot : UInt64) (notar : Array (ByteArray × UInt64)) (skip total : UInt64) :
    safeBlocks r slot notar skip total = forIn (m := Id) notar.toList ((0 : UInt64), (0 : UInt64), r.safe) (sbStep r slot skip total) := by
  unfold safeBlocks; simp only [Id.run]; rw [← Array.forIn_toList]; rfl

theorem mul_small (k x : UInt64) (n : Nat) (hk : k.toNat = n) (h : n * x.toNat < 18446744073709551616) :
    (k * x).toNat = n * x.toNat := by
  rw [UInt64.toNat_mul, hk]; exact Nat.mod_eq_of_lt h

theorem add_le (a b : UInt64) : (a + b).toNat ≤ a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_le _ _

theorem enough_of (skip total : UInt64) (x : ByteArray × UInt64) (hT : total.toNat < 1152921504606846976)
    (h : (decide (5 * cap x.2 total ≥ 2 * total) || decide (5 * cap x.2 total ≥ total) &&
      decide (5 * cap (skip + cap x.2 total) total ≥ 3 * total)) = true) : enough skip total x := by
  have hc := cap_toNat x.2 total
  have hc2 := cap_toNat (skip + cap x.2 total) total
  have m1 := mul_small 5 (cap x.2 total) 5 rfl (by rw [hc]; omega)
  have m2 := mul_small 5 (cap (skip + cap x.2 total) total) 5 rfl (by rw [hc2]; omega)
  have m3 := mul_small 2 total 2 rfl (by omega)
  have m4 := mul_small 3 total 3 rfl (by omega)
  have hadd := add_le skip (cap x.2 total)
  rw [hc] at hadd
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, m1, m2, m3, m4,
    hc, hc2] at h
  unfold enough capped
  omega

theorem fmax_le_sum (l : List Nat) (a : Nat) : l.foldl max a ≤ a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons y rest ih =>
    simp only [List.foldl_cons, List.sum_cons]
    have := ih (max a y); omega

theorem fmax_le (l : List Nat) (a T : Nat) (ha : a ≤ T) (hl : ∀ y ∈ l, y ≤ T) : l.foldl max a ≤ T := by
  induction l generalizing a with
  | nil => simpa using ha
  | cons y rest ih =>
    simp only [List.foldl_cons]
    exact ih (max a y) (by have := hl y (by simp); omega) (fun z hz => hl z (by simp [hz]))

theorem sb_loop (r : Slot) (slot skip total : UInt64) (hT : total.toNat < 1152921504606846976)
    (l : List (ByteArray × UInt64)) (acc : UInt64 × UInt64 × Array Block) (h1 : acc.1.toNat ≤ total.toNat) :
    (forIn (m := Id) l acc (sbStep r slot skip total)).1.toNat =
        min total.toNat (acc.1.toNat + (l.map (fun x => capped x.2 total)).sum) ∧
      (forIn (m := Id) l acc (sbStep r slot skip total)).2.1.toNat =
        (l.map (fun x => capped x.2 total)).foldl max acc.2.1.toNat ∧
      (∀ b ∈ (forIn (m := Id) l acc (sbStep r slot skip total)).2.2.toList, b ∈ acc.2.2.toList ∨
        ∃ x ∈ l, b = ⟨slot, x.1⟩ ∧ r.voted ≠ x.1 ∧ enough skip total x) := by
  induction l generalizing acc with
  | nil =>
    simp only [List.forIn_nil, List.map_nil, List.sum_nil, List.foldl_nil, Nat.add_zero]
    exact ⟨by show acc.1.toNat = _; omega, rfl, fun b hb => Or.inl hb⟩
  | cons x rest ih =>
    rw [List.forIn_cons]
    have hc := cap_toNat x.2 total
    have hsum : (cap (acc.1 + cap x.2 total) total).toNat = min total.toNat (acc.1.toNat + capped x.2 total) := by
      rw [cap_toNat, UInt64.toNat_add, hc]; unfold capped; omega
    have htop : (if cap x.2 total > acc.2.1 then cap x.2 total else acc.2.1).toNat = max acc.2.1.toNat (capped x.2 total) := by
      unfold capped; rw [← hc]
      split
      · rename_i hh; have := UInt64.lt_iff_toNat_lt.mp hh; omega
      · rename_i hh; have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hh); omega
    have hst : ∃ s2 : Array Block, sbStep r slot skip total x acc = pure (ForInStep.yield (cap (acc.1 + cap x.2 total) total,
        (if cap x.2 total > acc.2.1 then cap x.2 total else acc.2.1), s2)) ∧
        ∀ b ∈ s2.toList, b ∈ acc.2.2.toList ∨ (b = ⟨slot, x.1⟩ ∧ r.voted ≠ x.1 ∧ enough skip total x) := by
      unfold sbStep
      split
      · rename_i hcond
        refine ⟨_, rfl, fun b hb => ?_⟩
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact Or.inl hb
        · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
          exact Or.inr ⟨rfl, hcond.1.1, enough_of skip total x hT hcond.1.2⟩
      · exact ⟨_, rfl, fun b hb => Or.inl hb⟩
    obtain ⟨s2, e, hs2⟩ := hst
    rw [e, pure_bind]
    obtain ⟨e1, e2, e3⟩ := ih (cap (acc.1 + cap x.2 total) total, (if cap x.2 total > acc.2.1 then cap x.2 total else acc.2.1),
      s2) (by show (cap _ _).toNat ≤ _; rw [hsum]; omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]; simp only [hsum, List.map_cons, List.sum_cons]; omega
    · rw [e2]; simp only [htop, List.map_cons, List.foldl_cons]
    · intro b hb
      rcases e3 b hb with hb | ⟨y, hy, rfl, hv, he⟩
      · rcases hs2 b hb with hb | ⟨rfl, hv, he⟩
        · exact Or.inl hb
        · exact Or.inr ⟨x, by simp, rfl, hv, he⟩
      · exact Or.inr ⟨y, by simp [hy], rfl, hv, he⟩

theorem skipStake_of (slot : UInt64) (notar : Array (ByteArray × UInt64)) (skip total : UInt64) (r : Slot)
    (hT : total.toNat < 1152921504606846976) (hT0 : total ≠ 0)
    (hs : split (safeBlocks r slot notar skip total) skip total = true) :
    skipStake ⟨slot, notar.toList, skip, total⟩ := by
  obtain ⟨e1, e2, _⟩ := sb_loop r slot skip total hT notar.toList (0, 0, r.safe) (by simp)
  rw [← safeBlocks_eq] at e1 e2
  generalize safeBlocks r slot notar skip total = f at e1 e2 hs
  simp only [UInt64.toNat_zero, Nat.zero_add] at e1 e2
  refine ⟨hT0, ?_⟩
  unfold stakes
  simp only
  generalize hL : notar.toList.map (fun x => capped x.2 total) = L at e1 e2
  have hle : L.foldl max 0 ≤ min total.toNat L.sum := by
    have a := fmax_le_sum L 0
    have b := fmax_le L 0 total.toNat (Nat.zero_le _) (by
      intro y hy; rw [← hL] at hy; simp only [List.mem_map] at hy
      obtain ⟨x, _, rfl⟩ := hy; unfold capped; omega)
    omega
  have hsub : (f.1 - f.2.1).toNat = f.1.toNat - f.2.1.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e1, e2]; exact hle))
  have hd : (f.1 - f.2.1).toNat ≤ L.sum - L.foldl max 0 := by rw [hsub, e1, e2]; omega
  unfold split at hs
  dsimp only at hs
  generalize ho : (if skip + (f.1 - f.2.1) > total then total else skip + (f.1 - f.2.1)) = o at hs
  have hm := add_le skip (f.1 - f.2.1)
  have hoT : o.toNat ≤ total.toNat ∧ o.toNat ≤ skip.toNat + (f.1 - f.2.1).toNat := by
    rw [← ho]; split
    · rename_i hgt; have := UInt64.lt_iff_toNat_lt.mp hgt; omega
    · rename_i hgt; have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hgt); omega
  have m1 := mul_small 5 o 5 rfl (by omega)
  have m2 := mul_small 2 total 2 rfl (by omega)
  simp only [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, m1, m2] at hs
  omega

theorem inv_withSafe (st : State) (slot : UInt64) (safe : Array Block) (h : Inv r0 sn st)
    (hs : ∀ b ∈ safe.toList, b.slot = slot ∧ SafeNotar sn st.acts.toList b) : Good r0 sn c st (st.withSafe slot safe) := by
  unfold State.withSafe; dsimp only; split
  · have hr := h.about slot
    have hsx : ∀ b ∈ safe.toList, b.slot = (st.about slot).slot ∧ SafeNotar sn st.acts.toList b := by
      intro b hb; rw [about_slot]; exact hs b hb
    have g := inv_put (c := c) st { st.about slot with safe := safe } h { hr with safe := hsx }
      (mono_at st slot _ (about_slot _ _) (mono_same rfl rfl rfl rfl rfl))
    exact good_trans g (inv_trySafe _ g.1)
  · exact good_refl h

theorem inv_weigh (st : State) (slot : UInt64) (notar : Array (ByteArray × UInt64)) (skip total : UInt64) (h : Inv r0 sn st)
    (hrep : (⟨slot, notar.toList, skip, total⟩ : Report) ∈ sn.reports) :
    Good r0 sn c st (st.weigh slot notar skip total) := by
  unfold State.weigh; dsimp only; split
  · exact good_refl h
  · rename_i hn
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq, not_or] at hn
    obtain ⟨⟨⟨hle, hany⟩, hT0⟩, hTmax⟩ := hn
    have hlt : st.root < slot := UInt64.not_le.mp hle
    have hany' : (st.about slot).any = true := by simpa using hany
    have hT : total.toNat < 1152921504606846976 := by
      have := UInt64.not_lt.mp hTmax; rw [UInt64.le_iff_toNat_le] at this; simp at this; omega
    obtain ⟨_, _, hnew⟩ := sb_loop (st.about slot) slot skip total hT notar.toList (0, 0, (st.about slot).safe) (by simp)
    rw [← safeBlocks_eq] at hnew
    have hvoted := h.voted_of slot hany'
    have hsafe : ∀ b ∈ (safeBlocks (st.about slot) slot notar skip total).2.2.toList, b.slot = slot ∧ SafeNotar sn st.acts.toList b := by
      intro b hb
      rcases hnew b hb with hold | ⟨x, hx, rfl, hv, hst⟩
      · have := (h.about slot).safe b hold; rwa [about_slot] at this
      · refine ⟨rfl, ⟨_, hrep, rfl, hT0, x, hx, rfl, hst⟩, hvoted, fun hin => ?_⟩
        have := ((h.unmarked hlt hin rfl).voted rfl).1
        exact hv this
    split
    · rename_i hsp
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hsp
      have g := inv_withSafe (c := c) st slot _ h hsafe
      have hss : SafeSkip sn st.acts.toList slot := by
        refine ⟨⟨_, hrep, rfl, skipStake_of slot notar skip total _ hT hT0 hsp.2⟩, (st.about slot).voted, ?_⟩
        have := (h.about slot).voted hsp.1
        rwa [about_slot] at this
      exact good_trans g (inv_skipFallbackVote _ _ g.1 (safeSkip_grow hss (good_grows g)))
    · exact inv_withSafe _ _ _ h hsafe

/-! ## The other events -/

theorem inv_hold (st : State) (b p : Block) (h : Inv r0 sn st) (hb : (⟨b, p⟩ : Held) ∈ sn.held) : Good r0 sn c st (st.hold b p) := by
  unfold State.hold; dsimp only; split
  · exact good_refl h
  · have hr := h.about b.slot
    refine inv_put _ _ h { hr with held := fun x hx => ?_ }
      (mono_at st b.slot _ (about_slot _ _) (mono_same rfl rfl rfl rfl rfl))
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hr.held x hx
    · exact hb

theorem inv_notarizeHeld (st : State) (b p : Block) (h : Inv r0 sn st) (hb : (⟨b, p⟩ : Held) ∈ sn.held) :
    Good r0 sn c st (st.notarizeHeld b p) := by
  unfold State.notarizeHeld; dsimp only; split
  · have g := inv_tryNotarize (c := c) st b p h hb
    exact good_trans g (inv_tryWaiting _ g.1)
  · exact inv_tryNotarize st b p h hb

theorem inv_safeAgain (st : State) (h : Inv r0 sn st) : Good r0 sn c st st.safeAgain := by
  unfold State.safeAgain; split
  · exact inv_trySafe _ h
  · exact good_refl h

theorem inv_block (st : State) (b p : Block) (now : UInt64) (h : Inv r0 sn st) (hb : (⟨b, p⟩ : Held) ∈ sn.held) :
    Good r0 sn c st (st.block b p now) := by
  unfold State.block; split
  · exact good_refl h
  · have g1 := inv_hold (c := c) st b p h hb
    have g2 := inv_notarizeHeld (c := c) _ b p g1.1 hb
    have g3 := inv_safeAgain (c := c) _ g2.1
    have g4 := inv_settle (c := c) _ b now g3.1
    exact good_trans g1 (good_trans g2 (good_trans g3 g4))

theorem inv_tick (st : State) (now : UInt64) (h : Inv r0 sn st) (hc : c.tick = some now) (ha : c.acts0 = st.acts.toList)
    (htm : c.timers0 = st.timers.toList) (hr0 : c.root0 = st.root) :
    Good r0 sn c st (st.tick now) := by
  rw [tick_eq]
  have hl := later_timers now st.timers.toList (Array.emptyWithCapacity st.timers.size)
  rw [Array.forIn_toList] at hl
  generalize forIn (m := Id) st.timers (Array.emptyWithCapacity st.timers.size) (laterStep now) = later at hl ⊢
  suffices H : Good r0 sn c st (forIn (m := Id) st.timers.toList { st with timers := later } (tickStep now)) ∧
      (forIn (m := Id) st.timers.toList { st with timers := later } (tickStep now)).root = st.root by
    exact H.1
  refine forIn_mem (fun s => Good r0 sn c st s ∧ s.root = st.root) _ _ _ ?_
    ⟨good_frame _ _ h rfl rfl rfl rfl rfl rfl (fun t ht => by
      change t ∈ later.toList at ht
      rw [hl] at ht; simp at ht; exact h.timers t (by simpa using ht.1)), rfl⟩
  intro t ht s ⟨hs, hsr⟩
  show Good r0 sn c st (tickStep now t s).value ∧ (tickStep now t s).value.root = st.root
  unfold tickStep
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
    obtain ⟨⟨hdue, hlt⟩, hna⟩ := hcond
    refine ⟨good_trans hs (inv_skipWindow _ _ hs.1 (Or.inl ⟨now, hc, t, h.timers t ht, rfl, hdue, ?_,
      by rw [htm]; exact ht, by rw [hr0, ← hsr]; exact hlt⟩)), by show (s.skipWindow t.slot).root = st.root; rw [skipWindow_root, hsr]⟩
    rw [ha]
    intro hv
    exact hs.1.not_voted hlt hna (voted_mono hv (good_grows hs).1)
  · exact ⟨hs, hsr⟩

theorem inv_stall (st : State) (f : UInt64) (h : Inv r0 sn st) : Good r0 sn c st (st.stall f) := by
  unfold State.stall; split
  · exact good_refl h
  · exact good_frame _ _ h rfl rfl rfl rfl rfl rfl (fun t ht => h.timers t ht)

end

/-- The event a vote is cast in. -/
def Event.ctx (e : Event) (st : State) : Ctx :=
  ⟨match e with
    | .tick now => some now
    | _ => none, st.acts.toList, st.timers.toList, st.root⟩

section
variable {r0 : Block} {sn : Seen}

theorem inv_apply (st : State) (e : Event) (h : Inv r0 (sn.add e) st) : Good r0 (sn.add e) (e.ctx st) st (e.apply st) := by
  cases e with
  | block b p now => exact inv_block _ _ _ _ h (by simp [Seen.add])
  | certificate k s id now => exact inv_certificate _ _ _ _ _ h (by simp [Seen.add])
  | weigh s notar skip total => exact inv_weigh _ _ _ _ _ h (by simp [Seen.add])
  | stall f => exact inv_stall _ _ h
  | tick now => exact inv_tick _ _ h rfl rfl rfl rfl

/-! ## More seen -/

theorem certified_mono {a b : Seen} (hle : a.le b) {x : Block} (h : isCertified a x) : isCertified b x := by
  rcases h with h | h | h
  · exact Or.inl (hle.1 _ h)
  · exact Or.inr (Or.inl (hle.1 _ h))
  · exact Or.inr (Or.inr (hle.1 _ h))

theorem skipped_mono {a b : Seen} (hle : a.le b) {x : UInt64} (h : isSkipped a x) : isSkipped b x := by
  obtain ⟨id, h⟩ := h; exact ⟨id, hle.1 _ h⟩

theorem final_mono {a b : Seen} (hle : a.le b) {x : Block} (h : isFinal a x) : isFinal b x := by
  rcases h with h | ⟨⟨id, h7⟩, h9⟩
  · exact Or.inl (hle.1 _ h)
  · exact Or.inr ⟨⟨id, hle.1 _ h7⟩, hle.1 _ h9⟩

theorem readyAt_mono {a b : Seen} (hle : a.le b) {s : UInt64} {p : Block} (h : ReadyAt r0 a s p) : ReadyAt r0 b s p := by
  rcases h with ⟨hc, hlt, hx⟩ | ⟨x, hf, hh, hle', hx⟩
  · refine Or.inl ⟨?_, hlt, fun y h1 h2 => skipped_mono hle (hx y h1 h2)⟩
    rcases hc with hc | hc
    · exact Or.inl (certified_mono hle hc)
    · exact Or.inr hc
  · exact Or.inr ⟨x, final_mono hle hf, hle.2.1 _ hh, hle', fun y h1 h2 => skipped_mono hle (hx y h1 h2)⟩

theorem safeNotar_mono {a b : Seen} (hle : a.le b) {acts : List Act} {x : Block} (h : SafeNotar a acts x) : SafeNotar b acts x := by
  obtain ⟨⟨rep, hr, hs⟩, hv, hn⟩ := h
  exact ⟨⟨rep, hle.2.2 _ hr, hs⟩, hv, hn⟩

theorem rec_seen {a b : Seen} (hle : a.le b) {acts : List Act} {r : Slot} (h : RecOk r0 a acts r) : RecOk r0 b acts r where
  ready := fun p hp => readyAt_mono hle (h.ready p hp)
  skipCert := fun hs => ⟨skipped_mono hle (h.skipCert hs).1, (h.skipCert hs).2⟩
  notarized := fun x hx => ⟨(h.notarized x hx).1, hle.1 _ (h.notarized x hx).2⟩
  finalCert := fun hf => by obtain ⟨id, h'⟩ := h.finalCert hf; exact ⟨id, hle.1 _ h'⟩
  held := fun x hx => hle.2.1 _ (h.held x hx)
  voted := h.voted
  skipped := h.skipped
  certified := fun x hx => certified_mono hle (h.certified x hx)
  safe := fun x hx => ⟨(h.safe x hx).1, safeNotar_mono hle (h.safe x hx).2⟩

theorem inv_seen {a b : Seen} {st : State} (h : Inv r0 a st) (hle : a.le b)
    (hids : ∀ x ∈ b.held, x.block.id.size ≠ 0 ∧ x.parent.id.size ≠ 0)
    (hcids : ∀ c ∈ b.certs, c.1 = 9 → c.2.2.size ≠ 0) : Inv r0 b st where
  ids := hids
  cids := hcids
  since := h.since
  recs := fun r hr => rec_seen hle (h.recs r hr)
  final := fun x hx => final_mono hle (h.final x hx)
  marks := h.marks
  timers := fun t ht => by
    obtain ⟨⟨p, hp⟩, h2, h3, h4⟩ := h.timers t ht
    refine ⟨⟨p, readyAt_mono hle hp⟩, h2, h3, ?_⟩
    rcases h4 with h4 | ⟨b, q, hb, hq, e⟩ | h4
    · exact Or.inl h4
    · exact Or.inr (Or.inl ⟨b, q, final_mono hle hb, hle.2.1 _ hq, e⟩)
    · exact Or.inr (Or.inr h4)
  root := by
    rcases h.root with e | e
    · exact Or.inl e
    · exact Or.inr (final_mono hle e)

theorem le_add (sn : Seen) (e : Event) : sn.le (sn.add e) := by
  cases e with
  | block b p now => exact ⟨fun c hc => hc, fun h hh => List.mem_cons_of_mem _ hh, fun r hr => hr⟩
  | certificate k s id now => exact ⟨fun c hc => List.mem_cons_of_mem _ hc, fun h hh => hh, fun r hr => hr⟩
  | weigh => exact ⟨fun c hc => hc, fun h hh => hh, fun r hr => List.mem_cons_of_mem _ hr⟩
  | stall => exact ⟨fun c hc => hc, fun h hh => hh, fun r hr => hr⟩
  | tick => exact ⟨fun c hc => hc, fun h hh => hh, fun r hr => hr⟩

theorem ids_add (sn : Seen) (e : Event) (h : ∀ x ∈ sn.held, x.block.id.size ≠ 0 ∧ x.parent.id.size ≠ 0)
    (he : e.ids) : ∀ x ∈ (sn.add e).held, x.block.id.size ≠ 0 ∧ x.parent.id.size ≠ 0 := by
  cases e with
  | block b p now =>
    intro x hx
    simp only [Seen.add, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact he
    · exact h x hx
  | certificate => exact h
  | weigh => exact h
  | stall => exact h
  | tick => exact h

theorem cids_add (sn : Seen) (e : Event) (h : ∀ c ∈ sn.certs, c.1 = 9 → c.2.2.size ≠ 0)
    (he : e.ids) : ∀ c ∈ (sn.add e).certs, c.1 = 9 → c.2.2.size ≠ 0 := by
  cases e with
  | certificate k s id now =>
    intro c hc
    simp only [Seen.add, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact he
    · exact h c hc
  | block => exact h
  | weigh => exact h
  | stall => exact h
  | tick => exact h

end

/-! ## Any run of events -/

theorem inv_run (r0 : Block) (sn : Seen) (st : State) (es : List Event) (h : Inv r0 sn st) (hids : ∀ e ∈ es, e.ids) :
    Inv r0 (es.foldl Seen.add sn) (run st es) := by
  induction es generalizing sn st with
  | nil => exact h
  | cons e es ih =>
    have he := hids e (by simp)
    have h1 : Inv r0 (sn.add e) st := inv_seen h (le_add sn e) (ids_add sn e h.ids he) (cids_add sn e h.cids he)
    exact ih (sn.add e) _ (inv_apply st e h1).1 (fun x hx => hids x (by simp [hx]))

theorem start_ready (root : Block) : (root.slot < root.slot + 1) → ReadyAt root Seen.none (root.slot + 1) root := by
  intro hlt
  refine Or.inl ⟨Or.inr rfl, hlt, fun x h1 h2 => ?_⟩
  have hz : root.slot + 1 ≠ 0 := by
    intro hz; rw [hz] at hlt
    exact absurd hlt (by simp [UInt64.lt_iff_toNat_lt])
  exact absurd h1 (UInt64.not_lt.mpr (le_of_lt_succ _ _ hz h2))

theorem start_good (root : Block) (T now : UInt64) (c : Ctx) :
    Good root Seen.none c (⟨root.slot, Array.emptyWithCapacity 64, Array.emptyWithCapacity 4, Array.emptyWithCapacity 24,
      0, T, 0, Array.emptyWithCapacity 8, false, 0, root.id⟩ : State) (start root T now) := by
  unfold start
  dsimp only
  have h0 : Inv root Seen.none (⟨root.slot, Array.emptyWithCapacity 64, Array.emptyWithCapacity 4, Array.emptyWithCapacity 24,
      0, T, 0, Array.emptyWithCapacity 8, false, 0, root.id⟩ : State) :=
    { ids := (by simp [Seen.none]), cids := (by simp [Seen.none]), since := rfl, recs := (by simp), final := (by simp),
      marks := (by simp), timers := (by simp), root := Or.inl rfl }
  exact inv_parentReady _ _ _ _ h0 (start_ready root) (fun _ => Or.inr (Or.inr rfl))

/-- **`Voter` refines Algorithm 1.** From `start`, after any events `es`, the next event `e` only appends
to the acts, and every vote it appends meets the guard of its kind (`VoteOk`), given what was seen up to
and including `e`, the votes cast before it, and, for a skip on a deadline, the time `e` tells. Block ids
are assumed not empty. -/
theorem votes_refine (root : Block) (T now : UInt64) (es : List Event) (e : Event) (hids : ∀ x ∈ es ++ [e], x.ids) :
    let st := run (start root T now) es
    ∃ l, (e.apply st).acts.toList = st.acts.toList ++ l ∧
      NewOk root (seenOf (es ++ [e])) (e.ctx st) st.acts.toList l := by
  intro st
  have h := inv_run root Seen.none _ es (start_good root T now ⟨none, [], [], 0⟩).1 (fun x hx => hids x (by simp [hx]))
  have he := hids e (by simp)
  have h1 := inv_seen h (le_add _ e) (ids_add _ e h.ids he) (cids_add _ e h.cids he)
  have g := inv_apply st e h1
  have e1 : seenOf (es ++ [e]) = (es.foldl Seen.add Seen.none).add e := by
    simp [seenOf, List.foldl_append]
  rw [e1]
  exact g.2

/-- What `start` casts (nothing, in fact) meets the guards as well. -/
theorem votes_refine_start (root : Block) (T now : UInt64) :
    NewOk root Seen.none ⟨none, [], [], 0⟩ [] (start root T now).acts.toList := by
  obtain ⟨l, el, nl⟩ := (start_good root T now ⟨none, [], [], 0⟩).2
  rw [el]
  simpa using nl

end Voter
