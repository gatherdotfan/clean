import Proofs.Voter

/-!
# `Voter`'s votes are Algorithm 1's

The white paper's Algorithm 1 (v1.2) puts a guard on each vote it casts. Here, checked by Lean's
kernel, every vote `Voter` casts from `start` on, whatever the events, meets the guard of its kind:
`votes_refine`. Each event appends to the acts, and every vote it appends meets its guard, given the
certificates and blocks the rules were told up to and including that event (`Seen`) and the votes cast
before it.

* **Notarize** (`TRYNOTAR`, `NotarOk`): `Voter` has not voted in the slot yet, to notarize or skip. If the
  slot is the first of its leader window, the block's parent is ready for it (Definition 15,
  `ParentReady`: the parent has a notarization or notar-fallback certificate, and every slot in between
  has a skip certificate). Otherwise the parent is the block of the slot before, and this validator voted
  to notarize it.
* **Finalize** (`TRYFINAL`, `FinalOk`): there is no finalization vote in the slot yet (`ItsOver`), and no
  skip or fallback vote (`BadWindow`). There is a notarization certificate for a block (`BlockNotarized`)
  that this validator voted to notarize (`VotedNotar`).

Where `Voter` departs from the paper on purpose, as Agave does, the statement says so:

* **Slot 1** counts as the first slot of a window: slot 0 is genesis, so the first window starts there.
* **A final block's window** (`State.armFinal`): when a block `b` held here is final and nothing was
  ready in its window, `b`'s parent counts as ready for `b`'s slot, and for later slots while they are
  certified skipped (`ByFinal`).
* **The root's block** counts as ready for the slot after it at `start`.

Assumptions (`Event.ids`): block ids, and the block ids in notarization certificates, are not empty.
They are 32-byte hashes, and an empty id would make `voted` look unset.
-/

namespace Voter

/-! ## What the rules were told -/

/-- What the vote service has told the rules so far: the certificates (kind, slot, block id) and the
blocks executed and found valid, each with the block it is built on. -/
structure Seen where
  certs : List (UInt8 × UInt64 × ByteArray)
  held : List Held

def Seen.add (sn : Seen) : Event → Seen
  | .block b p _ => { sn with held := ⟨b, p⟩ :: sn.held }
  | .certificate k s id _ => { sn with certs := (k, s, id) :: sn.certs }
  | .weigh .. => sn
  | .stall _ => sn
  | .tick _ => sn

def Seen.none : Seen := ⟨[], []⟩

/-- What a run of events told the rules. -/
def seenOf (es : List Event) : Seen := es.foldl Seen.add Seen.none

def Seen.le (a b : Seen) : Prop := (∀ c ∈ a.certs, c ∈ b.certs) ∧ (∀ h ∈ a.held, h ∈ b.held)

/-- Block ids are not empty. -/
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

/-- Algorithm 1's guard on a vote to notarize `a`, given the votes cast `before` it. -/
def NotarOk (r0 : Block) (sn : Seen) (before : List Act) (a : Act) : Prop :=
  (∀ v ∈ before, (v.kind = 1 ∨ v.kind = 3) → v.slot ≠ a.slot) ∧
  ∃ p, (⟨⟨a.slot, a.id⟩, p⟩ : Held) ∈ sn.held ∧
    ((opens a.slot ∧ ReadyAt r0 sn a.slot p) ∨
     (¬ opens a.slot ∧ p.slot + 1 = a.slot ∧ (⟨1, p.slot, p.id⟩ : Act) ∈ before))

/-- Algorithm 1's guard on a vote to finalize slot `a.slot` (`TRYFINAL`), given the votes cast `before`
it: no vote to finalize, skip, or notarize or skip as a fallback in the slot yet (`ItsOver`,
`BadWindow`); a notarization certificate for a block (`BlockNotarized`) this validator voted to
notarize (`VotedNotar`). -/
def FinalOk (sn : Seen) (before : List Act) (a : Act) : Prop :=
  (∀ v ∈ before, v.slot = a.slot → v.kind ≠ 2 ∧ v.kind ≠ 3 ∧ v.kind ≠ 4 ∧ v.kind ≠ 5) ∧
  ∃ id, (9, a.slot, id) ∈ sn.certs ∧ (⟨1, a.slot, id⟩ : Act) ∈ before

/-- The guard Algorithm 1 puts on an act of its kind (the rest are not votes, or come in later stages). -/
def VoteOk (r0 : Block) (sn : Seen) (before : List Act) (a : Act) : Prop :=
  (a.kind = 1 → NotarOk r0 sn before a) ∧ (a.kind = 2 → FinalOk sn before a)

/-- Acts appended after `base`, each meeting its guard given the acts before it. -/
inductive NewOk (r0 : Block) (sn : Seen) (base : List Act) : List Act → Prop
  | nil : NewOk r0 sn base []
  | push (l : List Act) (a : Act) : NewOk r0 sn base l → VoteOk r0 sn (base ++ l) a →
      NewOk r0 sn base (l ++ [a])

theorem NewOk.trans {r0 : Block} {sn : Seen} {base l1 l2 : List Act} (h1 : NewOk r0 sn base l1)
    (h2 : NewOk r0 sn (base ++ l1) l2) : NewOk r0 sn base (l1 ++ l2) := by
  induction h2 with
  | nil => simpa using h1
  | push l a _ ha ih =>
    rw [← List.append_assoc]
    exact NewOk.push _ _ ih (by simpa [List.append_assoc] using ha)

/-! ## What the state holds -/

/-- What one slot's record may hold, given what was seen and the acts so far. -/
def RecOk (r0 : Block) (sn : Seen) (acts : List Act) (r : Slot) : Prop :=
  (∀ p ∈ r.ready.toList, ReadyAt r0 sn r.slot p) ∧
  (r.skipCert = true → isSkipped sn r.slot ∧ r.slot ≠ 0) ∧
  (∀ b ∈ r.notarized.toList, b.slot = r.slot ∧ (9, b.slot, b.id) ∈ sn.certs) ∧
  (r.finalCert = true → ∃ id, (7, r.slot, id) ∈ sn.certs) ∧
  (∀ h ∈ r.held.toList, h ∈ sn.held) ∧
  (r.voted.size ≠ 0 → (⟨1, r.slot, r.voted⟩ : Act) ∈ acts)

/-- A vote cast in a slot is noted in its record: a vote to notarize or skip as voted in, a vote to finalize
as `over`, a skip or a fallback as `bad`. -/
def Marks (r : Slot) (v : Act) : Prop :=
  ((v.kind = 1 ∨ v.kind = 3) → r.any = true) ∧ (v.kind = 2 → r.over = true) ∧
  ((v.kind = 3 ∨ v.kind = 4 ∨ v.kind = 5) → r.bad = true)

/-- A record put in place of `a` keeps what `a` notes. -/
def Mono (a b : Slot) : Prop :=
  (a.any = true → b.any = true) ∧ (a.over = true → b.over = true) ∧ (a.bad = true → b.bad = true)

structure Inv (r0 : Block) (sn : Seen) (st : State) : Prop where
  ids : ∀ h ∈ sn.held, h.block.id.size ≠ 0 ∧ h.parent.id.size ≠ 0
  cids : ∀ c ∈ sn.certs, c.1 = 9 → c.2.2.size ≠ 0
  since : st.since = 0
  recs : ∀ r ∈ st.slots.toList, RecOk r0 sn st.acts.toList r
  final : ∀ b ∈ st.final.toList, isFinal sn b
  marks : ∀ v ∈ st.acts.toList, st.root < v.slot → Marks (st.about v.slot) v

/-- From `a` to `b`: the invariant holds of `b`, and `b`'s acts are `a`'s and more, each vote to notarize
among them meeting the guard. -/
def Good (r0 : Block) (sn : Seen) (a b : State) : Prop :=
  Inv r0 sn b ∧ ∃ l, b.acts.toList = a.acts.toList ++ l ∧ NewOk r0 sn a.acts.toList l

section
variable {r0 : Block} {sn : Seen}

theorem good_refl {a : State} (h : Inv r0 sn a) : Good r0 sn a a := ⟨h, [], by simp, NewOk.nil⟩

theorem good_trans {a b c : State} (h1 : Good r0 sn a b) (h2 : Good r0 sn b c) : Good r0 sn a c := by
  obtain ⟨_, l1, e1, n1⟩ := h1
  obtain ⟨hc, l2, e2, n2⟩ := h2
  refine ⟨hc, l1 ++ l2, by rw [e2, e1, List.append_assoc], NewOk.trans n1 ?_⟩
  rw [← e1]; exact n2

/-! ## Small facts -/

theorem about_mem (st : State) (x : UInt64) : st.about x = blank x ∨ st.about x ∈ st.slots.toList := by
  rw [about_eq]
  cases h : st.slots.toList.find? (fun s => s.slot == x) with
  | none => left; rfl
  | some s => right; simpa using List.mem_of_find?_eq_some h

theorem rec_blank (acts : List Act) (x : UInt64) : RecOk r0 sn acts (blank x) := by
  simp [RecOk, blank]

theorem Inv.about {st : State} (h : Inv r0 sn st) (x : UInt64) : RecOk r0 sn st.acts.toList (st.about x) := by
  rcases about_mem st x with e | e
  · rw [e]; exact rec_blank _ _
  · exact h.recs _ e

theorem rec_mono {acts acts' : List Act} {r : Slot} (h : RecOk r0 sn acts r) (hm : ∀ v ∈ acts, v ∈ acts') :
    RecOk r0 sn acts' r :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun hv => hm _ (h.2.2.2.2.2 hv)⟩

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

theorem keep {p : Prop} (h : p) : p := h

theorem mono_at (st : State) (x : UInt64) (r : Slot) (hs : r.slot = x) (h : Mono (st.about x) r) :
    Mono (st.about r.slot) r := by
  rw [hs]; exact h

theorem marks_mono {a b : Slot} {v : Act} (hm : Mono a b) (h : Marks a v) : Marks b v :=
  ⟨fun k => hm.1 (h.1 k), fun k => hm.2.1 (h.2.1 k), fun k => hm.2.2 (h.2.2 k)⟩

theorem marks_other {k : UInt8} (r : Slot) (s : UInt64) (id : ByteArray)
    (h : k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 4 ∧ k ≠ 5) : Marks r ⟨k, s, id⟩ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun e => ?_, fun e => absurd e h2, fun e => ?_⟩
  · rcases e with e | e
    · exact absurd e h1
    · exact absurd e h3
  · rcases e with e | e | e
    · exact absurd e h3
    · exact absurd e h4
    · exact absurd e h5

theorem vote_other {k : UInt8} (before : List Act) (s : UInt64) (id : ByteArray) (h1 : k ≠ 1) (h2 : k ≠ 2) :
    VoteOk r0 sn before ⟨k, s, id⟩ :=
  ⟨fun e => absurd e h1, fun e => absurd e h2⟩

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
    (hf : st'.final = st.final) (ha : st'.acts = st.acts) (hr : st'.root = st.root) : Good r0 sn st st' := by
  refine ⟨{ ids := h.ids, cids := h.cids, since := (by rw [hs]; exact h.since), recs := ?_, final := (by rw [hf]; exact h.final), marks := ?_ }, [], by rw [ha]; simp, NewOk.nil⟩
  · intro r hr; rw [ha]; rw [hsl] at hr; exact h.recs r hr
  · intro v hv hlt
    rw [hr] at hlt; rw [about_of_slots hsl]; rw [ha] at hv
    exact h.marks v hv hlt

/-! ## The steps every rule is made of -/

theorem inv_put (st : State) (r : Slot) (h : Inv r0 sn st) (hr : RecOk r0 sn st.acts.toList r)
    (hmono : Mono (st.about r.slot) r) : Good r0 sn st (st.put r) := by
  have hacts : (st.put r).acts = st.acts := put_acts st r
  refine ⟨{ ids := h.ids, cids := h.cids, since := (by rw [put_since]; exact h.since), recs := ?_, final := (by rw [put_final]; exact h.final), marks := ?_ }, [], by rw [hacts]; simp, NewOk.nil⟩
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
    (hj : VoteOk r0 sn st.acts.toList ⟨k, s, id⟩)
    (hf : st.root < s → Marks (st.about s) ⟨k, s, id⟩) : Good r0 sn st (st.does k s id) := by
  rw [does_push st k s id h.since]
  refine ⟨{ ids := h.ids, cids := h.cids, since := h.since, recs := ?_, final := h.final, marks := ?_ },
    [⟨k, s, id⟩], by simp, NewOk.push [] _ NewOk.nil (by simpa using hj)⟩
  · intro r hr
    exact rec_mono (h.recs r hr) (by intro v hv; simp [hv])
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
    (hj : VoteOk r0 sn st.acts.toList a)
    (hf : st.root < a.slot → a.slot = r.slot ∧ Marks r a) :
    Good r0 sn st ((st.put r).does a.kind a.slot a.id) := by
  rw [does_push _ _ _ _ (by rw [put_since]; exact h.since)]
  have e : ((st.put r).acts.push ⟨a.kind, a.slot, a.id⟩).toList = st.acts.toList ++ [a] := by
    rw [Array.toList_push, put_acts]
  refine ⟨{ ids := h.ids, cids := h.cids, since := (by show (st.put r).since = 0; rw [put_since]; exact h.since), recs := ?_, final := (by show ∀ b ∈ (st.put r).final.toList, _; rw [put_final]; exact h.final), marks := ?_ }, [a], e, NewOk.push [] _ NewOk.nil (by simpa using hj)⟩
  · intro y hy
    rw [e]
    rcases mem_put st r y hy with rfl | hm
    · exact hr
    · exact rec_mono (h.recs _ hm) (by intro v hv; simp [hv])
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

theorem inv_wants (st : State) (b : Block) (h : Inv r0 sn st) : Good r0 sn st (st.wants b) := by
  unfold State.wants; split
  · exact good_refl h
  · exact inv_does _ _ _ _ h (vote_other _ _ _ (by decide) (by decide)) (fun _ => marks_other _ _ _ (by decide))

/-- No vote of the kinds `ks` in a slot after the root whose record does not note one. -/
theorem Inv.unmarked {st : State} (h : Inv r0 sn st) {x : UInt64} (hx : st.root < x) {v : Act}
    (hv : v ∈ st.acts.toList) (he : v.slot = x) : Marks (st.about x) v := by
  have := h.marks v hv (he ▸ hx); rwa [he] at this

theorem inv_tryFinal (st : State) (b : Block) (h : Inv r0 sn st) (hlt : st.root < b.slot) : Good r0 sn st (st.tryFinal b) := by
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
    have g1 := inv_put st { st.about b.slot with over := true } h (h.about b.slot)
      (mono_at st b.slot _ (about_slot _ _) ⟨keep, fun _ => rfl, keep⟩)
    refine good_trans g1 (inv_does _ _ _ _ g1.1 ⟨fun e => by simp at e, fun _ => ?_⟩ (fun _ => ?_))
    · rw [put_acts]
      refine ⟨fun v hv he => ?_, ?_⟩
      · obtain ⟨_, mo, mb⟩ := h.unmarked hlt hv he
        rw [h2] at mo; rw [h3] at mb
        refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
        · have := mo k; simp at this
        · have := mb (Or.inl k); simp at this
        · have := mb (Or.inr (Or.inl k)); simp at this
        · have := mb (Or.inr (Or.inr k)); simp at this
      · obtain ⟨x, hx, rfl⟩ := among_mem _ _ h1
        have hr := h.about x.slot
        obtain ⟨_, h9⟩ := hr.2.2.1 x hx
        have hne := h.cids _ h9 rfl
        have hv := hr.2.2.2.2.2 (by rw [h4]; exact hne)
        rw [about_slot, h4] at hv
        exact ⟨x.id, h9, hv⟩
    · rw [put_about_at (r := { st.about b.slot with over := true }) _ _ (about_slot st b.slot)]
      exact ⟨fun e => by rcases e with e | e <;> simp at e, fun _ => rfl,
        fun e => by rcases e with e | e | e <;> simp at e⟩

theorem inv_skip (st : State) (x : UInt64) (h : Inv r0 sn st) : Good r0 sn st (st.skip x) := by
  unfold State.skip; dsimp only; split
  · have g1 := inv_put st { st.about x with skipped := true } h (h.about x)
      (mono_at st x _ (about_slot _ _) ⟨fun _ => by simp [Slot.any], keep, fun _ => by simp [Slot.bad]⟩)
    refine good_trans g1 (inv_does _ _ _ _ g1.1 (vote_other _ _ _ (by decide) (by decide)) ?_)
    intro _
    rw [put_about_at (r := { st.about x with skipped := true }) _ _ (about_slot st x)]
    exact ⟨fun _ => by simp [Slot.any], fun e => by simp at e, fun _ => by simp [Slot.bad]⟩
  · exact good_refl h

theorem inv_skipWindow (st : State) (s : UInt64) (h : Inv r0 sn st) : Good r0 sn st (st.skipWindow s) := by
  unfold State.skipWindow
  have g1 := inv_skip st (first s) h
  have g2 := inv_skip _ (first s + 1) g1.1
  have g3 := inv_skip _ (first s + 2) g2.1
  exact good_trans g1 (good_trans g2 (good_trans g3 (inv_skip _ _ g3.1)))

theorem inv_notarFallback (st : State) (b : Block) (h : Inv r0 sn st) : Good r0 sn st (st.notarFallback b) := by
  unfold State.notarFallback; dsimp only
  have g1 := inv_skipWindow st b.slot h
  generalize st.skipWindow b.slot = s1 at g1 ⊢
  refine good_trans g1 ?_
  split
  · exact good_refl g1.1
  · have g2 := inv_put s1 { s1.about b.slot with fallbacks := (s1.about b.slot).fallbacks.push b.id } g1.1
      (g1.1.about b.slot) (mono_at s1 b.slot _ (about_slot _ _) ⟨keep, keep, fun _ => by simp [Slot.bad]⟩)
    refine good_trans g2 (inv_does _ _ _ _ g2.1 (vote_other _ _ _ (by decide) (by decide)) (fun _ => ?_))
    rw [put_about_at (r := { s1.about b.slot with fallbacks := (s1.about b.slot).fallbacks.push b.id }) _ _ (about_slot s1 b.slot)]
    exact ⟨fun e => by rcases e with e | e <;> simp at e, fun e => by simp at e,
      fun _ => by simp [Slot.bad]⟩

theorem inv_skipFallbackVote (st : State) (s : UInt64) (h : Inv r0 sn st) : Good r0 sn st (st.skipFallbackVote s) := by
  unfold State.skipFallbackVote; dsimp only
  have g1 := inv_skipWindow st s h
  generalize st.skipWindow s = s1 at g1 ⊢
  refine good_trans g1 ?_
  split
  · exact good_refl g1.1
  · have g2 := inv_put s1 { s1.about s with skipFallback := true } g1.1
      (g1.1.about s) (mono_at s1 s _ (about_slot _ _) ⟨keep, keep, fun _ => by simp [Slot.bad]⟩)
    refine good_trans g2 (inv_does _ _ _ _ g2.1 (vote_other _ _ _ (by decide) (by decide)) (fun _ => ?_))
    rw [put_about_at (r := { s1.about s with skipFallback := true }) _ _ (about_slot s1 s)]
    exact ⟨fun e => by rcases e with e | e <;> simp at e, fun e => by simp at e,
      fun _ => by simp [Slot.bad]⟩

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

theorem inv_trySafe (st0 : State) (h : Inv r0 sn st0) : Good r0 sn st0 st0.trySafe := by
  unfold State.trySafe
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_value (fun s => Good r0 sn st0 s) _ _ _ ?_ (good_refl h)
  intro r s hs
  show Good r0 sn st0 (forIn (m := Id) r.safe s _)
  rw [← Array.forIn_toList]
  refine forIn_value (fun s => Good r0 sn st0 s) _ _ _ ?_ hs
  intro b s hs
  split
  · exact good_trans hs (inv_notarFallback _ _ hs.1)
  split
  · rw [← Array.forIn_toList]
    have inner := forIn_value (fun p : State × Bool => Good r0 sn st0 p.1) r.held.toList (s, false)
      (fun h p => if h.block.same b = true then
          if p.fst.certifiedParent h.parent = true then pure (ForInStep.yield (p.fst.notarFallback b, true))
          else pure (ForInStep.yield (p.fst, true))
        else pure (ForInStep.yield (p.fst, p.snd)))
      (by
        intro h p hp
        split
        · split
          · exact good_trans hp (inv_notarFallback _ _ hp.1)
          · exact hp
        · exact hp) hs
    generalize forIn (m := Id) r.held.toList (s, false) _ = res at inner ⊢
    show Good r0 sn st0 (if (!res.snd) = true then pure (ForInStep.yield (res.fst.wants b)) else pure (ForInStep.yield res.fst) : Id _).value
    split
    · exact good_trans inner (inv_wants _ _ inner.1)
    · exact inner
  · exact hs

/-! ## The vote to notarize -/

theorem inv_tryNotarize (st : State) (b p : Block) (h : Inv r0 sn st) (hb : (⟨b, p⟩ : Held) ∈ sn.held) :
    Good r0 sn st (st.tryNotarize b p).1 := by
  unfold State.tryNotarize
  simp only [Id.run]
  split
  · exact good_refl h
  · rename_i hn
    have hna : (st.about b.slot).any = false := by simp at hn; simpa using hn.1
    have hroot : st.root < b.slot := by simp at hn; exact hn.2
    have hids := h.ids _ hb
    have key : ((opens b.slot ∧ ReadyAt r0 sn b.slot p) ∨
        (¬ opens b.slot ∧ p.slot + 1 = b.slot ∧ (⟨1, p.slot, p.id⟩ : Act) ∈ st.acts.toList)) →
        Good r0 sn st (((st.put { st.about b.slot with voted := b.id }).does 1 b.slot b.id).tryFinal b) := by
      intro hpar
      have hr := h.about b.slot
      have g1 := inv_mark st { st.about b.slot with voted := b.id } ⟨1, b.slot, b.id⟩ h
        ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, fun _ => by
          show (⟨1, (st.about b.slot).slot, b.id⟩ : Act) ∈ _
          rw [about_slot]; simp⟩
        (mono_at st b.slot _ (about_slot _ _) ⟨fun hc => by rw [hna] at hc; simp at hc, keep, keep⟩)
        ⟨fun _ => ⟨fun v hv hk he => by
            have := (h.unmarked hroot hv he).1 hk
            rw [hna] at this; simp at this, p, hb, hpar⟩, fun e => by simp at e⟩
        (fun _ => ⟨(about_slot st b.slot).symm, fun _ => by simp [Slot.any, hids.1],
          fun e => by simp at e, fun e => by rcases e with e | e | e <;> simp at e⟩)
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
        have := (h.about b.slot).1 x hx
        rwa [about_slot] at this
    · rename_i hfirst
      split
      · exact good_refl h
      · rename_i hpar
        apply key
        right
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hpar
        refine ⟨by simpa [opens] using hfirst, hpar.1, ?_⟩
        have hv := (h.about p.slot).2.2.2.2.2
        rw [about_slot, hpar.2] at hv
        exact hv hids.2

theorem inv_tryWaiting (st0 : State) (h : Inv r0 sn st0) : Good r0 sn st0 st0.tryWaiting := by
  unfold State.tryWaiting
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s => Good r0 sn st0 s) _ _ _ ?_ (good_refl h)
  intro r hr s hs
  show Good r0 sn st0 (forIn (m := Id) r.held s _)
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s => Good r0 sn st0 s) _ _ _ ?_ hs
  intro hh hm s hs
  exact good_trans hs (inv_tryNotarize _ _ _ hs.1 ((h.recs r hr).2.2.2.2.1 hh hm))

/-! ## Readiness -/

theorem inv_startTimers (st : State) (slot now : UInt64) (h : Inv r0 sn st) : Good r0 sn st (st.startTimers slot now) := by
  rw [startTimers_eq]; split
  · exact good_refl h
  · exact good_frame _ _ h rfl rfl rfl rfl rfl

theorem inv_parentReady (st : State) (slot : UInt64) (p : Block) (now : UInt64) (h : Inv r0 sn st)
    (hp : st.root < slot → ReadyAt r0 sn slot p) : Good r0 sn st (st.parentReady slot p now) := by
  unfold State.parentReady
  split
  · exact good_refl h
  · rename_i hn
    have hlt : st.root < slot := UInt64.not_le.mp hn
    dsimp only
    have h1 : Good r0 sn st (if among (st.about slot).ready p then st else st.put { st.about slot with ready := (st.about slot).ready.push p }) := by
      split
      · exact good_refl h
      · have hr := h.about slot
        refine inv_put _ _ h ⟨fun q hq => ?_, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩
          (mono_at st slot _ (about_slot _ _) ⟨keep, keep, keep⟩)
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
        show ReadyAt r0 sn (st.about slot).slot q
        rw [about_slot]
        rcases hq with hq | rfl
        · have := hr.1 q hq; rwa [about_slot] at this
        · exact hp hlt
    have h2 := good_trans h1 (inv_tryWaiting _ h1.1)
    have h3 := good_trans h2 (inv_startTimers _ slot now h2.1)
    generalize ((if among (st.about slot).ready p then st else st.put { st.about slot with ready := (st.about slot).ready.push p }).tryWaiting).startTimers slot now = s at h3 ⊢
    exact good_trans h3 (good_frame _ _ h3.1 rfl rfl rfl rfl rfl)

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

theorem tryRoot_eq (st : State) (hb : ¬ st.best.slot ≤ st.root) :
    st.tryRoot = ({ st with root := st.best.slot, rootId := st.best.id, slots := forIn (m := Id) st.slots (Array.emptyWithCapacity st.slots.size) (keepStep st.best.slot), final := forIn (m := Id) st.final (Array.emptyWithCapacity 4) (keepFinal st.best.slot), timers := forIn (m := Id) st.timers (Array.emptyWithCapacity st.timers.size) (keepTimer st.best.slot) } : State).does
        20 st.best.slot st.best.id := by
  unfold State.tryRoot
  simp only [Id.run, hb, ite_false]
  rfl

theorem inv_tryRoot (st : State) (h : Inv r0 sn st) : Good r0 sn st st.tryRoot := by
  by_cases hb : st.best.slot ≤ st.root
  · have : st.tryRoot = st := by
      unfold State.tryRoot; simp only [Id.run, hb, ite_true]; rfl
    rw [this]; exact good_refl h
  · rw [tryRoot_eq st hb]
    have hlt : st.root < st.best.slot := UInt64.not_le.mp hb
    have hs : (forIn (m := Id) st.slots (Array.emptyWithCapacity st.slots.size) (keepStep st.best.slot)).toList =
        st.slots.toList.filter (fun s => decide (s.slot ≥ st.best.slot)) := by
      rw [← Array.forIn_toList, keep_slots]; simp
    have hf : (forIn (m := Id) st.final (Array.emptyWithCapacity 4) (keepFinal st.best.slot)).toList =
        st.final.toList.filter (fun b => decide (b.slot > st.best.slot)) := by
      rw [← Array.forIn_toList, keep_final]; simp
    generalize hS : forIn (m := Id) st.slots (Array.emptyWithCapacity st.slots.size) (keepStep st.best.slot) = S at hs
    generalize hF : forIn (m := Id) st.final (Array.emptyWithCapacity 4) (keepFinal st.best.slot) = F at hf
    generalize forIn (m := Id) st.timers (Array.emptyWithCapacity st.timers.size) (keepTimer st.best.slot) = T
    have i1 : Inv r0 sn ({ st with root := st.best.slot, rootId := st.best.id, slots := S, final := F, timers := T } : State) := by
      refine { ids := h.ids, cids := h.cids, since := h.since, recs := ?_, final := ?_, marks := ?_ }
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
    have g1 : Good r0 sn st ({ st with root := st.best.slot, rootId := st.best.id, slots := S, final := F, timers := T } : State) :=
      ⟨i1, [], by simp, NewOk.nil⟩
    exact good_trans g1 (inv_does _ _ _ _ i1 (vote_other _ _ _ (by decide) (by decide))
      (fun _ => marks_other _ _ _ (by decide)))

/-! ## Finality -/

theorem final_of_among (st : State) (b : Block) (h : Inv r0 sn st) (hm : among st.final b = true) : isFinal sn b := by
  obtain ⟨x, hx, rfl⟩ := among_mem _ _ hm
  exact h.final x hx

theorem inv_armFinal (st0 : State) (b : Block) (now : UInt64) (h : Inv r0 sn st0) (hb : isFinal sn b) :
    Good r0 sn st0 (st0.armFinal b now) := by
  unfold State.armFinal
  simp only [Id.run]
  split
  · rw [← Array.forIn_toList]
    refine forIn_mem (fun s => Good r0 sn st0 s) _ _ _ ?_ (good_refl h)
    intro hh hm s hs
    split
    · rename_i hsame
      have e := same_eq hsame
      have hheld : (⟨b, hh.parent⟩ : Held) ∈ sn.held := by
        rw [← e]; exact (h.about b.slot).2.2.2.2.1 hh hm
      exact good_trans hs (inv_parentReady _ _ _ _ hs.1 (fun _ => Or.inr
        ⟨b, hb, hheld, UInt64.le_refl _, fun x h1 h2 => absurd h2 (UInt64.not_lt.mpr h1)⟩))
    · exact hs
  · exact good_refl h

theorem inv_settle (st0 : State) (b : Block) (now : UInt64) (h : Inv r0 sn st0) : Good r0 sn st0 (st0.settle b now) := by
  unfold State.settle
  dsimp only
  have g := inv_tryRoot st0 h
  split
  · rename_i hm
    exact good_trans g (inv_armFinal _ _ _ g.1 (final_of_among _ _ g.1 hm))
  · exact g

theorem inv_pushFinal (st : State) (b : Block) (h : Inv r0 sn st) (hb : isFinal sn b) :
    Good r0 sn st ({ st with final := st.final.push b } : State) := by
  refine ⟨{ ids := h.ids, cids := h.cids, since := h.since, recs := h.recs, final := ?_, marks := h.marks }, [], by simp, NewOk.nil⟩
  intro x hx
  change x ∈ (st.final.push b).toList at hx
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact h.final x hx
  · exact hb

theorem inv_finalized (st0 : State) (b : Block) (now : UInt64) (h : Inv r0 sn st0) (hb : isFinal sn b) :
    Good r0 sn st0 (st0.finalized b now) := by
  unfold State.finalized
  dsimp only
  have h0 : Good r0 sn st0 (if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0) := by
    split
    · exact good_frame _ _ h rfl rfl rfl rfl rfl
    · exact good_refl h
  generalize (if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0) = st at h0 ⊢
  split
  · exact h0
  · split
    · exact good_trans h0 (inv_settle _ _ _ h0.1)
    · have e1 := inv_pushFinal st b h0.1 hb
      have e2 := inv_wants _ b e1.1
      have e3 := inv_settle _ b now e2.1
      exact good_trans h0 (good_trans (good_trans e1 e2) e3)

/-! ## Certificates -/

theorem inv_spread (st0 : State) (from_ : UInt64) (parents : Array Block) (now : UInt64) (h : Inv r0 sn st0)
    (hp : ∀ q ∈ parents.toList, ReadyAt r0 sn from_ q ∨ from_ = 0) : Good r0 sn st0 (st0.spread from_ parents now) := by
  unfold State.spread
  simp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine (forIn_value (fun p : State × UInt64 => Good r0 sn st0 p.1 ∧ ∀ q ∈ parents.toList, ReadyAt r0 sn p.2 q ∨ p.2 = 0)
    _ (st0, from_) _ ?_ ⟨good_refl h, hp⟩).1
  intro _ p hp
  rw [← Array.forIn_toList]
  have inner := forIn_mem (fun s => Good r0 sn st0 s) parents.toList p.1
    (fun q s => if (!among (s.about p.2).ready q) = true then
        pure (ForInStep.yield (if (p.2 % 4 == 0) = true then s.parentReady p.2 q now
          else s.put { s.about p.2 with ready := (s.about p.2).ready.push q }))
      else pure (ForInStep.yield s))
    (by
      intro q hq s hs
      split
      · show Good r0 sn st0 (if (p.2 % 4 == 0) = true then s.parentReady p.2 q now
          else s.put { s.about p.2 with ready := (s.about p.2).ready.push q })
        split
        · refine good_trans hs (inv_parentReady _ _ _ _ hs.1 (fun hlt => ?_))
          rcases hp.2 q hq with hr | hz
          · exact hr
          · rw [hz] at hlt; exact absurd hlt (by simp [UInt64.lt_iff_toNat_lt])
        · rename_i h4
          have hr := hs.1.about p.2
          refine good_trans hs (inv_put _ _ hs.1 ⟨fun x hx => ?_, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩
            (mono_at s p.2 _ (about_slot _ _) ⟨keep, keep, keep⟩))
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          show ReadyAt r0 sn (s.about p.2).slot x
          rw [about_slot]
          rcases hx with hx | rfl
          · have := hr.1 x hx; rwa [about_slot] at this
          · rcases hp.2 x hq with hr' | hz
            · exact hr'
            · rw [hz] at h4; exact absurd rfl h4
      · exact hs) hp.1
  generalize forIn (m := Id) parents.toList p.1 _ = res at inner ⊢
  show (fun p : State × UInt64 => Good r0 sn st0 p.1 ∧ ∀ q ∈ parents.toList, ReadyAt r0 sn p.2 q ∨ p.2 = 0)
    ((if (!(res.about p.2).skipCert) = true then pure (ForInStep.done (res, p.2)) else pure (ForInStep.yield (res, p.2 + 1)) : Id _).value)
  split
  · exact ⟨inner, hp.2⟩
  · rename_i hsc
    have hsk : (res.about p.2).skipCert = true := by simpa using hsc
    have hrec := (inner.1.about p.2).2.1 hsk
    rw [about_slot] at hrec
    refine ⟨inner, fun q hq => ?_⟩
    by_cases hz : p.2 + 1 = 0
    · right; exact hz
    · left
      rcases hp.2 q hq with hr | h0
      · exact readyAt_step hr hrec.1 hz
      · exact absurd h0 hrec.2

theorem inv_certifiedAbove (st : State) (b : Block) (now floor : UInt64) (h : Inv r0 sn st) (hb : isCertified sn b) :
    Good r0 sn st (st.certifiedAbove b now floor) := by
  unfold State.certifiedAbove
  dsimp only
  split
  · exact good_refl h
  · have g1 := inv_put st { st.about b.slot with certified := (st.about b.slot).certified.push b } h (h.about b.slot)
      (mono_at st b.slot _ (about_slot _ _) ⟨keep, keep, keep⟩)
    have g2 := inv_spread _ (b.slot + 1) ((Array.emptyWithCapacity 1 : Array Block).push b) now g1.1 (by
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
    Good r0 sn st (st.certifiedBlock b now) :=
  inv_certifiedAbove _ _ _ _ h hb

theorem inv_certificate (st0 : State) (kind : UInt8) (slot : UInt64) (id : ByteArray) (now : UInt64)
    (h : Inv r0 sn st0) (hc : (kind, slot, id) ∈ sn.certs) : Good r0 sn st0 (st0.certificate kind slot id now) := by
  unfold State.certificate
  simp only [Id.run]
  have hr := h.about slot
  obtain ⟨q1, q2, q3, q4, _, _⟩ := h.about slot
  rw [about_slot] at q1 q2 q3 q4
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
      · have g := inv_wants st0 ⟨slot, id⟩ h
        exact good_trans g (inv_certifiedBlock _ _ _ g.1 hcert)
      · exact inv_certifiedBlock _ _ _ h hcert
    · split
      · -- 9
        rename_i _ hk
        have hk : kind = 9 := by simpa using hk
        subst hk
        split
        · exact good_refl h
        · have g1 := inv_put st0 { st0.about slot with notarized := (st0.about slot).notarized.push ⟨slot, id⟩ } h
            ⟨hr.1, hr.2.1, fun x hx => by
              simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
              show x.slot = (st0.about slot).slot ∧ _
              rw [about_slot]
              rcases hx with hx | rfl
              · exact q3 x hx
              · exact ⟨rfl, hc⟩, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩
            (mono_at st0 slot _ (about_slot _ _) ⟨keep, keep, keep⟩)
          have g2 := inv_tryFinal _ ⟨slot, id⟩ g1.1 (by rw [put_root]; exact UInt64.not_le.mp hroot)
          have g3 := inv_wants _ ⟨slot, id⟩ g2.1
          have g4 := inv_certifiedBlock _ ⟨slot, id⟩ now g3.1 (Or.inr (Or.inl hc))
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
            have g0 := inv_put st0 { st0.about slot with finalCert := true } h
              ⟨hr.1, hr.2.1, hr.2.2.1, fun _ => by show ∃ i, (7, (st0.about slot).slot, i) ∈ sn.certs; rw [about_slot]; exact ⟨id, hc⟩,
                hr.2.2.2.2.1, hr.2.2.2.2.2⟩
              (mono_at st0 slot _ (about_slot _ _) ⟨keep, keep, keep⟩)
            refine forIn_mem (fun s => Good r0 sn st0 s) _ _ _ ?_ g0
            intro x hx s hs
            obtain ⟨e, h9⟩ := q3 x hx
            exact good_trans hs (inv_finalized _ _ _ hs.1 (Or.inr ⟨⟨id, by rw [e]; exact hc⟩, h9⟩))
        · split
          · -- 8
            rename_i _ _ _ hk
            have hk : kind = 8 := by simpa using hk
            subst hk
            have g := inv_finalized st0 ⟨slot, id⟩ now h (Or.inl hc)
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
              have g1 := inv_put st0 { st0.about slot with skipCert := true } h
                ⟨hr.1, fun _ => by show isSkipped sn (st0.about slot).slot ∧ (st0.about slot).slot ≠ 0; rw [about_slot]; exact ⟨hsk, hnz⟩,
                  hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩
                (mono_at st0 slot _ (about_slot _ _) ⟨keep, keep, keep⟩)
              refine good_trans g1 (inv_spread _ _ _ _ g1.1 (fun q hq => ?_))
              by_cases hz : slot + 1 = 0
              · right; exact hz
              · left; exact readyAt_step (q1 q hq) hsk hz
            · exact good_refl h

/-! ## The other events -/

theorem inv_withSafe (st : State) (slot : UInt64) (safe : Array Block) (h : Inv r0 sn st) : Good r0 sn st (st.withSafe slot safe) := by
  unfold State.withSafe; dsimp only; split
  · have g := inv_put st { st.about slot with safe := safe } h (h.about slot) (mono_at st slot _ (about_slot _ _) ⟨keep, keep, keep⟩)
    exact good_trans g (inv_trySafe _ g.1)
  · exact good_refl h

theorem inv_weigh (st : State) (slot : UInt64) (notar : Array (ByteArray × UInt64)) (skip total : UInt64) (h : Inv r0 sn st) :
    Good r0 sn st (st.weigh slot notar skip total) := by
  unfold State.weigh; dsimp only; split
  · exact good_refl h
  · split
    · have g := inv_withSafe st slot (safeBlocks (st.about slot) slot notar skip total).2.2 h
      exact good_trans g (inv_skipFallbackVote _ _ g.1)
    · exact inv_withSafe _ _ _ h

theorem inv_hold (st : State) (b p : Block) (h : Inv r0 sn st) (hb : (⟨b, p⟩ : Held) ∈ sn.held) : Good r0 sn st (st.hold b p) := by
  unfold State.hold; dsimp only; split
  · exact good_refl h
  · have hr := h.about b.slot
    refine inv_put _ _ h ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, fun x hx => ?_, hr.2.2.2.2.2⟩
      (mono_at st b.slot _ (about_slot _ _) ⟨keep, keep, keep⟩)
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hr.2.2.2.2.1 x hx
    · exact hb

theorem inv_notarizeHeld (st : State) (b p : Block) (h : Inv r0 sn st) (hb : (⟨b, p⟩ : Held) ∈ sn.held) :
    Good r0 sn st (st.notarizeHeld b p) := by
  unfold State.notarizeHeld; dsimp only; split
  · have g := inv_tryNotarize st b p h hb
    exact good_trans g (inv_tryWaiting _ g.1)
  · exact inv_tryNotarize st b p h hb

theorem inv_safeAgain (st : State) (h : Inv r0 sn st) : Good r0 sn st st.safeAgain := by
  unfold State.safeAgain; split
  · exact inv_trySafe _ h
  · exact good_refl h

theorem inv_block (st : State) (b p : Block) (now : UInt64) (h : Inv r0 sn st) (hb : (⟨b, p⟩ : Held) ∈ sn.held) :
    Good r0 sn st (st.block b p now) := by
  unfold State.block; split
  · exact good_refl h
  · have g1 := inv_hold st b p h hb
    have g2 := inv_notarizeHeld _ b p g1.1 hb
    have g3 := inv_safeAgain _ g2.1
    have g4 := inv_settle _ b now g3.1
    exact good_trans g1 (good_trans g2 (good_trans g3 g4))

theorem inv_tick (st : State) (now : UInt64) (h : Inv r0 sn st) : Good r0 sn st (st.tick now) := by
  rw [tick_eq]
  generalize forIn (m := Id) st.timers (Array.emptyWithCapacity st.timers.size) (laterStep now) = later
  refine forIn_value (fun s => Good r0 sn st s) _ _ _ ?_ (good_frame _ _ h rfl rfl rfl rfl rfl)
  intro t s hs
  show Good r0 sn st (tickStep now t s).value
  unfold tickStep
  split
  · exact good_trans hs (inv_skipWindow _ _ hs.1)
  · exact hs

theorem inv_stall (st : State) (f : UInt64) (h : Inv r0 sn st) : Good r0 sn st (st.stall f) := by
  unfold State.stall; split
  · exact good_refl h
  · exact good_frame _ _ h rfl rfl rfl rfl rfl

theorem inv_apply (st : State) (e : Event) (h : Inv r0 (sn.add e) st) : Good r0 (sn.add e) st (e.apply st) := by
  cases e with
  | block b p now => exact inv_block _ _ _ _ h (by simp [Seen.add])
  | certificate k s id now => exact inv_certificate _ _ _ _ _ h (by simp [Seen.add])
  | weigh s notar skip total => exact inv_weigh _ _ _ _ _ h
  | stall f => exact inv_stall _ _ h
  | tick now => exact inv_tick _ _ h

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
  · exact Or.inr ⟨x, final_mono hle hf, hle.2 _ hh, hle', fun y h1 h2 => skipped_mono hle (hx y h1 h2)⟩

theorem rec_seen {a b : Seen} (hle : a.le b) {acts : List Act} {r : Slot} (h : RecOk r0 a acts r) : RecOk r0 b acts r := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun p hp => readyAt_mono hle (h1 p hp), fun hs => ?_, fun x hx => ?_, fun hf => ?_, fun x hx => hle.2 _ (h5 x hx), h6⟩
  · exact ⟨skipped_mono hle (h2 hs).1, (h2 hs).2⟩
  · exact ⟨(h3 x hx).1, hle.1 _ (h3 x hx).2⟩
  · obtain ⟨id, h⟩ := h4 hf; exact ⟨id, hle.1 _ h⟩

theorem inv_seen {a b : Seen} {st : State} (h : Inv r0 a st) (hle : a.le b)
    (hids : ∀ x ∈ b.held, x.block.id.size ≠ 0 ∧ x.parent.id.size ≠ 0)
    (hcids : ∀ c ∈ b.certs, c.1 = 9 → c.2.2.size ≠ 0) : Inv r0 b st :=
  { ids := hids, cids := hcids, since := h.since, recs := fun r hr => rec_seen hle (h.recs r hr),
    final := fun x hx => final_mono hle (h.final x hx), marks := h.marks }

theorem le_add (sn : Seen) (e : Event) : sn.le (sn.add e) := by
  cases e with
  | block b p now => exact ⟨fun c hc => hc, fun h hh => List.mem_cons_of_mem _ hh⟩
  | certificate k s id now => exact ⟨fun c hc => List.mem_cons_of_mem _ hc, fun h hh => hh⟩
  | weigh => exact ⟨fun c hc => hc, fun h hh => hh⟩
  | stall => exact ⟨fun c hc => hc, fun h hh => hh⟩
  | tick => exact ⟨fun c hc => hc, fun h hh => hh⟩

theorem ids_add (sn : Seen) (e : Event) (h : ∀ x ∈ sn.held, x.block.id.size ≠ 0 ∧ x.parent.id.size ≠ 0)
    (he : e.ids) : ∀ x ∈ (sn.add e).held, x.block.id.size ≠ 0 ∧ x.parent.id.size ≠ 0 := by
  cases e with
  | block b p now =>
    intro x hx
    simp only [Seen.add, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact he
    · exact h x hx
  | _ => exact h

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
    have h1 : Inv r0 (sn.add e) st := inv_seen h (le_add sn e) (ids_add sn e h.ids (hids e (by simp))) (cids_add sn e h.cids (hids e (by simp)))
    exact ih (sn.add e) _ (inv_apply st e h1).1 (fun x hx => hids x (by simp [hx]))

theorem inv_start (root : Block) (T now : UInt64) : Inv root Seen.none (start root T now) := by
  unfold start
  dsimp only
  have h0 : Inv root Seen.none (⟨root.slot, Array.emptyWithCapacity 64, Array.emptyWithCapacity 4, Array.emptyWithCapacity 24,
      0, T, 0, Array.emptyWithCapacity 8, false, 0, root.id⟩ : State) :=
    { ids := (by simp [Seen.none]), cids := (by simp [Seen.none]), since := rfl, recs := (by simp), final := (by simp), marks := (by simp) }
  refine (inv_parentReady _ _ _ _ h0 (fun hlt => Or.inl ⟨Or.inr rfl, hlt, fun x h1 h2 => ?_⟩)).1
  have hz : root.slot + 1 ≠ 0 := by
    intro hz; change root.slot < root.slot + 1 at hlt; rw [hz] at hlt
    exact absurd hlt (by simp [UInt64.lt_iff_toNat_lt])
  exact absurd h1 (UInt64.not_lt.mpr (le_of_lt_succ _ _ hz h2))

/-- **`Voter` refines Algorithm 1.** From `start`, after any events `es`, the next event `e` only appends
to the acts, and every vote it appends meets the guard of its kind (`VoteOk`), given the certificates and
blocks seen up to and including `e` and the votes cast before it. Block ids are assumed not empty. -/
theorem votes_refine (root : Block) (T now : UInt64) (es : List Event) (e : Event) (hids : ∀ x ∈ es ++ [e], x.ids) :
    let st := run (start root T now) es
    ∃ l, (e.apply st).acts.toList = st.acts.toList ++ l ∧ NewOk root (seenOf (es ++ [e])) st.acts.toList l := by
  intro st
  have h := inv_run root Seen.none _ es (inv_start root T now) (fun x hx => hids x (by simp [hx]))
  have h1 := inv_seen h (le_add _ e) (ids_add _ e h.ids (hids e (by simp))) (cids_add _ e h.cids (hids e (by simp)))
  have g := inv_apply st e h1
  have e1 : seenOf (es ++ [e]) = (es.foldl Seen.add Seen.none).add e := by
    simp [seenOf, List.foldl_append]
  rw [e1]
  exact g.2

/-- What `start` casts (nothing, in fact) meets the guard as well. -/
theorem votes_refine_start (root : Block) (T now : UInt64) :
    NewOk root Seen.none [] (start root T now).acts.toList := by
  unfold start
  dsimp only
  have h0 : Inv root Seen.none (⟨root.slot, Array.emptyWithCapacity 64, Array.emptyWithCapacity 4, Array.emptyWithCapacity 24,
      0, T, 0, Array.emptyWithCapacity 8, false, 0, root.id⟩ : State) :=
    { ids := (by simp [Seen.none]), cids := (by simp [Seen.none]), since := rfl, recs := (by simp), final := (by simp), marks := (by simp) }
  have g := inv_parentReady _ (root.slot + 1) root now h0 (fun hlt => Or.inl ⟨Or.inr rfl, hlt, fun x h1 h2 => by
    have hz : root.slot + 1 ≠ 0 := by
      intro hz; change root.slot < root.slot + 1 at hlt; rw [hz] at hlt
      exact absurd hlt (by simp [UInt64.lt_iff_toNat_lt])
    exact absurd h1 (UInt64.not_lt.mpr (le_of_lt_succ _ _ hz h2))⟩)
  obtain ⟨l, el, nl⟩ := g.2
  rw [el]
  simpa using nl

end Voter
