import Proofs.VoterLive

/-!
# `Voter`'s deadline rules on an endless run

The rules of `LHonest` about deadlines (`start`, `ready`, `final`, `readyOf`), proven of `Voter`'s code
on an endless run (`Voter.Stream.Run`).
-/

namespace Voter.Stream

open Voter

/-! The steps of the proof, apart from the four rules (other files of the stream name theirs alike). -/
namespace Dl

/-! ## Windows -/

theorem first_toNat (s : UInt64) : (first s).toNat = s.toNat - s.toNat % 4 := by
  unfold first
  have h4 : (s % 4).toNat ≤ s.toNat := by simp [UInt64.toNat_mod]; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h4)]
  simp [UInt64.toNat_mod]

theorem first_le (s : UInt64) : first s ≤ s := by
  rw [UInt64.le_iff_toNat_le, first_toNat]; omega

/-- The slots of `s`'s window from `s` on. -/
theorem win_cases {s k : UInt64} (h1 : first k = first s) (h2 : s ≤ k) :
    k = s ∨ (s % 4 ≤ 2 ∧ k = s + 1) ∨ (s % 4 ≤ 1 ∧ k = s + 2) ∨ (s % 4 = 0 ∧ k = s + 3) := by
  have e := congrArg UInt64.toNat h1
  rw [first_toNat, first_toNat] at e
  have hk := UInt64.le_iff_toNat_le.mp h2
  have hs : s.toNat < 18446744073709551616 := s.toNat_lt
  have hkk : k.toNat < 18446744073709551616 := k.toNat_lt
  have m1 : ∀ n : Nat, (s % 4 ≤ n.toUInt64 ↔ s.toNat % 4 ≤ n) → True := fun _ _ => trivial
  clear m1
  have le2 : s % 4 ≤ 2 ↔ s.toNat % 4 ≤ 2 := by rw [UInt64.le_iff_toNat_le]; simp [UInt64.toNat_mod]
  have le1 : s % 4 ≤ 1 ↔ s.toNat % 4 ≤ 1 := by rw [UInt64.le_iff_toNat_le]; simp [UInt64.toNat_mod]
  have eq0 : s % 4 = 0 ↔ s.toNat % 4 = 0 := by
    constructor
    · intro h; have := congrArg UInt64.toNat h; simpa [UInt64.toNat_mod] using this
    · intro h; apply UInt64.toNat_inj.mp; simpa [UInt64.toNat_mod] using h
  rcases (by omega : k.toNat = s.toNat ∨ k.toNat = s.toNat + 1 ∨ k.toNat = s.toNat + 2 ∨ k.toNat = s.toNat + 3) with h | h | h | h
  · left; exact UInt64.toNat_inj.mp h
  · right; left; refine ⟨le2.mpr (by omega), UInt64.toNat_inj.mp ?_⟩
    rw [UInt64.toNat_add]; simp; omega
  · right; right; left; refine ⟨le1.mpr (by omega), UInt64.toNat_inj.mp ?_⟩
    rw [UInt64.toNat_add]; simp; omega
  · right; right; right; refine ⟨eq0.mpr (by omega), UInt64.toNat_inj.mp ?_⟩
    rw [UInt64.toNat_add]; simp; omega

/-- Every slot of `w`'s window from `w` on has a deadline in `st`, or is at or below its root. -/
def Win (st : State) (w : UInt64) : Prop :=
  ∀ k, first k = first w → w ≤ k → (∃ t ∈ st.timers.toList, t.slot = k) ∨ k ≤ st.root

theorem arm_win (ts : Array Timer) (slot start T : UInt64) :
    ∀ k, first k = first slot → slot ≤ k → ∃ t ∈ (arm ts slot start T).toList, t.slot = k := by
  intro k h1 h2
  obtain ⟨_, a0, a1, a2, a3⟩ := arm_deadlines ts slot start T
  rcases win_cases h1 h2 with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact ⟨_, a0, rfl⟩
  · exact ⟨_, a1 h, rfl⟩
  · exact ⟨_, a2 h, rfl⟩
  · exact ⟨_, a3 h, rfl⟩

theorem first_first (s : UInt64) : first (first s) = first s := (first_mod s).2

theorem win_first (st : State) (x : UInt64) : Win st (first x) ↔
    ∀ k, first k = first x → (∃ t ∈ st.timers.toList, t.slot = k) ∨ k ≤ st.root := by
  constructor
  · intro h k hk
    refine h k (by rw [hk, first_first]) ?_
    rw [← hk]; exact first_le k
  · intro h k hk _; exact h k (by rw [hk, first_first])

/-! ## Small facts about records -/

theorem among_iff (bs : Array Block) (b : Block) : among bs b = true ↔ b ∈ bs.toList := by
  constructor
  · intro h; obtain ⟨x, hx, rfl⟩ := among_mem _ _ h; exact hx
  · intro h; rw [among_eq, List.any_eq_true]; exact ⟨b, h, by simp [Block.same]⟩

theorem holds_eq (r : Slot) (b : Block) : r.holds b = r.held.toList.any (fun h => h.block.same b) := by
  unfold Slot.holds
  rw [← Array.forIn_toList]
  induction r.held.toList with
  | nil => simp
  | cons x rest ih =>
    by_cases hx : x.block.same b = true
    · simp [hx]
    · have hb : x.block.same b = false := by simpa using hx
      simp [hb] at ih ⊢
      exact ih

theorem holds_iff (r : Slot) (b : Block) : r.holds b = true ↔ ∃ h ∈ r.held.toList, h.block = b := by
  rw [holds_eq, List.any_eq_true]
  constructor
  · rintro ⟨h, hh, e⟩; exact ⟨h, hh, same_eq e⟩
  · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, by simp [Block.same]⟩

/-- No two records of one slot: the records are kept in order of slot. -/
def Uniq (st : State) : Prop := (st.slots.toList.map Slot.slot).Pairwise (· < ·)

/-- Every block held here was built on a block with an id, and is held in its own slot's record. -/
def HeldOk (st : State) : Prop :=
  ∀ r ∈ st.slots.toList, ∀ h ∈ r.held.toList, h.parent.id.size ≠ 0 ∧ h.block.slot = r.slot

def Good0 (st : State) : Prop := HeldOk st ∧ Uniq st

theorem find_uniq (l : List Slot) (hn : (l.map Slot.slot).Nodup) (r : Slot) (hr : r ∈ l) :
    l.find? (fun s => s.slot == r.slot) = some r := by
  induction l with
  | nil => simp at hr
  | cons s rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.mp hr with rfl | hr
    · simp
    · have hne : s.slot ≠ r.slot := fun e => hn.1 ⟨r, hr, e.symm⟩
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact ih hn.2 hr

theorem uniq_nodup {st : State} (hu : Uniq st) : (st.slots.toList.map Slot.slot).Nodup :=
  hu.imp (fun h e => by rw [e] at h; exact UInt64.lt_irrefl _ h)

theorem about_of_mem {st : State} (hu : Uniq st) {r : Slot} (hr : r ∈ st.slots.toList) : st.about r.slot = r := by
  rw [about_eq, find_uniq _ (uniq_nodup hu) r hr]; rfl

theorem uniq_putList (r : Slot) (l : List Slot) (hn : (l.map Slot.slot).Pairwise (· < ·)) :
    ((putList r l).map Slot.slot).Pairwise (· < ·) := by
  induction l with
  | nil => simp [putList]
  | cons s rest ih =>
    simp only [List.map_cons, List.pairwise_cons] at hn
    by_cases hge : s.slot ≥ r.slot
    · simp only [putList, hge, ite_true, List.map_cons, List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro a hm
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
        obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
        have hne : y.slot ≠ r.slot := by simpa using hy2
        have hle : r.slot ≤ y.slot := by
          rcases List.mem_cons.mp hy1 with rfl | hy1
          · exact hge
          · exact UInt64.le_trans hge (UInt64.le_of_lt (hn.1 _ (List.mem_map_of_mem hy1)))
        rcases UInt64.lt_or_eq_of_le hle with h | h
        · exact h
        · exact absurd h.symm hne
      · have hs : ((s :: rest).filter (fun x => x.slot != r.slot)).Sublist (s :: rest) := List.filter_sublist
        exact List.Pairwise.sublist (hs.map _) (by simp only [List.map_cons, List.pairwise_cons]; exact hn)
    · simp only [putList, hge, ite_false, List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih hn.2⟩
      intro a hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      rcases mem_putList r rest y hy with rfl | hy
      · exact UInt64.not_le.mp hge
      · exact hn.1 _ (List.mem_map_of_mem hy)

theorem uniq_put {st : State} (h : Uniq st) (r : Slot) : Uniq (st.put r) := by
  unfold Uniq; rw [put_slots]; exact uniq_putList r _ h

theorem held_put {st : State} (h : HeldOk st) (r : Slot)
    (hr : ∀ x ∈ r.held.toList, x.parent.id.size ≠ 0 ∧ x.block.slot = r.slot) :
    HeldOk (st.put r) := by
  intro y hy x hx
  rcases mem_put st r y hy with rfl | hy
  · exact hr x hx
  · exact h y hy x hx

/-- What a record of a later step still has of an earlier one. -/
structure SlotLe (r s : Slot) : Prop where
  ready : ∀ q ∈ r.ready.toList, q ∈ s.ready.toList
  skipCert : r.skipCert = true → s.skipCert = true
  finalCert : r.finalCert = true → s.finalCert = true
  notarized : ∀ q ∈ r.notarized.toList, q ∈ s.notarized.toList
  held : ∀ h ∈ r.held.toList, h ∈ s.held.toList

theorem SlotLe.refl (r : Slot) : SlotLe r r := ⟨fun _ h => h, id, id, fun _ h => h, fun _ h => h⟩

theorem SlotLe.trans {r s u : Slot} (h1 : SlotLe r s) (h2 : SlotLe s u) : SlotLe r u :=
  ⟨fun q h => h2.ready q (h1.ready q h), fun h => h2.skipCert (h1.skipCert h), fun h => h2.finalCert (h1.finalCert h),
    fun q h => h2.notarized q (h1.notarized q h), fun q h => h2.held q (h1.held q h)⟩

/-! ## Where deadlines, votes and readiness come from, over one step of the rules -/

/-- Something in `a` (or, for deadlines, in `b`) from which the window starting at `w` has, or had, its
deadlines: a slot of it voted in; a block of it found safe (so a slot of it voted in); a deadline of it; a
deadline set by its first slot; all its deadlines in `b`; the first window; its first slot ready. -/
def ProvW (a b : State) (w : UInt64) : Prop :=
  (∃ y, first y = w ∧ (a.about y).any = true) ∨
  (∃ y, ∃ q ∈ (a.about y).safe.toList, first q.slot = w) ∨
  (∃ t ∈ a.timers.toList, first t.slot = w) ∨
  (∃ t ∈ b.timers.toList, first t.slot = w) ∨
  (∃ t ∈ a.timers.toList, t.ready = w) ∨
  Win b w ∨ w = 0 ∨
  (a.root < w ∧ ∃ q, q ∈ (a.about w).ready.toList)

/-- One step of the rules: the root does not go back; a deadline goes only when the root passes it; a
deadline, a vote, a readiness, a block found safe, the highest ready slot, each new one has where it comes
from; the records from the root on keep what they knew; the final blocks after the root stay. -/
structure Ext (a b : State) : Prop where
  root : a.root ≤ b.root
  narrow : ∀ t ∈ a.timers.toList, t ∈ b.timers.toList ∨ t.slot ≤ b.root
  timers : ∀ t ∈ b.timers.toList, t ∈ a.timers.toList ∨ (Win b t.ready ∧ first t.slot = first t.ready ∧ t.ready ≤ t.slot)
  ready : ∀ x q, x % 4 = 0 → b.root < x → q ∈ (b.about x).ready.toList →
    q ∈ (a.about x).ready.toList ∨ Win b x ∨ ∃ t ∈ a.timers.toList, t.ready = x
  any : ∀ x, (b.about x).any = true → (a.about x).any = true ∨ ProvW a b (first x)
  acts : ∃ l, b.acts.toList = a.acts.toList ++ l ∧ ∀ v ∈ l, (v.kind = 1 ∨ v.kind = 3) → ProvW a b (first v.slot)
  safe : ∀ y, ∀ q ∈ (b.about y).safe.toList, (∃ y', q ∈ (a.about y').safe.toList) ∨ ProvW a b (first q.slot)
  high : b.highest = a.highest ∨ (∃ t ∈ a.timers.toList, t.ready = b.highest) ∨
    (∃ t ∈ b.timers.toList, t.ready = b.highest) ∨ b.highest ≤ b.root
  recs : ∀ x, b.root ≤ x → SlotLe (a.about x) (b.about x)
  final : ∀ fb ∈ a.final.toList, b.root < fb.slot → fb ∈ b.final.toList
  rootId : b.root = a.root → b.rootId = a.rootId
  hmono : a.highest ≤ b.highest

/-- A step from a state whose records are one per slot and whose held blocks have parents with ids. -/
def Step (a b : State) : Prop := Good0 a → Ext a b ∧ Good0 b

theorem win_mono {c b : State} (hr : c.root ≤ b.root) (hn : ∀ t ∈ c.timers.toList, t ∈ b.timers.toList ∨ t.slot ≤ b.root)
    {w : UInt64} (h : Win c w) : Win b w := by
  intro k h1 h2
  rcases h k h1 h2 with ⟨t, ht, e⟩ | h
  · rcases hn t ht with h' | h'
    · exact Or.inl ⟨t, h', e⟩
    · exact Or.inr (e ▸ h')
  · exact Or.inr (UInt64.le_trans h hr)

/-- A deadline of the window in a middle state: from the first state, still there, or all of the window covered. -/
theorem timer_case {a c b : State} (hac : Ext a c) (hcb : Ext c b) {w : UInt64} (hw : first w = w)
    {t : Timer} (ht : t ∈ c.timers.toList) (hf : first t.slot = w) :
    t ∈ a.timers.toList ∨ t ∈ b.timers.toList ∨ Win b w := by
  rcases hcb.narrow t ht with h | h
  · exact Or.inr (Or.inl h)
  · rcases hac.timers t ht with h' | ⟨hwin, hf2, hle⟩
    · exact Or.inl h'
    · right; right
      intro k hk hwk
      by_cases hr : t.ready ≤ k
      · exact win_mono hcb.root hcb.narrow hwin k (by rw [hk, hw, ← hf, hf2]) hr
      · exact Or.inr (UInt64.le_trans (UInt64.le_of_lt (UInt64.not_le.mp hr)) (UInt64.le_trans hle h))

theorem prov_left {a c b : State} (hac : Ext a c) (hcb : Ext c b) {w : UInt64} (hw : first w = w)
    (h : ProvW a c w) : ProvW a b w := by
  rcases h with h | h | h | ⟨t, ht, hf⟩ | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · rcases timer_case hac hcb hw ht hf with h | h | h
    · exact Or.inr (Or.inr (Or.inl ⟨t, h, hf⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, h, hf⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (win_mono hcb.root hcb.narrow h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

theorem prov_right {a c b : State} (hac : Ext a c) (hcb : Ext c b) {w : UInt64} (hw : first w = w)
    (h : ProvW c b w) : ProvW a b w := by
  have W : Win b w → ProvW a b w := fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  rcases h with ⟨y, hy, ha⟩ | ⟨y, q, hq, hf⟩ | ⟨t, ht, hf⟩ | h | ⟨t, ht, hr⟩ | h | h | ⟨hlt, q, hq⟩
  · rcases hac.any y ha with h | h
    · exact Or.inl ⟨y, hy, h⟩
    · rw [hy] at h; exact prov_left hac hcb hw h
  · rcases hac.safe y q hq with ⟨y', h⟩ | h
    · exact Or.inr (Or.inl ⟨y', q, h, hf⟩)
    · rw [hf] at h; exact prov_left hac hcb hw h
  · rcases timer_case hac hcb hw ht hf with h | h | h
    · exact Or.inr (Or.inr (Or.inl ⟨t, h, hf⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, h, hf⟩)))
    · exact W h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases hac.timers t ht with h | ⟨hwin, _, _⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, h, hr⟩))))
    · rw [hr] at hwin; exact W (win_mono hcb.root hcb.narrow hwin)
  · exact W h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · have h0 : w % 4 = 0 := by
      apply UInt64.toNat_inj.mp; rw [← hw]; simp [UInt64.toNat_mod, (first_mod w).1]
    rcases hac.ready w q h0 hlt hq with h | h | ⟨t, ht, hr⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨UInt64.lt_of_le_of_lt hac.root hlt, q, h⟩)))))) 
    · exact W (win_mono hcb.root hcb.narrow h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, hr⟩))))

theorem ext_trans {a c b : State} (h1 : Ext a c) (h2 : Ext c b) : Ext a b where
  root := UInt64.le_trans h1.root h2.root
  narrow t ht := by
    rcases h1.narrow t ht with h | h
    · exact h2.narrow t h
    · exact Or.inr (UInt64.le_trans h h2.root)
  timers t ht := by
    rcases h2.timers t ht with h | ⟨hw, hf, hle⟩
    · rcases h1.timers t h with h' | ⟨hw', hf', hle'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨win_mono h2.root h2.narrow hw', hf', hle'⟩
    · exact Or.inr ⟨hw, hf, hle⟩
  ready x q h0 hlt hq := by
    rcases h2.ready x q h0 hlt hq with h | h | ⟨t, ht, hr⟩
    · rcases h1.ready x q h0 (UInt64.lt_of_le_of_lt h2.root hlt) h with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl (win_mono h2.root h2.narrow h'))
      · exact Or.inr (Or.inr h')
    · exact Or.inr (Or.inl h)
    · rcases h1.timers t ht with h' | ⟨hw, _, _⟩
      · exact Or.inr (Or.inr ⟨t, h', hr⟩)
      · rw [hr] at hw; exact Or.inr (Or.inl (win_mono h2.root h2.narrow hw))
  any x hx := by
    rcases h2.any x hx with h | h
    · rcases h1.any x h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (prov_left h1 h2 (first_first x) h')
    · exact Or.inr (prov_right h1 h2 (first_first x) h)
  acts := by
    obtain ⟨l1, e1, p1⟩ := h1.acts
    obtain ⟨l2, e2, p2⟩ := h2.acts
    refine ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc], fun v hv hk => ?_⟩
    rcases List.mem_append.mp hv with hv | hv
    · exact prov_left h1 h2 (first_first _) (p1 v hv hk)
    · exact prov_right h1 h2 (first_first _) (p2 v hv hk)
  safe y q hq := by
    rcases h2.safe y q hq with ⟨y', h⟩ | h
    · rcases h1.safe y' q h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (prov_left h1 h2 (first_first _) h')
    · exact Or.inr (prov_right h1 h2 (first_first _) h)
  high := by
    rcases h2.high with e | ⟨t, ht, hr⟩ | h | h
    · rw [e]
      rcases h1.high with e' | ⟨t, ht, hr⟩ | ⟨t, ht, hr⟩ | h
      · exact Or.inl e'
      · exact Or.inr (Or.inl ⟨t, ht, hr⟩)
      · rcases h2.narrow t ht with h' | h'
        · exact Or.inr (Or.inr (Or.inl ⟨t, h', hr⟩))
        · rcases h1.timers t ht with h'' | ⟨_, _, hle⟩
          · exact Or.inr (Or.inl ⟨t, h'', hr⟩)
          · exact Or.inr (Or.inr (Or.inr (by rw [← hr]; exact UInt64.le_trans hle h')))
      · exact Or.inr (Or.inr (Or.inr (UInt64.le_trans h h2.root)))
    · rcases h1.timers t ht with h' | ⟨_, _, hle⟩
      · exact Or.inr (Or.inl ⟨t, h', hr⟩)
      · rcases h2.narrow t ht with h'' | h''
        · exact Or.inr (Or.inr (Or.inl ⟨t, h'', hr⟩))
        · exact Or.inr (Or.inr (Or.inr (by rw [← hr]; exact UInt64.le_trans hle h'')))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  recs x hx := SlotLe.trans (h1.recs x (UInt64.le_trans h2.root hx)) (h2.recs x hx)
  final fb hf hlt := h2.final fb (h1.final fb hf (UInt64.lt_of_le_of_lt h2.root hlt)) hlt
  rootId e := by
    have e1 : c.root = a.root := UInt64.le_antisymm (e ▸ h2.root) h1.root
    have e2 : b.root = c.root := by rw [e, e1]
    rw [h2.rootId e2, h1.rootId e1]
  hmono := UInt64.le_trans h1.hmono h2.hmono

theorem ext_refl (a : State) : Ext a a where
  root := UInt64.le_refl _
  narrow t ht := Or.inl ht
  timers t ht := Or.inl ht
  ready _ q _ _ hq := Or.inl hq
  any _ h := Or.inl h
  acts := ⟨[], by simp, by simp⟩
  safe y q hq := Or.inl ⟨y, hq⟩
  high := Or.inl rfl
  recs _ _ := SlotLe.refl _
  final _ h _ := h
  rootId _ := rfl
  hmono := UInt64.le_refl _

theorem step_refl (a : State) : Step a a := fun h => ⟨ext_refl a, h⟩

theorem step_trans {a c b : State} (h1 : Step a c) (h2 : Step c b) : Step a b := fun h => by
  obtain ⟨e1, g1⟩ := h1 h
  obtain ⟨e2, g2⟩ := h2 g1
  exact ⟨ext_trans e1 e2, g2⟩

/-! ## The steps every rule is made of -/

theorem put_highest (st : State) (r : Slot) : (st.put r).highest = st.highest := by
  unfold State.put; simp only [Id.run]
  generalize forIn (m := Id) st.slots _ _ = res
  rcases res with ⟨a, b⟩
  cases b <;> rfl

theorem about_put (st : State) (r : Slot) (x : UInt64) : (st.put r).about x = if x = r.slot then r else st.about x := by
  split
  · rename_i h; subst h; exact put_about_same _ _
  · rename_i h; exact put_about_other _ _ _ h

theorem does_highest (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) : (st.does k s id).highest = st.highest := by
  unfold State.does; split <;> rfl
theorem does_final (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) : (st.does k s id).final = st.final := by
  unfold State.does; split <;> rfl
theorem does_rootId (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) : (st.does k s id).rootId = st.rootId := by
  unfold State.does; split <;> rfl
theorem does_acts (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) :
    (st.does k s id).acts.toList = st.acts.toList ∨ (st.does k s id).acts.toList = st.acts.toList ++ [⟨k, s, id⟩] := by
  unfold State.does; split
  · left; rfl
  · right; simp

theorem good0_slots {a b : State} (hs : b.slots = a.slots) (g : Good0 a) : Good0 b :=
  ⟨fun r hr => g.1 r (hs ▸ hr), by unfold Uniq; rw [hs]; exact g.2⟩

theorem ext_frame {a b : State} (hr : b.root = a.root) (ht : b.timers = a.timers) (hs : b.slots = a.slots)
    (ha : b.acts = a.acts) (hh : b.highest = a.highest) (hf : b.final = a.final) (hi : b.rootId = a.rootId) : Ext a b where
  root := by rw [hr]; exact UInt64.le_refl _
  narrow t h := Or.inl (by rw [ht]; exact h)
  timers t h := Or.inl (by rw [ht] at h; exact h)
  ready x q _ _ hq := Or.inl (by rw [about_of_slots hs] at hq; exact hq)
  any x h := Or.inl (by rw [about_of_slots hs] at h; exact h)
  acts := ⟨[], by rw [ha]; simp, by simp⟩
  safe y q hq := Or.inl ⟨y, by rw [about_of_slots hs] at hq; exact hq⟩
  high := Or.inl hh
  recs x _ := by rw [about_of_slots hs]; exact SlotLe.refl _
  final fb h _ := by rw [hf]; exact h
  rootId _ := hi
  hmono := by rw [hh]; exact UInt64.le_refl _

theorem step_frame {a b : State} (hr : b.root = a.root) (ht : b.timers = a.timers) (hs : b.slots = a.slots)
    (ha : b.acts = a.acts) (hh : b.highest = a.highest) (hf : b.final = a.final) (hi : b.rootId = a.rootId) : Step a b :=
  fun g => ⟨ext_frame hr ht hs ha hh hf hi, good0_slots hs g⟩

theorem ext_put (a : State) (r : Slot) (hle : SlotLe (a.about r.slot) r)
    (hany : r.any = true → (a.about r.slot).any = true ∨ ProvW a (a.put r) (first r.slot))
    (hsafe : ∀ q ∈ r.safe.toList, (∃ y', q ∈ (a.about y').safe.toList) ∨ ProvW a (a.put r) (first q.slot))
    (hready : r.slot % 4 = 0 → a.root < r.slot → ∀ q ∈ r.ready.toList,
      q ∈ (a.about r.slot).ready.toList ∨ Win (a.put r) r.slot ∨ ∃ t ∈ a.timers.toList, t.ready = r.slot) :
    Ext a (a.put r) where
  root := by rw [put_root]; exact UInt64.le_refl _
  narrow t h := Or.inl (by rw [put_timers]; exact h)
  timers t h := Or.inl (by rw [put_timers] at h; exact h)
  ready x q h0 hlt hq := by
    by_cases hx : x = r.slot
    · subst hx; rw [put_about_same] at hq; rw [put_root] at hlt; exact hready h0 hlt q hq
    · rw [put_about_other _ _ _ hx] at hq; exact Or.inl hq
  any x h := by
    by_cases hx : x = r.slot
    · subst hx; rw [put_about_same] at h; exact hany h
    · rw [put_about_other _ _ _ hx] at h; exact Or.inl h
  acts := ⟨[], by rw [put_acts]; simp, by simp⟩
  safe y q hq := by
    by_cases hy : y = r.slot
    · subst hy; rw [put_about_same] at hq; exact hsafe q hq
    · rw [put_about_other _ _ _ hy] at hq; exact Or.inl ⟨y, hq⟩
  high := Or.inl (put_highest _ _)
  recs x _ := by
    by_cases hx : x = r.slot
    · subst hx; rw [put_about_same]; exact hle
    · rw [put_about_other _ _ _ hx]; exact SlotLe.refl _
  final fb h _ := by rw [put_final]; exact h
  rootId _ := put_rootId _ _
  hmono := by rw [put_highest]; exact UInt64.le_refl _

theorem held_with {a : State} (h : HeldOk a) (x : UInt64) :
    ∀ hh ∈ (a.about x).held.toList, hh.parent.id.size ≠ 0 ∧ hh.block.slot = (a.about x).slot := by
  intro hh hm
  rcases about_mem a x with e | e
  · rw [e] at hm; simp [blank] at hm
  · exact h _ e hh hm

theorem held_about {a : State} (h : HeldOk a) (x : UInt64) : ∀ hh ∈ (a.about x).held.toList, hh.parent.id.size ≠ 0 :=
  fun hh hm => (held_with h x hh hm).1

theorem step_put (a : State) (r : Slot) (hle : SlotLe (a.about r.slot) r)
    (hany : r.any = true → (a.about r.slot).any = true ∨ ProvW a (a.put r) (first r.slot))
    (hsafe : ∀ q ∈ r.safe.toList, (∃ y', q ∈ (a.about y').safe.toList) ∨ ProvW a (a.put r) (first q.slot))
    (hready : r.slot % 4 = 0 → a.root < r.slot → ∀ q ∈ r.ready.toList,
      q ∈ (a.about r.slot).ready.toList ∨ Win (a.put r) r.slot ∨ ∃ t ∈ a.timers.toList, t.ready = r.slot)
    (hheld : ∀ h ∈ r.held.toList, h ∈ (a.about r.slot).held.toList ∨ (h.parent.id.size ≠ 0 ∧ h.block.slot = r.slot)) :
    Step a (a.put r) :=
  fun g => ⟨ext_put a r hle hany hsafe hready, held_put g.1 r (fun h hm => by
    rcases hheld h hm with h' | h'
    · obtain ⟨a1, a2⟩ := held_with g.1 _ h h'
      exact ⟨a1, by rw [a2, about_slot]⟩
    · exact h'), uniq_put g.2 r⟩

/-- A record put in that changes none of the votes, the blocks found safe or ready, the blocks held. -/
theorem step_put_plain (a : State) (r : Slot) (hle : SlotLe (a.about r.slot) r)
    (hv : r.voted = (a.about r.slot).voted) (hk : r.skipped = (a.about r.slot).skipped)
    (hs : r.safe = (a.about r.slot).safe) (hr : r.ready = (a.about r.slot).ready) (hh : r.held = (a.about r.slot).held) :
    Step a (a.put r) :=
  step_put a r hle (fun h => Or.inl (by unfold Slot.any at h ⊢; rw [hv, hk] at h; exact h))
    (fun q hq => Or.inl ⟨r.slot, by rw [hs] at hq; exact hq⟩) (fun _ _ q hq => Or.inl (by rw [hr] at hq; exact hq))
    (fun h hm => Or.inl (by rw [hh] at hm; exact hm))

theorem ext_does (a : State) (k : UInt8) (s : UInt64) (id : ByteArray)
    (hp : (k = 1 ∨ k = 3) → ProvW a (a.does k s id) (first s)) : Ext a (a.does k s id) where
  root := by rw [does_root]; exact UInt64.le_refl _
  narrow t h := Or.inl (by rw [does_timers]; exact h)
  timers t h := Or.inl (by rw [does_timers] at h; exact h)
  ready x q _ _ hq := Or.inl (by rw [does_about] at hq; exact hq)
  any x h := Or.inl (by rw [does_about] at h; exact h)
  acts := by
    rcases does_acts a k s id with e | e
    · exact ⟨[], by rw [e]; simp, by simp⟩
    · refine ⟨[⟨k, s, id⟩], e, fun v hv hk => ?_⟩
      simp only [List.mem_singleton] at hv; subst hv; exact hp hk
  safe y q hq := Or.inl ⟨y, by rw [does_about] at hq; exact hq⟩
  high := Or.inl (does_highest _ _ _ _)
  recs x _ := by rw [does_about]; exact SlotLe.refl _
  final fb h _ := by rw [does_final]; exact h
  rootId _ := does_rootId _ _ _ _
  hmono := by rw [does_highest]; exact UInt64.le_refl _

theorem step_does (a : State) (k : UInt8) (s : UInt64) (id : ByteArray)
    (hp : (k = 1 ∨ k = 3) → ProvW a (a.does k s id) (first s)) : Step a (a.does k s id) :=
  fun g => ⟨ext_does a k s id hp, good0_slots (does_slots _ _ _ _) g⟩

theorem step_does_other (a : State) (k : UInt8) (s : UInt64) (id : ByteArray) (hk : k ≠ 1 ∧ k ≠ 3) :
    Step a (a.does k s id) :=
  step_does a k s id (fun h => by rcases h with h | h; exact absurd h hk.1; exact absurd h hk.2)

/-- Changes that keep the root, the deadlines, every vote, and the blocks found safe or ready. -/
structure Fwd (a c : State) : Prop where
  root : c.root = a.root
  timers : c.timers = a.timers
  any : ∀ y, (a.about y).any = true → (c.about y).any = true
  safe : ∀ y, (c.about y).safe = (a.about y).safe
  ready : ∀ y, (c.about y).ready = (a.about y).ready

theorem Fwd.refl (a : State) : Fwd a a := ⟨rfl, rfl, fun _ h => h, fun _ => rfl, fun _ => rfl⟩

theorem Fwd.trans {a b c : State} (h1 : Fwd a b) (h2 : Fwd b c) : Fwd a c :=
  ⟨by rw [h2.root, h1.root], by rw [h2.timers, h1.timers], fun y h => h2.any y (h1.any y h),
    fun y => by rw [h2.safe, h1.safe], fun y => by rw [h2.ready, h1.ready]⟩

theorem prov_fwd {a c b : State} (hf : Fwd a c) {w : UInt64} (h : ProvW a b w) : ProvW c b w := by
  rcases h with ⟨y, hy, ha⟩ | ⟨y, q, hq, e⟩ | ⟨t, ht, e⟩ | h | ⟨t, ht, e⟩ | h | h | ⟨hlt, q, hq⟩
  · exact Or.inl ⟨y, hy, hf.any y ha⟩
  · exact Or.inr (Or.inl ⟨y, q, by rw [hf.safe]; exact hq, e⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t, by rw [hf.timers]; exact ht, e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, by rw [hf.timers]; exact ht, e⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hf.root]; exact hlt, q, by rw [hf.ready]; exact hq⟩))))))

/-- A provenance holds for any second state with the same root and deadlines. -/
theorem prov_tgt {a b b' : State} (hr : b'.root = b.root) (ht : b'.timers = b.timers) {w : UInt64} (h : ProvW a b w) : ProvW a b' w := by
  have W : Win b w → Win b' w := fun hw k h1 h2 => by rw [hr, ht]; exact hw k h1 h2
  rcases h with h | h | h | ⟨t, htt, e⟩ | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, by rw [ht]; exact htt, e⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (W h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

theorem fwd_put (a : State) (r : Slot) (ha : (a.about r.slot).any = true → r.any = true)
    (hs : r.safe = (a.about r.slot).safe) (hr : r.ready = (a.about r.slot).ready) : Fwd a (a.put r) where
  root := put_root _ _
  timers := put_timers _ _
  any y h := by
    by_cases hy : y = r.slot
    · subst hy; rw [put_about_same]; exact ha h
    · rw [put_about_other _ _ _ hy]; exact h
  safe y := by
    by_cases hy : y = r.slot
    · subst hy; rw [put_about_same]; exact hs
    · rw [put_about_other _ _ _ hy]
  ready y := by
    by_cases hy : y = r.slot
    · subst hy; rw [put_about_same]; exact hr
    · rw [put_about_other _ _ _ hy]

theorem fwd_does (a : State) (k : UInt8) (s : UInt64) (id : ByteArray) : Fwd a (a.does k s id) :=
  ⟨does_root _ _ _ _, does_timers _ _ _ _, fun y h => by rw [does_about]; exact h, fun y => by rw [does_about],
    fun y => by rw [does_about]⟩

/-! ## Deadlines set -/

theorem ext_startTimers (st : State) (slot now : UInt64) : Ext st (st.startTimers slot now) := by
  rw [startTimers_eq]; split
  · exact ext_refl _
  · refine ⟨UInt64.le_refl _, fun t h => Or.inl ((arm_deadlines _ _ _ _).1 t h), ?_,
      fun x q _ _ hq => Or.inl hq, fun x h => Or.inl h, ⟨[], by simp, by simp⟩,
      fun y q hq => Or.inl ⟨y, hq⟩, Or.inl rfl, fun x _ => SlotLe.refl _,
      fun fb h _ => h, fun _ => rfl, UInt64.le_refl _⟩
    intro t ht
    rcases arm_mem _ _ _ _ t ht with h | ⟨hr, hf, hle⟩
    · exact Or.inl h
    · right; refine ⟨?_, by rw [hr]; exact hf, by rw [hr]; exact hle⟩
      rw [hr]; intro k h1 h2; left; exact arm_win _ _ _ _ k h1 h2

theorem step_startTimers (st : State) (slot now : UInt64) : Step st (st.startTimers slot now) := by
  intro g
  refine ⟨ext_startTimers st slot now, ?_⟩
  rw [startTimers_eq]; split
  · exact g
  · exact good0_slots rfl g

/-! ## The root moves -/

theorem find_keep_none (l : List Slot) (r x : UInt64) (hx : x < r) :
    (l.filter (fun s => decide (s.slot ≥ r))).find? (fun s => s.slot == x) = none := by
  rw [List.find?_eq_none]
  intro y hy
  have := (List.mem_filter.mp hy).2
  simp only [decide_eq_true_eq] at this
  intro e
  simp only [beq_iff_eq] at e
  rw [e] at this
  exact absurd hx (UInt64.not_lt.mpr this)

theorem step_tryRoot (st : State) : Step st st.tryRoot := by
  by_cases hb : st.best.slot ≤ st.root
  · have : st.tryRoot = st := by unfold State.tryRoot; simp only [Id.run, hb, ite_true]; rfl
    rw [this]; exact step_refl _
  · rw [tryRoot_eq st hb]
    have hlt : st.root < st.best.slot := UInt64.not_le.mp hb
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
    generalize hm : ({ st with root := st.best.slot, rootId := st.best.id, slots := S, final := F, timers := T } : State) = mid
    have ab : ∀ x, mid.about x = if st.best.slot ≤ x then st.about x else blank x := by
      intro x
      rw [← hm, about_eq, about_eq]
      show (S.toList.find? _).getD _ = _
      rw [hs]
      split
      · rename_i h; rw [find_keep _ _ _ h]
      · rename_i h; rw [find_keep_none _ _ _ (UInt64.not_le.mp h)]; rfl
    have e1 : Ext st mid := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hm]; exact UInt64.le_of_lt hlt
      · intro t htt
        rw [← hm]
        by_cases h : t.slot > st.best.slot
        · left; show t ∈ T.toList; rw [ht]; exact List.mem_filter.mpr ⟨htt, by simpa using h⟩
        · right; exact UInt64.not_lt.mp h
      · intro t htt
        rw [← hm] at htt; change t ∈ T.toList at htt; rw [ht] at htt
        exact Or.inl (List.mem_filter.mp htt).1
      · intro x q _ hx hq
        rw [ab] at hq
        have : st.best.slot ≤ x := by rw [← hm] at hx; exact UInt64.le_of_lt hx
        rw [ite_cond_eq_true _ _ (eq_true this)] at hq; exact Or.inl hq
      · intro x h
        rw [ab] at h
        split at h
        · exact Or.inl h
        · simp [blank, Slot.any] at h
      · exact ⟨[], by rw [← hm]; simp, by simp⟩
      · intro y q hq
        rw [ab] at hq
        split at hq
        · exact Or.inl ⟨y, hq⟩
        · simp [blank] at hq
      · exact Or.inl (by rw [← hm])
      · intro x hx
        rw [ab]
        have : st.best.slot ≤ x := by rw [← hm] at hx; exact hx
        rw [ite_cond_eq_true _ _ (eq_true this)]; exact SlotLe.refl _
      · intro fb hfb hx
        rw [← hm]; show fb ∈ F.toList
        rw [hf]; rw [← hm] at hx
        exact List.mem_filter.mpr ⟨hfb, by simpa using hx⟩
      · intro e; rw [← hm] at e; change st.best.slot = st.root at e; rw [e] at hlt; exact absurd hlt (UInt64.lt_irrefl _)
      · rw [← hm]; exact UInt64.le_refl _
    have g1 : Step st mid := by
      intro g
      refine ⟨e1, ?_, ?_⟩
      · intro r hr
        rw [← hm] at hr; change r ∈ S.toList at hr; rw [hs] at hr
        exact g.1 r (List.mem_filter.mp hr).1
      · unfold Uniq; rw [← hm]; show (S.toList.map Slot.slot).Pairwise (· < ·)
        rw [hs]; exact List.Pairwise.sublist (List.filter_sublist.map _) g.2
    exact step_trans g1 (step_does_other _ _ _ _ ⟨by decide, by decide⟩)

theorem prov_any {a b : State} {y w : UInt64} (hy : first y = w) (h : (a.about y).any = true) : ProvW a b w :=
  Or.inl ⟨y, hy, h⟩
theorem prov_safe {a b : State} {y w : UInt64} {q : Block} (hq : q ∈ (a.about y).safe.toList) (e : first q.slot = w) :
    ProvW a b w := Or.inr (Or.inl ⟨y, q, hq, e⟩)
theorem prov_tmr {a b : State} {w : UInt64} {t : Timer} (ht : t ∈ a.timers.toList) (e : first t.slot = w) : ProvW a b w :=
  Or.inr (Or.inr (Or.inl ⟨t, ht, e⟩))
theorem prov_zero {a b : State} {w : UInt64} (h : w = 0) : ProvW a b w :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
theorem prov_rdy {a b : State} {w : UInt64} (h : a.root < w) {q : Block} (hq : q ∈ (a.about w).ready.toList) : ProvW a b w :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, q, hq⟩))))))

theorem step_put' (a : State) (x : UInt64) (r : Slot) (hx : r.slot = x) (hle : SlotLe (a.about x) r)
    (hany : r.any = true → (a.about x).any = true ∨ ProvW a (a.put r) (first x))
    (hsafe : ∀ q ∈ r.safe.toList, (∃ y', q ∈ (a.about y').safe.toList) ∨ ProvW a (a.put r) (first q.slot))
    (hready : x % 4 = 0 → a.root < x → ∀ q ∈ r.ready.toList,
      q ∈ (a.about x).ready.toList ∨ Win (a.put r) x ∨ ∃ t ∈ a.timers.toList, t.ready = x)
    (hheld : ∀ h ∈ r.held.toList, h ∈ (a.about x).held.toList ∨ (h.parent.id.size ≠ 0 ∧ h.block.slot = x)) :
    Step a (a.put r) := by
  subst hx; exact step_put a r hle hany hsafe hready hheld

theorem step_put_plain' (a : State) (x : UInt64) (r : Slot) (hx : r.slot = x) (hle : SlotLe (a.about x) r)
    (hv : r.voted = (a.about x).voted) (hk : r.skipped = (a.about x).skipped)
    (hs : r.safe = (a.about x).safe) (hr : r.ready = (a.about x).ready) (hh : r.held = (a.about x).held) :
    Step a (a.put r) := by
  subst hx; exact step_put_plain a r hle hv hk hs hr hh

theorem fwd_put' (a : State) (x : UInt64) (r : Slot) (hx : r.slot = x) (ha : (a.about x).any = true → r.any = true)
    (hs : r.safe = (a.about x).safe) (hr : r.ready = (a.about x).ready) : Fwd a (a.put r) := by
  subst hx; exact fwd_put a r ha hs hr

/-- `{ r with … }` changing none of the fields a later record must keep. -/
theorem le_with (r : Slot) : SlotLe r r := SlotLe.refl r

/-! ## Votes -/

theorem fwd_skip (a : State) (x : UInt64) : Fwd a (a.skip x) := by
  unfold State.skip; dsimp only
  split
  · exact Fwd.trans (fwd_put' a x { a.about x with skipped := true } (about_slot _ _) (fun _ => by simp [Slot.any]) rfl rfl)
      (fwd_does _ _ _ _)
  · exact Fwd.refl _

theorem step_skip (a : State) (x : UInt64) (hp : ProvW a a (first x)) : Step a (a.skip x) := by
  unfold State.skip; dsimp only
  split
  · have f1 := fwd_put' a x { a.about x with skipped := true } (about_slot _ _)
      (fun _ => by simp [Slot.any]) rfl rfl
    have s1 := step_put' a x { a.about x with skipped := true } (about_slot _ _)
      ⟨fun _ h => h, id, id, fun _ h => h, fun _ h => h⟩
      (fun _ => Or.inr (prov_tgt (put_root _ _) (put_timers _ _) hp)) (fun q hq => Or.inl ⟨x, hq⟩)
      (fun _ _ q hq => Or.inl hq) (fun h hm => Or.inl hm)
    exact step_trans s1 (step_does _ _ _ _ (fun _ =>
      prov_tgt (by rw [does_root]) (by rw [does_timers]) (prov_tgt f1.root f1.timers (prov_fwd f1 hp))))
  · exact step_refl _

theorem fwd_skipWindow (a : State) (s : UInt64) : Fwd a (a.skipWindow s) := by
  unfold State.skipWindow; dsimp only
  exact Fwd.trans (Fwd.trans (Fwd.trans (fwd_skip _ _) (fwd_skip _ _)) (fwd_skip _ _)) (fwd_skip _ _)

theorem step_skipWindow (a : State) (s : UInt64) (hp : ProvW a a (first s)) : Step a (a.skipWindow s) := by
  unfold State.skipWindow; dsimp only
  have k : ∀ (c : State) (y : UInt64), Fwd a c → first y = first s → Step a c → Step a (c.skip y) := by
    intro c y hf hy sc
    have hc : ProvW c c (first y) := by rw [hy]; exact prov_tgt hf.root hf.timers (prov_fwd hf hp)
    exact step_trans sc (step_skip c y hc)
  have w0 : first (first s) = first s := first_first s
  have w1 : first (first s + 1) = first s := window_first s 1 (by decide)
  have w2 : first (first s + 2) = first s := window_first s 2 (by decide)
  have w3 : first (first s + 3) = first s := window_first s 3 (by decide)
  have h1 := k a (first s) (Fwd.refl a) w0 (step_refl a)
  have h2 := k _ (first s + 1) (fwd_skip _ _) w1 h1
  have h3 := k _ (first s + 2) (Fwd.trans (fwd_skip _ _) (fwd_skip _ _)) w2 h2
  exact k _ (first s + 3) (Fwd.trans (Fwd.trans (fwd_skip _ _) (fwd_skip _ _)) (fwd_skip _ _)) w3 h3

theorem fwd_tryFinal (st : State) (b : Block) : Fwd st (st.tryFinal b) := by
  unfold State.tryFinal; dsimp only; split
  · exact Fwd.refl _
  · exact Fwd.trans (fwd_put' st b.slot { st.about b.slot with over := true } (about_slot _ _) id rfl rfl) (fwd_does _ _ _ _)

theorem step_tryFinal (st : State) (b : Block) : Step st (st.tryFinal b) := by
  unfold State.tryFinal; dsimp only; split
  · exact step_refl _
  · exact step_trans (step_put_plain' st b.slot { st.about b.slot with over := true } (about_slot _ _)
      ⟨fun _ h => h, id, id, fun _ h => h, fun _ h => h⟩ rfl rfl rfl rfl rfl) (step_does_other _ 2 _ _ ⟨by decide, by decide⟩)

theorem step_notarize_core (st : State) (b : Block) (hna : (st.about b.slot).any = false)
    (hp : ProvW st st (first b.slot)) :
    Step st (((st.put { st.about b.slot with voted := b.id }).does 1 b.slot b.id).tryFinal b) := by
  have f1 := fwd_put' st b.slot { st.about b.slot with voted := b.id } (about_slot _ _) (by rw [hna]; simp) rfl rfl
  have s1 := step_put' st b.slot { st.about b.slot with voted := b.id } (about_slot _ _)
    ⟨fun _ h => h, id, id, fun _ h => h, fun _ h => h⟩
    (fun _ => Or.inr (prov_tgt (put_root _ _) (put_timers _ _) hp)) (fun q hq => Or.inl ⟨b.slot, hq⟩)
    (fun _ _ q hq => Or.inl hq) (fun h hm => Or.inl hm)
  have s2 := step_does (st.put { st.about b.slot with voted := b.id }) 1 b.slot b.id (fun _ =>
    prov_tgt (by rw [does_root]) (by rw [does_timers]) (prov_tgt f1.root f1.timers (prov_fwd f1 hp)))
  exact step_trans (step_trans s1 s2) (step_tryFinal _ _)

theorem first_pred {p b : UInt64} (h : p + 1 = b) (hb : b % 4 ≠ 0) : first p = first b := by
  have hb' : b.toNat % 4 ≠ 0 := by
    intro e; apply hb; apply UInt64.toNat_inj.mp; simpa [UInt64.toNat_mod] using e
  have hp := p.toNat_lt
  have hadd : b.toNat = p.toNat + 1 := by
    subst h
    by_cases e : p.toNat + 1 = 18446744073709551616
    · exfalso; apply hb'; rw [UInt64.toNat_add]; simp [e]
    · rw [UInt64.toNat_add]; simp; omega
  apply UInt64.toNat_inj.mp
  rw [first_toNat, first_toNat]; omega

theorem step_tryNotarize (st : State) (b p : Block) (hp : p.id.size ≠ 0) : Step st (st.tryNotarize b p).1 := by
  unfold State.tryNotarize
  simp only [Id.run]
  split
  · exact step_refl _
  · rename_i hn
    have hna : (st.about b.slot).any = false := by simp at hn; simpa using hn.1
    have hroot : st.root < b.slot := by simp at hn; exact hn.2
    split
    · rename_i hfirst
      split
      · exact step_refl _
      · rename_i hamong
        apply step_notarize_core st b hna
        have hm : p ∈ (st.about b.slot).ready.toList := (among_iff _ _).mp (by simpa using hamong)
        simp only [Bool.or_eq_true, beq_iff_eq] at hfirst
        rcases hfirst with h0 | h1
        · have e : first b.slot = b.slot := by unfold first; rw [h0]; simp
          rw [e]; exact prov_rdy hroot hm
        · rw [h1]; exact prov_zero (by decide)
    · rename_i hfirst
      split
      · exact step_refl _
      · rename_i hpar
        apply step_notarize_core st b hna
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hpar
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hfirst
        refine prov_any (first_pred hpar.1 hfirst.1) ?_
        unfold Slot.any; rw [hpar.2]; simp [hp]

theorem step_tryWaiting (st0 : State) : Step st0 st0.tryWaiting := by
  intro g
  unfold State.tryWaiting
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s => Ext st0 s ∧ Good0 s) _ _ _ ?_ ⟨ext_refl _, g⟩
  intro r hr s hs
  show Ext st0 (forIn (m := Id) r.held s _) ∧ Good0 (forIn (m := Id) r.held s _)
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s => Ext st0 s ∧ Good0 s) _ _ _ ?_ hs
  intro hh hm s hs
  obtain ⟨e, g'⟩ := step_tryNotarize s hh.block hh.parent (g.1 r hr hh hm).1 hs.2
  exact ⟨ext_trans hs.1 e, g'⟩

theorem fwd_wants (st : State) (b : Block) : Fwd st (st.wants b) := by
  unfold State.wants; split
  · exact Fwd.refl _
  · exact fwd_does _ _ _ _

theorem step_wants (st : State) (b : Block) : Step st (st.wants b) := by
  unfold State.wants; split
  · exact step_refl _
  · exact step_does_other _ _ _ _ ⟨by decide, by decide⟩

theorem fwd_notarFallback (st0 : State) (b : Block) : Fwd st0 (st0.notarFallback b) := by
  unfold State.notarFallback
  split
  · exact Fwd.refl _
  · dsimp only
    refine Fwd.trans (fwd_skipWindow st0 b.slot) ?_
    split
    · exact Fwd.refl _
    · exact Fwd.trans (fwd_put' _ b.slot { (st0.skipWindow b.slot).about b.slot with
        fallbacks := ((st0.skipWindow b.slot).about b.slot).fallbacks.push b.id } (about_slot _ _) id rfl rfl) (fwd_does _ _ _ _)

theorem step_notarFallback (st0 : State) (b : Block) (hp : st0.root < b.slot → ProvW st0 st0 (first b.slot)) :
    Step st0 (st0.notarFallback b) := by
  unfold State.notarFallback
  split
  · exact step_refl _
  · rename_i hn
    dsimp only
    refine step_trans (step_skipWindow st0 b.slot (hp (UInt64.not_le.mp hn))) ?_
    split
    · exact step_refl _
    · exact step_trans (step_put_plain' _ b.slot { (st0.skipWindow b.slot).about b.slot with
        fallbacks := ((st0.skipWindow b.slot).about b.slot).fallbacks.push b.id } (about_slot _ _)
        ⟨fun _ h => h, id, id, fun _ h => h, fun _ h => h⟩ rfl rfl rfl rfl rfl) (step_does_other _ 4 _ _ ⟨by decide, by decide⟩)

theorem fwd_skipFallbackVote (st0 : State) (s : UInt64) : Fwd st0 (st0.skipFallbackVote s) := by
  unfold State.skipFallbackVote; dsimp only
  refine Fwd.trans (fwd_skipWindow st0 s) ?_
  split
  · exact Fwd.refl _
  · exact Fwd.trans (fwd_put' _ s { (st0.skipWindow s).about s with skipFallback := true } (about_slot _ _) id rfl rfl)
      (fwd_does _ _ _ _)

theorem step_skipFallbackVote (st0 : State) (s : UInt64) (hp : ProvW st0 st0 (first s)) :
    Step st0 (st0.skipFallbackVote s) := by
  unfold State.skipFallbackVote; dsimp only
  refine step_trans (step_skipWindow st0 s hp) ?_
  split
  · exact step_refl _
  · exact step_trans (step_put_plain' _ s { (st0.skipWindow s).about s with skipFallback := true } (about_slot _ _)
      ⟨fun _ h => h, id, id, fun _ h => h, fun _ h => h⟩ rfl rfl rfl rfl rfl) (step_does_other _ 5 _ _ ⟨by decide, by decide⟩)

theorem fwd_trySafe (st0 : State) : Fwd st0 st0.trySafe := by
  unfold State.trySafe
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s => Fwd st0 s) _ _ _ ?_ (Fwd.refl _)
  intro r _ s hs
  show Fwd st0 (forIn (m := Id) r.safe s _)
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s => Fwd st0 s) _ _ _ ?_ hs
  intro b _ s hs
  split
  · exact Fwd.trans hs (fwd_notarFallback _ _)
  split
  · rw [← Array.forIn_toList]
    have inner := forIn_mem (fun p : State × Bool => Fwd st0 p.1) r.held.toList (s, false)
      (fun h p => if h.block.same b = true then
          if p.fst.certifiedParent h.parent = true then pure (ForInStep.yield (p.fst.notarFallback b, true))
          else pure (ForInStep.yield (p.fst, true))
        else pure (ForInStep.yield (p.fst, p.snd)))
      (by
        intro hh _ p hp
        split
        · split
          · exact Fwd.trans hp (fwd_notarFallback _ _)
          · exact hp
        · exact hp) hs
    generalize forIn (m := Id) r.held.toList (s, false) _ = res at inner ⊢
    show Fwd st0 (if (!res.snd) = true then pure (ForInStep.yield (res.fst.wants b)) else pure (ForInStep.yield res.fst) : Id _).value
    split
    · exact Fwd.trans inner (fwd_wants _ _)
    · exact inner
  · exact hs

theorem step_trySafe (st0 : State) : Step st0 st0.trySafe := by
  intro g
  unfold State.trySafe
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  let P : State → Prop := fun s => Ext st0 s ∧ Good0 s ∧ Fwd st0 s
  have nf : ∀ s (b : Block) (r : Slot), r ∈ st0.slots.toList → b ∈ r.safe.toList → P s → P (s.notarFallback b) := by
    intro s b r hr hb hs
    have hp0 : ProvW st0 st0 (first b.slot) := prov_safe (y := r.slot) (by rw [about_of_mem g.2 hr]; exact hb) rfl
    have hp : ProvW s s (first b.slot) := prov_tgt hs.2.2.root hs.2.2.timers (prov_fwd hs.2.2 hp0)
    obtain ⟨e, g'⟩ := step_notarFallback s b (fun _ => hp) hs.2.1
    exact ⟨ext_trans hs.1 e, g', Fwd.trans hs.2.2 (fwd_notarFallback _ _)⟩
  have wa : ∀ s (b : Block), P s → P (s.wants b) := by
    intro s b hs
    obtain ⟨e, g'⟩ := step_wants s b hs.2.1
    exact ⟨ext_trans hs.1 e, g', Fwd.trans hs.2.2 (fwd_wants _ _)⟩
  suffices H : ∀ X, P X → Ext st0 X ∧ Good0 X by
    apply H
    refine forIn_mem P _ _ _ ?_ ⟨ext_refl _, g, Fwd.refl _⟩
    intro r hr s hs
    show P (forIn (m := Id) r.safe s _)
    rw [← Array.forIn_toList]
    refine forIn_mem P _ _ _ ?_ hs
    intro b hb s hs
    split
    · exact nf s b r hr hb hs
    split
    · rw [← Array.forIn_toList]
      have inner := forIn_mem (fun p : State × Bool => P p.1) r.held.toList (s, false)
        (fun h p => if h.block.same b = true then
            if p.fst.certifiedParent h.parent = true then pure (ForInStep.yield (p.fst.notarFallback b, true))
            else pure (ForInStep.yield (p.fst, true))
          else pure (ForInStep.yield (p.fst, p.snd)))
        (by
          intro hh _ p hp
          split
          · split
            · exact nf p.1 b r hr hb hp
            · exact hp
          · exact hp) hs
      generalize forIn (m := Id) r.held.toList (s, false) _ = res at inner ⊢
      show P (if (!res.snd) = true then pure (ForInStep.yield (res.fst.wants b)) else pure (ForInStep.yield res.fst) : Id _).value
      split
      · exact wa _ _ inner
      · exact inner
    · exact hs
  exact fun X h => ⟨h.1, h.2.1⟩

/-! ## Readiness -/

theorem prov_conv {a a' b : State} (hr : a'.root = a.root) (ht : a'.timers = a.timers)
    (hany : ∀ y, (a'.about y).any = true → (a.about y).any = true) (hs : ∀ y, (a'.about y).safe = (a.about y).safe)
    (hrdy : ∀ w q, a'.root < w → q ∈ (a'.about w).ready.toList →
      q ∈ (a.about w).ready.toList ∨ Win b w ∨ ∃ t ∈ a.timers.toList, t.ready = w)
    {w : UInt64} (h : ProvW a' b w) : ProvW a b w := by
  rcases h with ⟨y, hy, ha⟩ | ⟨y, q, hq, e⟩ | ⟨t, htt, e⟩ | h | ⟨t, htt, e⟩ | h | h | ⟨hlt, q, hq⟩
  · exact prov_any hy (hany y ha)
  · exact prov_safe (by rw [← hs]; exact hq) e
  · exact prov_tmr (by rw [← ht]; exact htt) e
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, by rw [← ht]; exact htt, e⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact prov_zero h
  · rcases hrdy w q hlt hq with h | h | h
    · exact prov_rdy (by rw [← hr]; exact hlt) h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

theorem step_parentReady (st0 : State) (slot : UInt64) (p : Block) (now : UInt64) : Step st0 (st0.parentReady slot p now) := by
  intro g
  unfold State.parentReady
  split
  · exact ⟨ext_refl _, g⟩
  · dsimp only
    generalize hs1 : (if among (st0.about slot).ready p = true then st0 else st0.put { st0.about slot with ready := (st0.about slot).ready.push p }) = s1
    have hr1 : s1.root = st0.root ∧ s1.timers = st0.timers ∧ s1.acts = st0.acts ∧ s1.highest = st0.highest ∧
        s1.final = st0.final ∧ s1.rootId = st0.rootId := by
      rw [← hs1]; split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨put_root _ _, put_timers _ _, put_acts _ _, put_highest _ _, put_final _ _, put_rootId _ _⟩
    have ha1 : ∀ y, (s1.about y).any = (st0.about y).any ∧ (s1.about y).safe = (st0.about y).safe ∧
        SlotLe (st0.about y) (s1.about y) ∧
        ∀ q ∈ (s1.about y).ready.toList, q ∈ (st0.about y).ready.toList ∨ (y = slot ∧ q = p) := by
      intro y
      rw [← hs1]; split
      · exact ⟨rfl, rfl, SlotLe.refl _, fun q hq => Or.inl hq⟩
      · by_cases hy : y = slot
        · subst hy
          rw [about_put, if_pos (about_slot st0 y).symm]
          refine ⟨rfl, rfl, ⟨fun q hq => by simp [hq], id, id, fun _ h => h, fun _ h => h⟩, fun q hq => ?_⟩
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | hq
          · exact Or.inl hq
          · exact Or.inr ⟨rfl, hq⟩
        · rw [put_about_other _ _ _ (by rw [about_slot]; exact hy)]
          exact ⟨rfl, rfl, SlotLe.refl _, fun q hq => Or.inl hq⟩
    have g1 : Good0 s1 := by
      rw [← hs1]; split
      · exact g
      · exact ⟨held_put g.1 _ (held_with g.1 slot), uniq_put g.2 _⟩
    obtain ⟨e13, g3⟩ := step_trans (step_tryWaiting s1) (step_startTimers s1.tryWaiting slot now) g1
    have arms : (∃ t ∈ st0.timers.toList, t.ready = slot) ∨
        (Win (s1.tryWaiting.startTimers slot now) slot ∧ ∃ t ∈ (s1.tryWaiting.startTimers slot now).timers.toList, t.ready = slot) := by
      rcases startTimers_arms s1.tryWaiting slot now with ⟨t, ht, hr⟩ | harm
      · left; rw [(tryWaiting_keeps s1).1, hr1.2.1] at ht; exact ⟨t, ht, hr⟩
      · right; refine ⟨fun k h1 h2 => Or.inl (by rw [harm]; exact arm_win _ _ _ _ k h1 h2), ?_⟩
        rw [harm]; exact ⟨_, (arm_deadlines _ _ _ _).2.1, rfl⟩
    generalize s1.tryWaiting.startTimers slot now = s3 at e13 g3 arms
    have hrdy : ∀ w q, s1.root < w → q ∈ (s1.about w).ready.toList →
        q ∈ (st0.about w).ready.toList ∨ Win s3 w ∨ ∃ t ∈ st0.timers.toList, t.ready = w := by
      intro w q _ hq
      rcases (ha1 w).2.2.2 q hq with h | ⟨rfl, rfl⟩
      · exact Or.inl h
      · rcases arms with h | ⟨h, _⟩
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
    have cv : ∀ w, ProvW s1 s3 w → ProvW st0 s3 w := fun w h =>
      prov_conv hr1.1 hr1.2.1 (fun y h => by rw [← (ha1 y).1]; exact h) (fun y => (ha1 y).2.1) hrdy h
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, g3⟩
    · show st0.root ≤ s3.root; rw [← hr1.1]; exact e13.root
    · intro t ht; rw [← hr1.2.1] at ht; exact e13.narrow t ht
    · intro t ht
      rcases e13.timers t ht with h | h
      · left; rw [← hr1.2.1]; exact h
      · exact Or.inr h
    · intro x q h0 hx hq
      rcases e13.ready x q h0 hx hq with h | h | ⟨t, ht, hr⟩
      · rcases (ha1 x).2.2.2 q h with h' | ⟨rfl, rfl⟩
        · exact Or.inl h'
        · rcases arms with h' | ⟨h', _⟩
          · exact Or.inr (Or.inr h')
          · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inl h)
      · rw [hr1.2.1] at ht; exact Or.inr (Or.inr ⟨t, ht, hr⟩)
    · intro x h
      rcases e13.any x h with h | h
      · left; rw [← (ha1 x).1]; exact h
      · exact Or.inr (cv _ h)
    · obtain ⟨l, e, hl⟩ := e13.acts
      exact ⟨l, by rw [e, hr1.2.2.1], fun v hv hk => cv _ (hl v hv hk)⟩
    · intro y q hq
      rcases e13.safe y q hq with ⟨y', h⟩ | h
      · left; exact ⟨y', by rw [← (ha1 y').2.1]; exact h⟩
      · exact Or.inr (cv _ h)
    · show (if slot > s3.highest then slot else s3.highest) = st0.highest ∨ _
      split
      · rcases arms with h | ⟨_, h⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases e13.high with h | ⟨t, ht, hr⟩ | h | h
        · left; rw [h, hr1.2.2.2.1]
        · rw [hr1.2.1] at ht; exact Or.inr (Or.inl ⟨t, ht, hr⟩)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    · intro x hx
      exact SlotLe.trans (ha1 x).2.2.1 (e13.recs x hx)
    · intro fb hfb hlt; rw [← hr1.2.2.2.2.1] at hfb; exact e13.final fb hfb hlt
    · intro e
      have e' : s3.root = s1.root := by rw [hr1.1]; exact e
      rw [e13.rootId e', hr1.2.2.2.2.2]
    · show st0.highest ≤ (if slot > s3.highest then slot else s3.highest)
      have hh := e13.hmono
      rw [hr1.2.2.2.1] at hh
      split
      · exact UInt64.le_trans hh (UInt64.le_of_lt ‹_›)
      · exact hh

theorem step_armFinal (st0 : State) (b : Block) (now : UInt64) : Step st0 (st0.armFinal b now) := by
  unfold State.armFinal
  simp only [Id.run]
  split
  · rw [← Array.forIn_toList]
    refine forIn_value (fun s => Step st0 s) _ _ _ ?_ (step_refl _)
    intro h s hs
    split
    · exact step_trans hs (step_parentReady _ _ _ _)
    · exact hs
  · exact step_refl _

theorem step_settle (st0 : State) (b : Block) (now : UInt64) : Step st0 (st0.settle b now) := by
  unfold State.settle; dsimp only; split
  · exact step_trans (step_tryRoot _) (step_armFinal _ _ _)
  · exact step_tryRoot _

theorem step_pushFinal (st : State) (b : Block) : Step st ({ st with final := st.final.push b } : State) := fun g =>
  ⟨⟨UInt64.le_refl _, fun t h => Or.inl h, fun t h => Or.inl h, fun x q _ _ hq => Or.inl hq, fun x h => Or.inl h,
    ⟨[], by simp, by simp⟩, fun y q hq => Or.inl ⟨y, hq⟩, Or.inl rfl, fun x _ => SlotLe.refl _,
    fun fb h _ => by simp [h], fun _ => rfl, UInt64.le_refl _⟩, good0_slots rfl g⟩

theorem step_finalized (st0 : State) (b : Block) (now : UInt64) : Step st0 (st0.finalized b now) := by
  unfold State.finalized
  dsimp only
  have h0 : Step st0 (if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0) := by
    split
    · exact step_frame rfl rfl rfl rfl rfl rfl rfl
    · exact step_refl _
  generalize (if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0) = st at h0 ⊢
  split
  · exact h0
  · split
    · exact step_trans h0 (step_settle _ _ _)
    · exact step_trans h0 (step_trans (step_trans (step_pushFinal _ _) (step_wants _ _)) (step_settle _ _ _))

theorem step_spread (st0 : State) (from_ : UInt64) (parents : Array Block) (now : UInt64) :
    Step st0 (st0.spread from_ parents now) := by
  rw [spread_flat]
  refine forIn_value (fun p : State × UInt64 => Step st0 p.1) _ (st0, from_) _ ?_ (step_refl _)
  intro _ p hp
  dsimp only [spreadStep]
  rw [← Array.forIn_toList]
  have inner := forIn_value (fun s => Step st0 s) parents.toList p.1
    (fun q s => if (!among (s.about p.2).ready q) = true then
        pure (ForInStep.yield (if (p.2 % 4 == 0) = true then s.parentReady p.2 q now
          else s.put { s.about p.2 with ready := (s.about p.2).ready.push q }))
      else pure (ForInStep.yield s))
    (by
      intro q s hs
      split
      · show Step st0 (if (p.2 % 4 == 0) = true then s.parentReady p.2 q now
          else s.put { s.about p.2 with ready := (s.about p.2).ready.push q })
        split
        · exact step_trans hs (step_parentReady _ _ _ _)
        · rename_i h4
          exact step_trans hs (step_put' s p.2 { s.about p.2 with ready := (s.about p.2).ready.push q } (about_slot _ _)
            ⟨fun x hx => by simp [hx], id, id, fun _ h => h, fun _ h => h⟩
            (fun h => Or.inl h) (fun q hq => Or.inl ⟨p.2, hq⟩) (fun h0 => absurd h0 (by simpa using h4)) (fun h hm => Or.inl hm))
      · exact hs) hp
  generalize forIn (m := Id) parents.toList p.1 _ = res at inner ⊢
  show Step st0 ((if (!(res.about p.2).skipCert) = true then pure (ForInStep.done (res, p.2)) else pure (ForInStep.yield (res, p.2 + 1)) : Id _).value).1
  split
  · exact inner
  · exact inner

theorem step_certifiedAbove (st : State) (b : Block) (now floor : UInt64) : Step st (st.certifiedAbove b now floor) := by
  unfold State.certifiedAbove
  dsimp only
  split
  · exact step_refl _
  · have h1 := step_trans (step_put_plain' st b.slot { st.about b.slot with certified := (st.about b.slot).certified.push b }
      (about_slot _ _) ⟨fun _ h => h, id, id, fun _ h => h, fun _ h => h⟩ rfl rfl rfl rfl rfl)
      (step_spread _ (b.slot + 1) ((Array.emptyWithCapacity 1 : Array Block).push b) now)
    generalize (st.put { st.about b.slot with certified := (st.about b.slot).certified.push b }).spread (b.slot + 1) ((Array.emptyWithCapacity 1 : Array Block).push b) now = s at h1 ⊢
    split
    · exact step_trans h1 (step_trySafe _)
    · exact h1

theorem step_certifiedBlock (st : State) (b : Block) (now : UInt64) : Step st (st.certifiedBlock b now) :=
  step_certifiedAbove _ _ _ _

theorem step_certificate (st0 : State) (kind : UInt8) (slot : UInt64) (id : ByteArray) (now : UInt64) :
    Step st0 (st0.certificate kind slot id now) := by
  unfold State.certificate
  simp only [Id.run]
  split
  · exact step_refl _
  · split
    · split
      · exact step_trans (step_wants _ _) (step_certifiedBlock _ _ _)
      · exact step_certifiedBlock _ _ _
    · split
      · split
        · exact step_refl _
        · have h1 : Step st0 ((((st0.put { st0.about slot with notarized := (st0.about slot).notarized.push ⟨slot, id⟩ }).tryFinal ⟨slot, id⟩).wants ⟨slot, id⟩).certifiedBlock ⟨slot, id⟩ now) :=
            step_trans (step_trans (step_trans (step_put_plain' _ slot
              { st0.about slot with notarized := (st0.about slot).notarized.push ⟨slot, id⟩ } (about_slot _ _)
              ⟨fun _ h => h, fun h => h, fun h => h, fun x hx => by simp [hx], fun _ h => h⟩ rfl rfl rfl rfl rfl)
              (step_tryFinal _ _)) (step_wants _ _)) (step_certifiedBlock _ _ _)
          split
          · exact step_trans h1 (step_finalized _ _ _)
          · exact h1
      · split
        · split
          · exact step_refl _
          · rw [← Array.forIn_toList]
            refine forIn_value (fun s => Step st0 s) _ _ _ ?_ (step_put_plain' _ slot { st0.about slot with finalCert := true }
              (about_slot _ _) ⟨fun _ h => h, fun h => h, fun _ => rfl, fun _ h => h, fun _ h => h⟩ rfl rfl rfl rfl rfl)
            intro x s hs
            exact step_trans hs (step_finalized _ _ _)
        · split
          · exact step_trans (step_finalized _ _ _) (step_certifiedAbove _ _ _ _)
          · split
            · exact step_trans (step_put_plain' _ slot { st0.about slot with skipCert := true } (about_slot _ _)
                ⟨fun _ h => h, fun _ => rfl, fun h => h, fun _ h => h, fun _ h => h⟩ rfl rfl rfl rfl rfl) (step_spread _ _ _ _)
            · exact step_refl _

theorem any_withSafe (st : State) (slot : UInt64) (safe : Array Block) (y : UInt64) (h : (st.about y).any = true) :
    ((st.withSafe slot safe).about y).any = true := by
  unfold State.withSafe; dsimp only; split
  · apply (fwd_trySafe _).any
    by_cases hy : y = slot
    · subst hy; rw [about_put, if_pos (about_slot st y).symm]; exact h
    · rw [put_about_other _ _ _ (by rw [about_slot]; exact hy)]; exact h
  · exact h

theorem step_withSafe (st : State) (slot : UInt64) (safe : Array Block)
    (hs : ∀ q ∈ safe.toList, q ∈ (st.about slot).safe.toList ∨ q.slot = slot) (hany : (st.about slot).any = true) :
    Step st (st.withSafe slot safe) := by
  unfold State.withSafe; dsimp only; split
  · refine step_trans (step_put' st slot { st.about slot with safe := safe } (about_slot _ _)
      ⟨fun _ h => h, id, id, fun _ h => h, fun _ h => h⟩ (fun h => Or.inl h) ?_ (fun _ _ q hq => Or.inl hq)
      (fun h hm => Or.inl hm)) (step_trySafe _)
    intro q hq
    rcases hs q hq with h | h
    · exact Or.inl ⟨slot, h⟩
    · exact Or.inr (prov_any (y := slot) (by rw [h]) hany)
  · exact step_refl _

theorem step_weigh (st : State) (slot : UInt64) (notar : Array (ByteArray × UInt64)) (skip total : UInt64) :
    Step st (st.weigh slot notar skip total) := by
  unfold State.weigh; dsimp only; split
  · exact step_refl _
  · rename_i hn
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq, not_or] at hn
    obtain ⟨⟨⟨_, hany⟩, _⟩, hTmax⟩ := hn
    have hany' : (st.about slot).any = true := by simpa using hany
    have hT : total.toNat < 1152921504606846976 := by
      have := UInt64.not_lt.mp hTmax; rw [UInt64.le_iff_toNat_le] at this; simp at this; omega
    obtain ⟨_, _, hnew⟩ := sb_loop (st.about slot) slot skip total hT notar.toList (0, 0, (st.about slot).safe) (by simp)
    rw [← safeBlocks_eq] at hnew
    have hs : ∀ q ∈ (safeBlocks (st.about slot) slot notar skip total).2.2.toList,
        q ∈ (st.about slot).safe.toList ∨ q.slot = slot := by
      intro q hq
      rcases hnew q hq with h | ⟨x, _, rfl, _, _⟩
      · exact Or.inl h
      · exact Or.inr rfl
    have w := step_withSafe st slot _ hs hany'
    split
    · exact step_trans w (step_skipFallbackVote _ _ (prov_any rfl (any_withSafe _ _ _ _ hany')))
    · exact w

theorem step_hold (st : State) (b p : Block) (hp : p.id.size ≠ 0) : Step st (st.hold b p) := by
  unfold State.hold; dsimp only; split
  · exact step_refl _
  · refine step_put' st b.slot { st.about b.slot with held := (st.about b.slot).held.push ⟨b, p⟩ } (about_slot _ _)
      ⟨fun _ h => h, id, id, fun _ h => h, fun x hx => by simp [hx]⟩ (fun h => Or.inl h) (fun q hq => Or.inl ⟨b.slot, hq⟩)
      (fun _ _ q hq => Or.inl hq) (fun h hm => ?_)
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact Or.inl hm
    · exact Or.inr ⟨hp, rfl⟩

theorem step_notarizeHeld (st : State) (b p : Block) (hp : p.id.size ≠ 0) : Step st (st.notarizeHeld b p) := by
  unfold State.notarizeHeld; dsimp only; split
  · exact step_trans (step_tryNotarize _ _ _ hp) (step_tryWaiting _)
  · exact step_tryNotarize _ _ _ hp

theorem step_safeAgain (st : State) : Step st st.safeAgain := by
  unfold State.safeAgain; split
  · exact step_trySafe _
  · exact step_refl _

theorem step_block (st : State) (b p : Block) (now : UInt64) (hp : p.id.size ≠ 0) : Step st (st.block b p now) := by
  unfold State.block; split
  · exact step_refl _
  · exact step_trans (step_trans (step_trans (step_hold _ _ _ hp) (step_notarizeHeld _ _ _ hp)) (step_safeAgain _))
      (step_settle _ _ _)

theorem step_stall (st : State) (f : UInt64) : Step st (st.stall f) := by
  unfold State.stall; split
  · exact step_refl _
  · exact step_frame rfl rfl rfl rfl rfl rfl rfl

theorem step_apply (st : State) (e : Event) (he : e.ids) (hn : ∀ now, e ≠ .tick now) : Step st (e.apply st) := by
  cases e with
  | block b p now => exact step_block _ _ _ _ he.2
  | certificate k s id now => exact step_certificate _ _ _ _ _
  | weigh s notar skip total => exact step_weigh _ _ _ _ _
  | stall f => exact step_stall _ _
  | tick now => exact absurd rfl (hn now)

/-! ## The time told -/

theorem skip_about (a : State) (y x : UInt64) :
    (a.skip y).about x = a.about x ∨ (x = y ∧ (a.skip y).about x = { a.about x with skipped := true }) := by
  unfold State.skip; dsimp only; split
  · rw [does_about]
    by_cases e : x = y
    · subst e; right; exact ⟨rfl, by rw [about_put, if_pos (about_slot a x).symm]⟩
    · left; rw [put_about_other _ _ _ (by rw [about_slot]; exact e)]
  · left; rfl

theorem skip_frame (a : State) (y : UInt64) : (a.skip y).highest = a.highest ∧ (a.skip y).final = a.final ∧
    (a.skip y).rootId = a.rootId ∧ (a.skip y).timers = a.timers := by
  unfold State.skip; dsimp only; split
  · exact ⟨by rw [does_highest, put_highest], by rw [does_final, put_final], by rw [does_rootId, put_rootId],
      by rw [does_timers, put_timers]⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem good0_skip {a : State} (g : Good0 a) (y : UInt64) : Good0 (a.skip y) := by
  unfold State.skip; dsimp only; split
  · exact good0_slots (does_slots _ _ _ _) ⟨held_put g.1 _ (held_with g.1 y), uniq_put g.2 _⟩
  · exact g

/-- From `a`, over the start of a tick (the deadlines due taken away) and its skips. -/
def TQ (a : State) (L : Array Timer) (s : State) : Prop :=
  s.root = a.root ∧ s.timers = L ∧ s.highest = a.highest ∧ s.final = a.final ∧ s.rootId = a.rootId ∧ (Good0 a → Good0 s) ∧
  ∀ x, (s.about x).ready = (a.about x).ready ∧ (s.about x).safe = (a.about x).safe ∧ SlotLe (a.about x) (s.about x) ∧
    ((s.about x).any = true → (a.about x).any = true ∨ ∃ t ∈ a.timers.toList, first t.slot = first x)

theorem tq_skip {a s : State} {L : Array Timer} (h : TQ a L s) (y : UInt64)
    (hy : ∃ t ∈ a.timers.toList, first t.slot = first y) : TQ a L (s.skip y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨f1, f2, f3, f4⟩ := skip_frame s y
  refine ⟨by rw [skip_root, h1], by rw [f4, h2], by rw [f1, h3], by rw [f2, h4], by rw [f3, h5],
    fun g => good0_skip (h6 g) y, fun x => ?_⟩
  rcases skip_about s y x with e | ⟨rfl, e⟩
  · rw [e]; exact h7 x
  · rw [e]
    obtain ⟨r1, r2, r3, _⟩ := h7 x
    refine ⟨r1, r2, SlotLe.trans r3 ⟨fun _ h => h, fun h => h, fun h => h, fun _ h => h, fun _ h => h⟩, fun _ => Or.inr hy⟩

theorem tq_skipWindow {a s : State} {L : Array Timer} (h : TQ a L s) (y : UInt64)
    (hy : ∃ t ∈ a.timers.toList, first t.slot = first y) : TQ a L (s.skipWindow y) := by
  unfold State.skipWindow; dsimp only
  have k : ∀ j : UInt64, j.toNat ≤ 3 → ∃ t ∈ a.timers.toList, first t.slot = first (first y + j) := by
    intro j hj; rw [window_first y j hj]; exact hy
  have h0 := tq_skip h (first y) (by have := k 0 (by decide); simpa using this)
  have h1 := tq_skip h0 (first y + 1) (k 1 (by decide))
  have h2 := tq_skip h1 (first y + 2) (k 2 (by decide))
  exact tq_skip h2 (first y + 3) (k 3 (by decide))

theorem tq_tick (a : State) (now : UInt64) : TQ a (forIn (m := Id) a.timers (Array.emptyWithCapacity a.timers.size) (laterStep now)) (a.tick now) := by
  rw [tick_eq]
  refine forIn_mem (fun s => TQ a _ s) _ _ _ ?_ ⟨rfl, rfl, rfl, rfl, rfl, fun g => good0_slots rfl g,
    fun x => by rw [about_of_slots (b := { a with timers := _ }) rfl]; exact ⟨rfl, rfl, SlotLe.refl _, fun h => Or.inl h⟩⟩
  intro t ht s hs
  show TQ a _ (tickStep now t s).value
  unfold tickStep
  split
  · exact tq_skipWindow hs t.slot ⟨t, ht, rfl⟩
  · exact hs

theorem tick_timers_sub (a : State) (now : UInt64) : ∀ t ∈ (a.tick now).timers.toList, t ∈ a.timers.toList := by
  intro t ht
  rw [(tq_tick a now).2.1] at ht
  have hl := later_timers now a.timers.toList (Array.emptyWithCapacity a.timers.size)
  rw [Array.forIn_toList] at hl
  rw [hl] at ht
  simp at ht
  exact Array.mem_toList_iff.mpr ht.1

/-! ## What the rules know of what they were told: readiness walked past skipped slots -/

theorem parentReady_root (st : State) (slot : UInt64) (p : Block) (now : UInt64) : (st.parentReady slot p now).root = st.root := by
  unfold State.parentReady; split
  · rfl
  · dsimp only
    show (State.startTimers _ slot now).root = st.root
    rw [(startTimers_keeps _ _ _).1, (tryWaiting_keeps _).2]
    split
    · rfl
    · exact put_root _ _

theorem good0_s1 {st : State} (g : Good0 st) (slot : UInt64) (p : Block) :
    Good0 (if among (st.about slot).ready p = true then st else st.put { st.about slot with ready := (st.about slot).ready.push p }) := by
  split
  · exact g
  · exact ⟨held_put g.1 _ (held_with g.1 slot), uniq_put g.2 _⟩

theorem parentReady_ready (st : State) (slot : UInt64) (p : Block) (now : UInt64) (g : Good0 st) (h : st.root < slot) :
    p ∈ ((st.parentReady slot p now).about slot).ready.toList := by
  unfold State.parentReady; split
  · rename_i hle; exact absurd h (UInt64.not_lt.mpr hle)
  · dsimp only
    have g1 := good0_s1 g slot p
    generalize hs1 : (if among (st.about slot).ready p = true then st else st.put { st.about slot with ready := (st.about slot).ready.push p }) = s1 at g1
    have h1 : p ∈ (s1.about slot).ready.toList := by
      rw [← hs1]; split
      · rename_i ha; exact (among_iff _ _).mp ha
      · rw [about_put, if_pos (about_slot st slot).symm]; simp
    have hr1 : s1.root = st.root := by rw [← hs1]; split; rfl; exact put_root _ _
    obtain ⟨E, _⟩ := step_trans (step_tryWaiting s1) (step_startTimers s1.tryWaiting slot now) g1
    have hr3 : (s1.tryWaiting.startTimers slot now).root = st.root := by
      rw [(startTimers_keeps _ _ _).1, (tryWaiting_keeps _).2, hr1]
    show p ∈ ((s1.tryWaiting.startTimers slot now).about slot).ready.toList
    exact (E.recs slot (by rw [hr3]; exact UInt64.le_of_lt h)).ready p h1

/-- The walk's step for one parent. -/
def innerB (s now : UInt64) (q : Block) (st : State) : Id (ForInStep State) :=
  if (!among (st.about s).ready q) = true then
    pure (ForInStep.yield (if (s % 4 == 0) = true then st.parentReady s q now
      else st.put { st.about s with ready := (st.about s).ready.push q }))
  else pure (ForInStep.yield st)

theorem innerB_step (s now : UInt64) (q : Block) (st : State) :
    Step st (innerB s now q st).value ∧ (innerB s now q st).value.root = st.root ∧
      (Good0 st → st.root < s → q ∈ ((innerB s now q st).value.about s).ready.toList) := by
  unfold innerB
  split
  · rename_i hn
    show Step st _ ∧ (if (s % 4 == 0) = true then st.parentReady s q now
      else st.put { st.about s with ready := (st.about s).ready.push q }).root = st.root ∧ _
    split
    · exact ⟨step_parentReady _ _ _ _, parentReady_root _ _ _ _, fun g h => parentReady_ready _ _ _ _ g h⟩
    · rename_i h4
      refine ⟨step_put' st s { st.about s with ready := (st.about s).ready.push q } (about_slot _ _)
          ⟨fun x hx => by simp [hx], fun h => h, fun h => h, fun _ h => h, fun _ h => h⟩
          (fun h => Or.inl h) (fun q hq => Or.inl ⟨s, hq⟩) (fun h0 => absurd h0 (by simpa using h4)) (fun h hm => Or.inl hm),
        put_root _ _, fun _ _ => ?_⟩
      show q ∈ ((st.put { st.about s with ready := (st.about s).ready.push q }).about s).ready.toList
      rw [about_put, if_pos (about_slot st s).symm]; simp
  · rename_i hn
    refine ⟨step_refl _, rfl, fun _ _ => ?_⟩
    show q ∈ (st.about s).ready.toList
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hn
    exact (among_iff _ _).mp (by simpa using hn)

theorem inner_ready (s now : UInt64) (l : List Block) (st : State) :
    Step st (forIn (m := Id) l st (innerB s now)) ∧ (forIn (m := Id) l st (innerB s now)).root = st.root ∧
      (Good0 st → st.root < s → ∀ q ∈ l, q ∈ ((forIn (m := Id) l st (innerB s now)).about s).ready.toList) := by
  induction l generalizing st with
  | nil => exact ⟨step_refl _, rfl, fun _ _ q hq => by simp at hq⟩
  | cons q rest ih =>
    have e : forIn (m := Id) (q :: rest) st (innerB s now) = forIn (m := Id) rest (innerB s now q st).value (innerB s now) := by
      rw [List.forIn_cons]; unfold innerB; split <;> rfl
    rw [e]
    obtain ⟨s1, r1, q1⟩ := innerB_step s now q st
    obtain ⟨s2, r2, q2⟩ := ih (innerB s now q st).value
    refine ⟨step_trans s1 s2, by rw [r2, r1], fun g h q' hq' => ?_⟩
    have g1 := (s1 g).2
    rcases List.mem_cons.mp hq' with rfl | hq'
    · exact ((s2 g1).1.recs s (by rw [r2, r1]; exact UInt64.le_of_lt h)).ready _ (q1 g h)
    · exact q2 g1 (by rw [r1]; exact h) q' hq'

/-- The walk: from `(st, s)`, the parents ready at `s`, then on to `s + 1` if `s` is certified skipped. -/
def walkB (parents : List Block) (now : UInt64) (p : State × UInt64) : Id (ForInStep (State × UInt64)) :=
  let res := forIn (m := Id) parents p.1 (innerB p.2 now)
  if (!(res.about p.2).skipCert) = true then pure (ForInStep.done (res, p.2)) else pure (ForInStep.yield (res, p.2 + 1))

theorem walk_step (parents : List Block) (now : UInt64) (l : List Nat) (init : State × UInt64) :
    Step init.1 (forIn (m := Id) l init (fun _ p => walkB parents now p)).1 ∧
      (forIn (m := Id) l init (fun _ p => walkB parents now p)).1.root = init.1.root := by
  induction l generalizing init with
  | nil => exact ⟨step_refl _, rfl⟩
  | cons i rest ih =>
    rw [List.forIn_cons]
    obtain ⟨s1, r1, _⟩ := inner_ready init.2 now parents init.1
    unfold walkB; dsimp only
    split
    · exact ⟨s1, r1⟩
    · obtain ⟨s2, r2⟩ := ih (forIn (m := Id) parents init.1 (innerB init.2 now), init.2 + 1)
      exact ⟨step_trans s1 s2, r2.trans r1⟩

theorem walk_reach (parents : List Block) (now x : UInt64) :
    ∀ (l : List Nat) (st : State) (s : UInt64), Good0 st → st.root < s → s ≤ x →
      (∀ y, s ≤ y → y < x → (st.about y).skipCert = true) → x.toNat - s.toNat < l.length →
      ∀ q ∈ parents, q ∈ ((forIn (m := Id) l (st, s) (fun _ p => walkB parents now p)).1.about x).ready.toList := by
  intro l
  induction l with
  | nil => intro st s _ _ _ _ hl; simp at hl
  | cons i rest ih =>
    intro st s g hr hsx hsk hl q hq
    rw [List.forIn_cons]
    obtain ⟨s1, r1, q1⟩ := inner_ready s now parents st
    obtain ⟨E1, g1⟩ := s1 g
    have hq1 := q1 g hr q hq
    unfold walkB; dsimp only
    generalize hres : forIn (m := Id) parents st (innerB s now) = res at E1 g1 r1 hq1
    rcases UInt64.lt_or_eq_of_le hsx with hlt | heq
    · have hsk' : (res.about s).skipCert = true :=
        (E1.recs s (by rw [r1]; exact UInt64.le_of_lt hr)).skipCert (hsk s (UInt64.le_refl _) hlt)
      have hne : s + 1 ≠ 0 := by
        intro e; have := congrArg UInt64.toNat e
        rw [UInt64.toNat_add] at this
        have := UInt64.lt_iff_toNat_lt.mp hlt; have := x.toNat_lt; simp at *; omega
      have hs1 := u64_succ s hne
      rw [if_neg (by simp [hsk'])]
      show q ∈ ((forIn (m := Id) rest (res, s + 1) (fun _ p => walkB parents now p)).1.about x).ready.toList
      refine ih res (s + 1) g1 (by rw [r1]; exact UInt64.lt_trans hr (lt_succ s hne)) ?_ ?_ ?_ q hq
      · rw [UInt64.le_iff_toNat_le, hs1]; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
      · intro y h1 h2
        have h1' : s ≤ y := UInt64.le_trans (UInt64.le_of_lt (lt_succ s hne)) h1
        exact (E1.recs y (by rw [r1]; exact UInt64.le_of_lt (UInt64.lt_of_lt_of_le hr h1'))).skipCert (hsk y h1' h2)
      · have hl' : x.toNat - s.toNat < rest.length + 1 := by
          have := hl; simp only [List.length_cons] at this; exact this
        show x.toNat - (s + 1).toNat < rest.length
        rw [hs1]; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    · subst heq
      split
      · exact hq1
      · obtain ⟨s2, r2⟩ := walk_step parents now rest (res, s + 1)
        exact ((s2 g1).1.recs s (by rw [r2]; show res.root ≤ s; rw [r1]; exact UInt64.le_of_lt hr)).ready q hq1

theorem lastSlot_ge (st : State) (r : Slot) (hr : r ∈ st.slots.toList) : r.slot ≤ st.lastSlot := by
  unfold State.lastSlot; simp only [Id.run]; rw [← Array.forIn_toList]
  suffices H : ∀ (l : List Slot) (top : UInt64), top ≤ forIn (m := Id) l top
      (fun r top => if r.slot > top then pure (ForInStep.yield r.slot) else pure (ForInStep.yield top)) ∧
      ∀ r ∈ l, r.slot ≤ forIn (m := Id) l top
        (fun r top => if r.slot > top then pure (ForInStep.yield r.slot) else pure (ForInStep.yield top)) by
    exact (H _ 0).2 r hr
  intro l
  induction l with
  | nil => intro top; exact ⟨UInt64.le_refl _, fun r h => by simp at h⟩
  | cons a rest ih =>
    intro top
    rw [List.forIn_cons]
    by_cases ha : a.slot > top
    · simp only [ha, ite_true]
      obtain ⟨h1, h2⟩ := ih a.slot
      refine ⟨UInt64.le_trans (UInt64.le_of_lt ha) h1, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact h1
      · exact h2 r hr
    · simp only [ha, ite_false]
      obtain ⟨h1, h2⟩ := ih top
      refine ⟨h1, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact UInt64.le_trans (UInt64.not_lt.mp ha) h1
      · exact h2 r hr

theorem skipCert_last (st : State) (y : UInt64) (h : (st.about y).skipCert = true) : y ≤ st.lastSlot := by
  rcases about_mem st y with e | e
  · rw [e] at h; simp [blank] at h
  · have := lastSlot_ge st _ e; rw [about_slot] at this; exact this

theorem spread_eq (st0 : State) (from_ : UInt64) (parents : Array Block) (now : UInt64) :
    ∃ n, n = 18446744073709551612 ∧
      st0.spread from_ parents now = (forIn (m := Id) (List.range' 0 n) (st0, from_) (fun _ p => walkB parents.toList now p)).1 := by
  refine ⟨_, rfl, ?_⟩
  rw [spread_flat]
  refine congrArg Prod.fst (congrArg (forIn (m := Id) (List.range' 0 18446744073709551612) (st0, from_))
    (funext fun _ => funext fun p => ?_))
  simp only [spreadStep, walkB, ← Array.forIn_toList]
  rfl

theorem spread_root (st0 : State) (from_ : UInt64) (parents : Array Block) (now : UInt64) :
    (st0.spread from_ parents now).root = st0.root := by
  obtain ⟨n, _, e⟩ := spread_eq st0 from_ parents now
  rw [e]; exact (walk_step _ _ _ _).2

/-- **The walk reaches.** Each parent is ready at every slot from `from_` up to one after a run of slots certified
skipped (of at most 2⁶⁴ - 5 slots), from a state whose root is before `from_`. -/
theorem spread_clo (st0 : State) (from_ : UInt64) (parents : Array Block) (now : UInt64) (g : Good0 st0) {x : UInt64}
    (hr : st0.root < from_) (hx : from_ ≤ x) (hsk : ∀ y, from_ ≤ y → y < x → (st0.about y).skipCert = true)
    (hb : x.toNat - from_.toNat ≤ 18446744073709551611) :
    ∀ q ∈ parents.toList, q ∈ ((st0.spread from_ parents now).about x).ready.toList := by
  obtain ⟨n, hn, e⟩ := spread_eq st0 from_ parents now
  rw [e]
  refine walk_reach parents.toList now x _ st0 from_ g hr hx hsk ?_
  rw [List.length_range', hn]
  omega

/-! ## What the rules know of what they were told -/

/-- A run of slots certified skipped from just after `q`'s up to `x` (of at most 2⁶⁴ - 5 slots). -/
def Chain (sn : Seen) (q : Block) (x : UInt64) : Prop :=
  q.slot < x ∧ (∀ y, q.slot < y → y < x → isSkipped sn y) ∧ x.toNat - q.slot.toNat ≤ 18446744073709551612

/-- A block readiness is walked from: the root's, or one certified after the root. -/
def Src (sn : Seen) (st : State) (q : Block) : Prop :=
  q = ⟨st.root, st.rootId⟩ ∨ (isCertified sn q ∧ st.root < q.slot)

/-- Past `q`, every slot after the root at the end of a run of certified-skipped slots has `q` ready. -/
def CloFrom (sn : Seen) (st : State) (q : Block) : Prop :=
  ∀ x, st.root < x → Chain sn q x → q ∈ (st.about x).ready.toList

def CloC (sn : Seen) (st : State) : Prop := ∀ q, Src sn st q → CloFrom sn st q

/-- The certificates and blocks told after the root are noted in the records. -/
structure Comp5 (sn : Seen) (st : State) : Prop where
  skip : ∀ y, st.root < y → isSkipped sn y → (st.about y).skipCert = true
  notar : ∀ s id, (9, s, id) ∈ sn.certs → st.root < s → (⟨s, id⟩ : Block) ∈ (st.about s).notarized.toList
  fcert : ∀ s id, (7, s, id) ∈ sn.certs → st.root < s → (st.about s).finalCert = true
  final : ∀ b, isFinal sn b → st.root < b.slot → b ∈ st.final.toList
  held : ∀ h ∈ sn.held, st.root < h.block.slot → (st.about h.block.slot).holds h.block = true

/-- A final block held here, after the root: the highest ready slot is in its window or later (or the
window is the first). -/
def Fin (sn : Seen) (st : State) : Prop :=
  ∀ b p, isFinal sn b → (⟨b, p⟩ : Held) ∈ sn.held → st.root < b.slot → first b.slot = 0 ∨ first b.slot ≤ st.highest

theorem cloq_ext {sn : Seen} {a b : State} {q : Block} (h : CloFrom sn a q) (E : Ext a b) : CloFrom sn b q := by
  intro x hx hc
  exact (E.recs x (UInt64.le_of_lt hx)).ready q (h x (UInt64.lt_of_le_of_lt E.root hx) hc)

theorem comp5_ext {sn : Seen} {a b : State} (h : Comp5 sn a) (E : Ext a b) : Comp5 sn b where
  skip y hy hs := (E.recs y (UInt64.le_of_lt hy)).skipCert (h.skip y (UInt64.lt_of_le_of_lt E.root hy) hs)
  notar s id hm hs := (E.recs s (UInt64.le_of_lt hs)).notarized _ (h.notar s id hm (UInt64.lt_of_le_of_lt E.root hs))
  fcert s id hm hs := (E.recs s (UInt64.le_of_lt hs)).finalCert (h.fcert s id hm (UInt64.lt_of_le_of_lt E.root hs))
  final b hb hs := E.final b (h.final b hb (UInt64.lt_of_le_of_lt E.root hs)) hs
  held hh hm hs := by
    obtain ⟨x, hx, e⟩ := (holds_iff _ _).mp (h.held hh hm (UInt64.lt_of_le_of_lt E.root hs))
    exact (holds_iff _ _).mpr ⟨x, (E.recs _ (UInt64.le_of_lt hs)).held x hx, e⟩

theorem cloC_ext {sn : Seen} {a b : State} (h : CloC sn a) (E : Ext a b)
    (hroot : b.root ≠ a.root → isCertified sn ⟨b.root, b.rootId⟩) : CloC sn b := by
  intro q hq
  apply cloq_ext _ E
  apply h q
  rcases hq with e | ⟨hc, hlt⟩
  · by_cases hr : b.root = a.root
    · left; rw [e, hr, E.rootId hr]
    · right; rw [e]; exact ⟨hroot hr, lt_of_le_of_ne' E.root hr⟩
  · exact Or.inr ⟨hc, UInt64.lt_of_le_of_lt E.root hlt⟩
where
  lt_of_le_of_ne' {a b : UInt64} (h : a ≤ b) (hn : b ≠ a) : a < b :=
    match UInt64.lt_or_eq_of_le h with
    | .inl h => h
    | .inr e => absurd e.symm hn

theorem fin_ext {sn : Seen} {a b : State} (h : Fin sn a) (hr : a.root ≤ b.root) (hh : a.highest ≤ b.highest) : Fin sn b := by
  intro x p hx hp hlt
  rcases h x p hx hp (UInt64.lt_of_le_of_lt hr hlt) with e | e
  · exact Or.inl e
  · exact Or.inr (UInt64.le_trans e hh)

theorem final_certified {sn : Seen} {b : Block} (h : isFinal sn b) : isCertified sn b := by
  rcases h with h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- A root moved past one at or after the start is of a final block. -/
theorem root_cert {r0 : Block} {sn : Seen} {a b : State} (hinv : Inv r0 sn b) (hge : r0.slot ≤ a.root) (hle : a.root ≤ b.root)
    (hne : b.root ≠ a.root) : isCertified sn ⟨b.root, b.rootId⟩ := by
  rcases hinv.root with e | e
  · have : b.root = r0.slot := congrArg Block.slot e
    exact absurd (UInt64.le_antisymm (by rw [this]; exact hge) hle) hne
  · exact final_certified e

/-! ### Operations that keep the root, or the certified blocks -/

theorem hold_root (st : State) (b p : Block) : (st.hold b p).root = st.root := by
  unfold State.hold; dsimp only; split
  · rfl
  · exact put_root _ _

theorem notarizeHeld_root (st : State) (b p : Block) : (st.notarizeHeld b p).root = st.root := by
  unfold State.notarizeHeld; dsimp only; split
  · rw [(tryWaiting_keeps _).2, tryNotarize_root]
  · exact tryNotarize_root _ _ _

theorem safeAgain_root (st : State) : st.safeAgain.root = st.root := by
  unfold State.safeAgain; split
  · exact (fwd_trySafe _).root
  · rfl

theorem certifiedAbove_root (st : State) (b : Block) (now floor : UInt64) : (st.certifiedAbove b now floor).root = st.root := by
  unfold State.certifiedAbove; dsimp only; split
  · rfl
  · have h1 := spread_root (st.put { st.about b.slot with certified := (st.about b.slot).certified.push b }) (b.slot + 1)
      ((Array.emptyWithCapacity 1 : Array Block).push b) now
    rw [put_root] at h1
    generalize (st.put { st.about b.slot with certified := (st.about b.slot).certified.push b }).spread (b.slot + 1) ((Array.emptyWithCapacity 1 : Array Block).push b) now = x at h1 ⊢
    split
    · rw [(fwd_trySafe _).root, h1]
    · exact h1

theorem armFinal_root (st0 : State) (b : Block) (now : UInt64) : (st0.armFinal b now).root = st0.root := by
  unfold State.armFinal
  simp only [Id.run]
  split
  · rw [← Array.forIn_toList]
    refine forIn_value (fun s : State => s.root = st0.root) _ _ _ ?_ rfl
    intro h s hs
    split
    · show (s.parentReady _ _ _).root = _; rw [parentReady_root]; exact hs
    · exact hs
  · rfl

theorem wants_final (st : State) (b : Block) : (st.wants b).final = st.final := by
  unfold State.wants; split
  · rfl
  · exact does_final _ _ _ _

theorem wants_about (st : State) (b : Block) (x : UInt64) : (st.wants b).about x = st.about x := by
  unfold State.wants; split
  · rfl
  · exact does_about _ _ _ _ _

/-- No block gets a certificate noted. -/
def NC (a b : State) : Prop := ∀ y, ∀ q ∈ (b.about y).certified.toList, q ∈ (a.about y).certified.toList

theorem nc_refl (a : State) : NC a a := fun _ _ h => h
theorem nc_trans {a b c : State} (h1 : NC a b) (h2 : NC b c) : NC a c := fun y q h => h1 y q (h2 y q h)
theorem nc_slots {a b : State} (hs : b.slots = a.slots) : NC a b := fun y q h => by rw [about_of_slots hs] at h; exact h
theorem nc_does (a : State) (k : UInt8) (s : UInt64) (id : ByteArray) : NC a (a.does k s id) :=
  nc_slots (does_slots _ _ _ _)

theorem nc_put' (a : State) (x : UInt64) (r : Slot) (hx : r.slot = x) (hr : r.certified = (a.about x).certified) :
    NC a (a.put r) := by
  intro y q hq
  rw [about_put] at hq
  split at hq
  · rename_i e; rw [e, hx]; rw [hr] at hq; exact hq
  · exact hq

theorem nc_tryFinal (st : State) (b : Block) : NC st (st.tryFinal b) := by
  unfold State.tryFinal; dsimp only; split
  · exact nc_refl _
  · exact nc_trans (nc_put' st b.slot { st.about b.slot with over := true } (about_slot _ _) rfl) (nc_does _ _ _ _)

theorem nc_wants (st : State) (b : Block) : NC st (st.wants b) := by
  unfold State.wants; split
  · exact nc_refl _
  · exact nc_does _ _ _ _

theorem nc_tryNotarize (st : State) (b p : Block) : NC st (st.tryNotarize b p).1 := by
  have core : NC st (((st.put { st.about b.slot with voted := b.id }).does 1 b.slot b.id).tryFinal b) :=
    nc_trans (nc_trans (nc_put' st b.slot { st.about b.slot with voted := b.id } (about_slot _ _) rfl) (nc_does _ _ _ _)) (nc_tryFinal _ _)
  unfold State.tryNotarize
  simp only [Id.run]
  split
  · exact nc_refl _
  · split
    · split
      · exact nc_refl _
      · exact core
    · split
      · exact nc_refl _
      · exact core

theorem nc_tryWaiting (st0 : State) : NC st0 st0.tryWaiting := by
  unfold State.tryWaiting
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s => NC st0 s) _ _ _ ?_ (nc_refl _)
  intro r _ s hs
  show NC st0 (forIn (m := Id) r.held s _)
  rw [← Array.forIn_toList]
  refine forIn_mem (fun s => NC st0 s) _ _ _ ?_ hs
  intro hh _ s hs
  exact nc_trans hs (nc_tryNotarize _ _ _)

theorem nc_startTimers (st : State) (slot now : UInt64) : NC st (st.startTimers slot now) := by
  rw [startTimers_eq]; split
  · exact nc_refl _
  · exact nc_slots rfl

theorem nc_parentReady (st0 : State) (slot : UInt64) (p : Block) (now : UInt64) : NC st0 (st0.parentReady slot p now) := by
  unfold State.parentReady
  split
  · exact nc_refl _
  · dsimp only
    have h1 : NC st0 (if among (st0.about slot).ready p = true then st0 else st0.put { st0.about slot with ready := (st0.about slot).ready.push p }) := by
      split
      · exact nc_refl _
      · exact nc_put' st0 slot { st0.about slot with ready := (st0.about slot).ready.push p } (about_slot _ _) rfl
    generalize (if among (st0.about slot).ready p = true then st0 else st0.put { st0.about slot with ready := (st0.about slot).ready.push p }) = s1 at h1
    exact nc_trans (nc_trans (nc_trans h1 (nc_tryWaiting _)) (nc_startTimers _ _ _)) (nc_slots rfl)

theorem nc_armFinal (st0 : State) (b : Block) (now : UInt64) : NC st0 (st0.armFinal b now) := by
  unfold State.armFinal
  simp only [Id.run]
  split
  · rw [← Array.forIn_toList]
    refine forIn_value (fun s => NC st0 s) _ _ _ ?_ (nc_refl _)
    intro h s hs
    split
    · exact nc_trans hs (nc_parentReady _ _ _ _)
    · exact hs
  · exact nc_refl _

theorem nc_tryRoot (st : State) : NC st st.tryRoot := by
  by_cases hb : st.best.slot ≤ st.root
  · have : st.tryRoot = st := by unfold State.tryRoot; simp only [Id.run, hb, ite_true]; rfl
    rw [this]; exact nc_refl _
  · rw [tryRoot_eq st hb]
    have hs : (forIn (m := Id) st.slots (Array.emptyWithCapacity st.slots.size) (keepStep st.best.slot)).toList =
        st.slots.toList.filter (fun s => decide (s.slot ≥ st.best.slot)) := by
      rw [← Array.forIn_toList, keep_slots]; simp
    generalize forIn (m := Id) st.slots (Array.emptyWithCapacity st.slots.size) (keepStep st.best.slot) = S at hs
    generalize forIn (m := Id) st.final (Array.emptyWithCapacity 4) (keepFinal st.best.slot) = F
    generalize forIn (m := Id) st.timers (Array.emptyWithCapacity st.timers.size) (keepTimer st.best.slot) = T
    generalize hm : ({ st with root := st.best.slot, rootId := st.best.id, slots := S, final := F, timers := T } : State) = mid
    have ab : ∀ x, mid.about x = if st.best.slot ≤ x then st.about x else blank x := by
      intro x
      rw [← hm, about_eq, about_eq]
      show (S.toList.find? _).getD _ = _
      rw [hs]
      split
      · rename_i h; rw [find_keep _ _ _ h]
      · rename_i h; rw [find_keep_none _ _ _ (UInt64.not_le.mp h)]; rfl
    refine nc_trans ?_ (nc_does _ _ _ _)
    intro y q hq
    rw [ab] at hq
    split at hq
    · exact hq
    · simp [blank] at hq

theorem nc_settle (st0 : State) (b : Block) (now : UInt64) : NC st0 (st0.settle b now) := by
  unfold State.settle; dsimp only; split
  · exact nc_trans (nc_tryRoot _) (nc_armFinal _ _ _)
  · exact nc_tryRoot _

theorem finalized_pre (st0 : State) (b : Block) :
    let st := if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0
    st.slots = st0.slots ∧ st.root = st0.root ∧ st.final = st0.final ∧ st.rootId = st0.rootId ∧ st.highest = st0.highest := by
  dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem nc_finalized (st0 : State) (b : Block) (now : UInt64) : NC st0 (st0.finalized b now) := by
  unfold State.finalized
  dsimp only
  have h0 := (finalized_pre st0 b).1
  generalize (if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0) = st at h0 ⊢
  split
  · exact nc_slots h0
  · split
    · exact nc_trans (nc_slots h0) (nc_settle _ _ _)
    · exact nc_trans (nc_slots h0) (nc_trans (nc_trans (@nc_slots st ({ st with final := st.final.push b } : State) rfl)
        (nc_wants _ b)) (nc_settle _ b now))

/-! ### The final block's rule, run -/

theorem parentReady_high (st : State) (slot : UInt64) (p : Block) (now : UInt64) (h : st.root < slot) :
    slot ≤ (st.parentReady slot p now).highest := by
  unfold State.parentReady
  split
  · rename_i hle; exact absurd h (UInt64.not_lt.mpr hle)
  · have key : ∀ X : State, slot ≤ (if slot > X.highest then slot else X.highest) := by
      intro X; split
      · exact UInt64.le_refl _
      · exact UInt64.not_lt.mp ‹_›
    exact key _

theorem same_refl (b : Block) : b.same b = true := by simp [Block.same]

theorem arm_loop (b : Block) (now : UInt64) (F : Held → State → Id (ForInStep State))
    (hF : ∀ h st, F h st = pure (ForInStep.yield (if h.block.same b = true then st.parentReady b.slot h.parent now else st))) :
    ∀ (l : List Held) (st : State), Good0 st → st.root < b.slot → (b.slot ≤ st.highest ∨ ∃ h ∈ l, h.block.same b = true) →
      b.slot ≤ (forIn (m := Id) l st F).highest := by
  intro l
  induction l with
  | nil =>
    intro st _ _ hh
    rcases hh with h | ⟨h, hm, _⟩
    · exact h
    · simp at hm
  | cons h rest ih =>
    intro st g hr hh
    have e : forIn (m := Id) (h :: rest) st F =
        forIn (m := Id) rest (if h.block.same b = true then st.parentReady b.slot h.parent now else st) F := by
      rw [List.forIn_cons, hF]; rfl
    rw [e]
    split
    · exact ih _ (step_parentReady _ _ _ _ g).2 (by rw [parentReady_root]; exact hr) (Or.inl (parentReady_high _ _ _ _ hr))
    · rename_i hn
      refine ih st g hr ?_
      rcases hh with h' | ⟨h', hm, hs⟩
      · exact Or.inl h'
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact absurd hs hn
        · exact Or.inr ⟨h', hm, hs⟩

theorem armFinal_high (d : State) (b : Block) (now : UInt64) (g : Good0 d) (hr : d.root < b.slot)
    (hh : (d.about b.slot).holds b = true) : first b.slot = 0 ∨ first b.slot ≤ (d.armFinal b now).highest := by
  unfold State.armFinal
  simp only [Id.run]
  split
  · right
    rw [← Array.forIn_toList]
    refine UInt64.le_trans (first_le _) (arm_loop b now _ ?_ _ d g hr ?_)
    · intro h st
      by_cases hc : h.block.same b = true <;> simp [hc]
    · obtain ⟨h, hm, e⟩ := (holds_iff _ _).mp hh
      exact Or.inr ⟨h, hm, by rw [e]; exact same_refl b⟩
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_and, UInt64.not_lt] at hc
    by_cases h0 : first b.slot = 0
    · exact Or.inl h0
    · exact Or.inr (hc h0)

theorem settle_fin (c : State) (b : Block) (now : UInt64) (g : Good0 c) (hf : b ∈ c.final.toList)
    (hh : (c.about b.slot).holds b = true) (hlt : (c.settle b now).root < b.slot) :
    first b.slot = 0 ∨ first b.slot ≤ (c.settle b now).highest := by
  obtain ⟨E, g1⟩ := step_tryRoot c g
  unfold State.settle at hlt ⊢; dsimp only at hlt ⊢
  split
  · rename_i ha
    rw [if_pos ha, armFinal_root] at hlt
    obtain ⟨x, hx, ex⟩ := (holds_iff _ _).mp hh
    exact armFinal_high _ b now g1 hlt ((holds_iff _ _).mpr ⟨x, (E.recs _ (UInt64.le_of_lt hlt)).held x hx, ex⟩)
  · rename_i ha
    rw [if_neg ha] at hlt
    exact absurd ((among_iff _ _).mpr (E.final b hf hlt)) ha

theorem settle_final (c : State) (b : Block) (now : UInt64) (g : Good0 c) (hf : b ∈ c.final.toList)
    (hlt : (c.settle b now).root < b.slot) : b ∈ (c.settle b now).final.toList :=
  ((step_settle c b now) g).1.final b hf hlt

theorem finalized_fin (st : State) (b : Block) (now : UInt64) (g : Good0 st) (hh : (st.about b.slot).holds b = true)
    (hlt : (st.finalized b now).root < b.slot) :
    (first b.slot = 0 ∨ first b.slot ≤ (st.finalized b now).highest) ∧ b ∈ (st.finalized b now).final.toList := by
  unfold State.finalized at hlt ⊢
  dsimp only at hlt ⊢
  obtain ⟨p1, _, _, _, _⟩ := finalized_pre st b
  generalize (if st.stalled && b.slot > st.standstill then { st with stalled := false } else st) = st1 at p1 hlt ⊢
  have g1 : Good0 st1 := good0_slots p1 g
  have hh1 : (st1.about b.slot).holds b = true := by rw [about_of_slots p1]; exact hh
  split
  · rename_i hle; rw [if_pos hle] at hlt; exact absurd hlt (UInt64.not_lt.mpr hle)
  · rename_i hle; rw [if_neg hle] at hlt
    split
    · rename_i ha; rw [if_pos ha] at hlt
      have hf := (among_iff _ _).mp ha
      exact ⟨settle_fin _ _ _ g1 hf hh1 hlt, settle_final _ _ _ g1 hf hlt⟩
    · rename_i ha; rw [if_neg ha] at hlt
      have hf : b ∈ (({ st1 with final := st1.final.push b } : State).wants b).final.toList := by rw [wants_final]; simp
      have hh2 : ((({ st1 with final := st1.final.push b } : State).wants b).about b.slot).holds b = true := by
        rw [wants_about]; exact hh1
      have g2 : Good0 (({ st1 with final := st1.final.push b } : State).wants b) :=
        (step_wants ({ st1 with final := st1.final.push b } : State) b (good0_slots rfl g1)).2
      exact ⟨settle_fin _ _ _ g2 hf hh2 hlt, settle_final _ _ _ g2 hf hlt⟩

theorem finalized_final (st : State) (b : Block) (now : UInt64) (g : Good0 st)
    (hlt : (st.finalized b now).root < b.slot) : b ∈ (st.finalized b now).final.toList := by
  unfold State.finalized at hlt ⊢
  dsimp only at hlt ⊢
  obtain ⟨p1, _, _, _, _⟩ := finalized_pre st b
  generalize (if st.stalled && b.slot > st.standstill then { st with stalled := false } else st) = st1 at p1 hlt ⊢
  have g1 : Good0 st1 := good0_slots p1 g
  split
  · rename_i hle; rw [if_pos hle] at hlt; exact absurd hlt (UInt64.not_lt.mpr hle)
  · rename_i hle; rw [if_neg hle] at hlt
    split
    · rename_i ha; rw [if_pos ha] at hlt
      exact settle_final _ _ _ g1 ((among_iff _ _).mp ha) hlt
    · rename_i ha; rw [if_neg ha] at hlt
      have hf : b ∈ (({ st1 with final := st1.final.push b } : State).wants b).final.toList := by rw [wants_final]; simp
      exact settle_final _ _ _ (step_wants ({ st1 with final := st1.final.push b } : State) b (good0_slots rfl g1)).2 hf hlt

/-! ### A certificate told -/

section
variable {sn : Seen} {k : UInt8} {s : UInt64} {id : ByteArray}

theorem add_skip {y : UInt64} (h : isSkipped { sn with certs := (k, s, id) :: sn.certs } y) :
    isSkipped sn y ∨ (k = 11 ∧ y = s) := by
  obtain ⟨i', hm⟩ := h
  rcases List.mem_cons.mp hm with e | hm
  · simp only [Prod.mk.injEq] at e; exact Or.inr ⟨e.1.symm, e.2.1⟩
  · exact Or.inl ⟨i', hm⟩

theorem blk_eq {q : Block} {s : UInt64} {id : ByteArray} (h1 : q.slot = s) (h2 : q.id = id) : q = ⟨s, id⟩ := by
  cases q; simp_all

theorem add_cert {q : Block} (h : isCertified { sn with certs := (k, s, id) :: sn.certs } q) :
    isCertified sn q ∨ q = ⟨s, id⟩ := by
  rcases h with h | h | h <;> rcases List.mem_cons.mp h with e | h
  all_goals first
    | (simp only [Prod.mk.injEq] at e; exact Or.inr (blk_eq e.2.1 e.2.2))
    | skip
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr h))

theorem add_cert_kind {q : Block} (h : isCertified { sn with certs := (k, s, id) :: sn.certs } q) (hk : k ≠ 8 ∧ k ≠ 9 ∧ k ≠ 10) :
    isCertified sn q := by
  rcases h with h | h | h <;> rcases List.mem_cons.mp h with e | h
  all_goals first
    | (simp only [Prod.mk.injEq] at e; exact absurd e.1.symm (by first | exact hk.1 | exact hk.2.1 | exact hk.2.2))
    | skip
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem add_9 {s' : UInt64} {i' : ByteArray} (h : (9, s', i') ∈ ({ sn with certs := (k, s, id) :: sn.certs } : Seen).certs) :
    (9, s', i') ∈ sn.certs ∨ (k = 9 ∧ s' = s ∧ i' = id) := by
  rcases List.mem_cons.mp h with e | h
  · simp only [Prod.mk.injEq] at e; exact Or.inr ⟨e.1.symm, e.2.1, e.2.2⟩
  · exact Or.inl h

theorem add_7 {s' : UInt64} {i' : ByteArray} (h : (7, s', i') ∈ ({ sn with certs := (k, s, id) :: sn.certs } : Seen).certs) :
    (7, s', i') ∈ sn.certs ∨ (k = 7 ∧ s' = s) := by
  rcases List.mem_cons.mp h with e | h
  · simp only [Prod.mk.injEq] at e; exact Or.inr ⟨e.1.symm, e.2.1⟩
  · exact Or.inl h

theorem add_final {b : Block} (h : isFinal { sn with certs := (k, s, id) :: sn.certs } b) :
    isFinal sn b ∨ (k = 8 ∧ b = ⟨s, id⟩) ∨ (k = 9 ∧ b = ⟨s, id⟩ ∧ ∃ i', (7, s, i') ∈ sn.certs) ∨
      (k = 7 ∧ b.slot = s ∧ (9, s, b.id) ∈ sn.certs) := by
  rcases h with h | ⟨⟨i', h7⟩, h9⟩
  · rcases List.mem_cons.mp h with e | h
    · simp only [Prod.mk.injEq] at e; exact Or.inr (Or.inl ⟨e.1.symm, blk_eq e.2.1 e.2.2⟩)
    · exact Or.inl (Or.inl h)
  · rcases add_7 h7 with o7 | ⟨hk, hs⟩ <;> rcases add_9 h9 with o9 | ⟨hk', hs', hi'⟩
    · exact Or.inl (Or.inr ⟨⟨i', o7⟩, o9⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hk', blk_eq hs' hi', i', hs' ▸ o7⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hk, hs, hs ▸ o9⟩))
    · rw [hk] at hk'; exact absurd hk' (by decide)

/-- Nothing new is known of what is after the root. -/
theorem comp_same {st : State} {sn' : Seen} (h5 : Comp5 sn st) (hc : CloC sn st) (hf : Fin sn st)
    (hs : ∀ y, isSkipped sn' y → isSkipped sn y ∨ y ≤ st.root)
    (hcert : ∀ q, isCertified sn' q → isCertified sn q ∨ q.slot ≤ st.root)
    (hfin : ∀ b, isFinal sn' b → isFinal sn b ∨ b.slot ≤ st.root)
    (h9 : ∀ s' i', (9, s', i') ∈ sn'.certs → (9, s', i') ∈ sn.certs ∨ s' ≤ st.root)
    (h7 : ∀ s' i', (7, s', i') ∈ sn'.certs → (∃ i'', (7, s', i'') ∈ sn.certs) ∨ s' ≤ st.root)
    (hh : ∀ x ∈ sn'.held, x ∈ sn.held) : Comp5 sn' st ∧ CloC sn' st ∧ Fin sn' st := by
  refine ⟨⟨fun y hy hk => ?_, fun s' i' hm hlt => ?_, fun s' i' hm hlt => ?_, fun b hb hlt => ?_, fun x hx hlt => h5.held x (hh x hx) hlt⟩,
    fun q hq => ?_, fun b p hb hp hlt => ?_⟩
  · rcases hs y hk with h | h
    · exact h5.skip y hy h
    · exact absurd hy (UInt64.not_lt.mpr h)
  · rcases h9 s' i' hm with h | h
    · exact h5.notar s' i' h hlt
    · exact absurd hlt (UInt64.not_lt.mpr h)
  · rcases h7 s' i' hm with ⟨i'', h⟩ | h
    · exact h5.fcert s' i'' h hlt
    · exact absurd hlt (UInt64.not_lt.mpr h)
  · rcases hfin b hb with h | h
    · exact h5.final b h hlt
    · exact absurd hlt (UInt64.not_lt.mpr h)
  · have hq' : Src sn st q := by
      rcases hq with e | ⟨hcq, hlt⟩
      · exact Or.inl e
      · rcases hcert q hcq with h | h
        · exact Or.inr ⟨h, hlt⟩
        · exact absurd hlt (UInt64.not_lt.mpr h)
    have hle : st.root ≤ q.slot := by
      rcases hq with e | ⟨_, hlt⟩
      · rw [e]; exact UInt64.le_refl _
      · exact UInt64.le_of_lt hlt
    intro x hx ⟨c1, c2, c3⟩
    refine hc q hq' x hx ⟨c1, fun y h1 h2 => ?_, c3⟩
    rcases hs y (c2 y h1 h2) with h | h
    · exact h
    · exact absurd (UInt64.lt_of_le_of_lt hle h1) (UInt64.not_lt.mpr h)
  · rcases hfin b hb with h | h
    · exact hf b p h (hh _ hp) hlt
    · exact absurd hlt (UInt64.not_lt.mpr h)

/-- A certificate already among those told. -/
theorem comp_dup {st : State} (h5 : Comp5 sn st) (hc : CloC sn st) (hf : Fin sn st) (hm : (k, s, id) ∈ sn.certs) :
    Comp5 { sn with certs := (k, s, id) :: sn.certs } st ∧ CloC { sn with certs := (k, s, id) :: sn.certs } st ∧
      Fin { sn with certs := (k, s, id) :: sn.certs } st := by
  have mem : ∀ c, c ∈ ({ sn with certs := (k, s, id) :: sn.certs } : Seen).certs → c ∈ sn.certs := by
    intro c hc'; rcases List.mem_cons.mp hc' with e | h
    · rw [e]; exact hm
    · exact h
  refine comp_same h5 hc hf (fun y ⟨i', h⟩ => Or.inl ⟨i', mem _ h⟩) (fun q hq => Or.inl ?_) (fun b hb => Or.inl ?_)
    (fun s' i' h => Or.inl (mem _ h)) (fun s' i' h => Or.inl ⟨i', mem _ h⟩) (fun x hx => hx)
  · rcases hq with h | h | h
    · exact Or.inl (mem _ h)
    · exact Or.inr (Or.inl (mem _ h))
    · exact Or.inr (Or.inr (mem _ h))
  · rcases hb with h | ⟨⟨i', h7⟩, h9⟩
    · exact Or.inl (mem _ h)
    · exact Or.inr ⟨⟨i', mem _ h7⟩, mem _ h9⟩

end

/-- What the rules were told, with one certificate more. -/
abbrev addC (sn : Seen) (k : UInt8) (s : UInt64) (id : ByteArray) : Seen := { sn with certs := (k, s, id) :: sn.certs }

section
variable {sn : Seen} {k : UInt8} {s : UInt64} {id : ByteArray}

theorem chain_conv (hk : k ≠ 11) {q : Block} {x : UInt64} (h : Chain (addC sn k s id) q x) : Chain sn q x :=
  ⟨h.1, fun y h1 h2 => (add_skip (h.2.1 y h1 h2)).resolve_right (fun ⟨e, _⟩ => hk e), h.2.2⟩

theorem cloFrom_conv (hk : k ≠ 11) {st : State} {q : Block} (h : CloFrom sn st q) : CloFrom (addC sn k s id) st q :=
  fun x hx hc => h x hx (chain_conv hk hc)

theorem fin_conv (hk : k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9) {st : State} (h : Fin sn st) : Fin (addC sn k s id) st := by
  intro b p hb hp hlt
  rcases add_final hb with hb | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · exact h b p hb hp hlt
  · exact absurd e hk.2.1
  · exact absurd e hk.2.2
  · exact absurd e hk.1

theorem comp5_conv (hk : k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9 ∧ k ≠ 11) {st : State} (h : Comp5 sn st) : Comp5 (addC sn k s id) st where
  skip y hy hs := h.skip y hy ((add_skip hs).resolve_right (fun ⟨e, _⟩ => hk.2.2.2 e))
  notar s' i' hm hlt := h.notar s' i' ((add_9 hm).resolve_right (fun ⟨e, _⟩ => hk.2.2.1 e)) hlt
  fcert s' i' hm hlt := h.fcert s' i' ((add_7 hm).resolve_right (fun ⟨e, _⟩ => hk.1 e)) hlt
  final b hb hlt := by
    rcases add_final hb with hb | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · exact h.final b hb hlt
    · exact absurd e hk.2.1
    · exact absurd e hk.2.2.1
    · exact absurd e hk.1
  held := h.held

theorem cloC_conv (hk : k ≠ 8 ∧ k ≠ 9 ∧ k ≠ 10 ∧ k ≠ 11) {st : State} (h : CloC sn st) : CloC (addC sn k s id) st := by
  intro q hq
  apply cloFrom_conv hk.2.2.2
  apply h q
  rcases hq with e | ⟨hc, hlt⟩
  · exact Or.inl e
  · exact Or.inr ⟨add_cert_kind hc ⟨hk.1, hk.2.1, hk.2.2.1⟩, hlt⟩

/-- Nothing at all new is known after the root: the certificate's slot is at or below it. -/
theorem comp_low {st : State} (h5 : Comp5 sn st) (hc : CloC sn st) (hf : Fin sn st) (hle : s ≤ st.root) :
    Comp5 (addC sn k s id) st ∧ CloC (addC sn k s id) st ∧ Fin (addC sn k s id) st := by
  refine comp_same h5 hc hf (fun y hy => ?_) (fun q hq => ?_) (fun b hb => ?_) (fun s' i' hm => ?_) (fun s' i' hm => ?_)
    (fun x hx => hx)
  · rcases add_skip hy with h | ⟨_, rfl⟩
    · exact Or.inl h
    · exact Or.inr hle
  · rcases add_cert hq with h | rfl
    · exact Or.inl h
    · exact Or.inr hle
  · rcases add_final hb with h | ⟨_, rfl⟩ | ⟨_, rfl, _⟩ | ⟨_, e, _⟩
    · exact Or.inl h
    · exact Or.inr hle
    · exact Or.inr hle
    · exact Or.inr (e ▸ hle)
  · rcases add_9 hm with h | ⟨_, rfl, _⟩
    · exact Or.inl h
    · exact Or.inr hle
  · rcases add_7 hm with h | ⟨_, rfl⟩
    · exact Or.inl ⟨i', h⟩
    · exact Or.inr hle

/-- A certificate of another kind than those the rules act on (or one they ignore, as a skip already noted). -/
theorem comp_other {st : State} (h5 : Comp5 sn st) (hc : CloC sn st) (hf : Fin sn st)
    (hk : k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9 ∧ k ≠ 10) (h11 : k = 11 → isSkipped sn s) :
    Comp5 (addC sn k s id) st ∧ CloC (addC sn k s id) st ∧ Fin (addC sn k s id) st := by
  refine comp_same h5 hc hf (fun y hy => ?_) (fun q hq => Or.inl (add_cert_kind hq ⟨hk.2.1, hk.2.2.1, hk.2.2.2⟩))
    (fun b hb => ?_) (fun s' i' hm => Or.inl ((add_9 hm).resolve_right (fun ⟨e, _⟩ => hk.2.2.1 e)))
    (fun s' i' hm => Or.inl ⟨i', (add_7 hm).resolve_right (fun ⟨e, _⟩ => hk.1 e)⟩) (fun x hx => hx)
  · rcases add_skip hy with h | ⟨e, rfl⟩
    · exact Or.inl h
    · exact Or.inl (h11 e)
  · rcases add_final hb with h | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · exact Or.inl h
    · exact absurd e hk.2.1
    · exact absurd e hk.2.2.1
    · exact absurd e hk.1

end

theorem succ_facts {a x : UInt64} (h : a < x) : a + 1 ≠ 0 ∧ (a + 1).toNat = a.toNat + 1 ∧ a + 1 ≤ x := by
  have hn : a + 1 ≠ 0 := by
    intro e; have := congrArg UInt64.toNat e
    rw [UInt64.toNat_add] at this
    have := UInt64.lt_iff_toNat_lt.mp h; have := x.toNat_lt; simp at *; omega
  have hs := u64_succ a hn
  refine ⟨hn, hs, ?_⟩
  rw [UInt64.le_iff_toNat_le, hs]; have := UInt64.lt_iff_toNat_lt.mp h; omega

theorem certifiedAbove_among (st : State) (b : Block) (now floor : UInt64) (h : among (st.about b.slot).certified b = true) :
    st.certifiedAbove b now floor = st := by
  unfold State.certifiedAbove; simp [h]

/-- **A block certified: the walk from it.** -/
theorem certAbove_clo {sn' : Seen} (st : State) (b : Block) (now floor : UInt64) (g : Good0 st)
    (hsk : ∀ y, st.root < y → isSkipped sn' y → (st.about y).skipCert = true)
    (hr : st.root ≤ b.slot) (hfl : floor < b.slot) (hnot : b ∉ (st.about b.slot).certified.toList) :
    CloFrom sn' (st.certifiedAbove b now floor) b := by
  unfold State.certifiedAbove; dsimp only
  have hc : ¬ (b.slot ≤ floor || among (st.about b.slot).certified b) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
    exact ⟨UInt64.not_le.mpr hfl, fun h => hnot ((among_iff _ _).mp h)⟩
  rw [if_neg hc]
  obtain ⟨Ep, gp⟩ := step_put_plain' st b.slot { st.about b.slot with certified := (st.about b.slot).certified.push b }
    (about_slot _ _) ⟨fun _ h => h, fun h => h, fun h => h, fun _ h => h, fun _ h => h⟩ rfl rfl rfl rfl rfl g
  intro x hx ⟨c1, c2, c3⟩
  obtain ⟨hne, hs1, hsx⟩ := succ_facts c1
  have hd := spread_clo (st.put { st.about b.slot with certified := (st.about b.slot).certified.push b }) (b.slot + 1)
    ((Array.emptyWithCapacity 1 : Array Block).push b) now gp (x := x)
    (by rw [put_root]; exact UInt64.lt_of_le_of_lt hr (lt_succ _ hne)) hsx
    (fun y h1 h2 => by
      have hy : b.slot < y := UInt64.lt_of_lt_of_le (lt_succ _ hne) h1
      exact (Ep.recs y (by rw [put_root]; exact UInt64.le_of_lt (UInt64.lt_of_le_of_lt hr hy))).skipCert
        (hsk y (UInt64.lt_of_le_of_lt hr hy) (c2 y hy h2)))
    (by rw [hs1]; omega) b (by simp)
  obtain ⟨Es, gs⟩ := step_spread (st.put { st.about b.slot with certified := (st.about b.slot).certified.push b }) (b.slot + 1)
    ((Array.emptyWithCapacity 1 : Array Block).push b) now gp
  generalize (st.put { st.about b.slot with certified := (st.about b.slot).certified.push b }).spread (b.slot + 1)
    ((Array.emptyWithCapacity 1 : Array Block).push b) now = d at hd hx Es gs ⊢
  by_cases hw : d.waitsSafe = true
  · rw [if_pos hw] at hx ⊢
    exact ((step_trySafe d) gs).1.recs x (UInt64.le_of_lt hx) |>.ready b hd
  · rw [if_neg hw]; exact hd

/-! ### Each certificate -/

/-- What is known before an event: the records one per slot, the completeness, the final block's rule, the
invariant of `VoterRefines`, the root not before the start. -/
structure Pre (r0 : Block) (sn : Seen) (st0 : State) : Prop where
  g : Good0 st0
  h5 : Comp5 sn st0
  hc : CloC sn st0
  hf : Fin sn st0
  hi : Inv r0 sn st0
  hge : r0.slot ≤ st0.root

def Post (sn : Seen) (st : State) : Prop := Comp5 sn st ∧ CloC sn st ∧ Fin sn st

section
variable {r0 : Block} {sn : Seen} {st0 : State} {s : UInt64} {id : ByteArray} {now : UInt64}

theorem src_back {sn' : Seen} {a b : State} (E : Ext a b) (hr : b.root = a.root) {q : Block} (hq : Src sn' b q)
    (hc : ∀ q, isCertified sn' q → isCertified sn q) : Src sn a q := by
  rcases hq with e | ⟨h, hl⟩
  · left; rw [e, hr, E.rootId hr]
  · right; rw [hr] at hl; exact ⟨hc q h, hl⟩

theorem comp_k10 (P : Pre r0 sn st0) (hlt : st0.root < s) (hn : ¬ among (st0.about s).certified ⟨s, id⟩ = true) :
    Post (addC sn 10 s id) ((st0.wants ⟨s, id⟩).certifiedBlock ⟨s, id⟩ now) := by
  obtain ⟨E, _⟩ := step_trans (step_wants st0 ⟨s, id⟩) (step_certifiedBlock _ ⟨s, id⟩ now) P.g
  have hw : (st0.wants ⟨s, id⟩).root = st0.root := (fwd_wants _ _).root
  have hr : ((st0.wants ⟨s, id⟩).certifiedBlock ⟨s, id⟩ now).root = st0.root := by
    unfold State.certifiedBlock; rw [certifiedAbove_root, hw]
  refine ⟨comp5_conv ⟨by decide, by decide, by decide, by decide⟩ (comp5_ext P.h5 E), ?_,
    fin_conv ⟨by decide, by decide, by decide⟩ (fin_ext P.hf E.root E.hmono)⟩
  intro q hq
  rcases hq with e | ⟨hcq, hlq⟩
  · exact cloq_ext (cloFrom_conv (by decide) (P.hc q (Or.inl (by rw [e, hr, E.rootId hr])))) E
  · rcases add_cert hcq with hcq | rfl
    · rw [hr] at hlq; exact cloq_ext (cloFrom_conv (by decide) (P.hc q (Or.inr ⟨hcq, hlq⟩))) E
    · unfold State.certifiedBlock
      refine certAbove_clo _ _ _ _ (step_wants st0 _ P.g).2 (fun y hy hs => ?_) ?_ ?_ ?_
      · rw [wants_about]; rw [hw] at hy
        exact P.h5.skip y hy ((add_skip hs).resolve_right (fun ⟨e, _⟩ => absurd e (by decide)))
      · rw [hw]; exact UInt64.le_of_lt hlt
      · rw [hw]; exact hlt
      · rw [wants_about]; intro hm; exact hn ((among_iff _ _).mpr hm)

theorem comp_k10_old (P : Pre r0 sn st0) (hm : among (st0.about s).certified ⟨s, id⟩ = true) :
    Post (addC sn 10 s id) (st0.certifiedBlock ⟨s, id⟩ now) := by
  show Post _ (st0.certifiedAbove ⟨s, id⟩ now st0.root)
  rw [certifiedAbove_among st0 ⟨s, id⟩ now st0.root hm]
  have hcb : isCertified sn ⟨s, id⟩ := (P.hi.about s).certified _ ((among_iff _ _).mp hm)
  refine comp_same P.h5 P.hc P.hf (fun y hy => Or.inl ((add_skip hy).resolve_right (fun ⟨e, _⟩ => absurd e (by decide))))
    (fun q hq => ?_) (fun b hb => Or.inl ?_) (fun s' i' hm => Or.inl ((add_9 hm).resolve_right (fun ⟨e, _⟩ => absurd e (by decide))))
    (fun s' i' hm => Or.inl ⟨i', (add_7 hm).resolve_right (fun ⟨e, _⟩ => absurd e (by decide))⟩) (fun x hx => hx)
  · rcases add_cert hq with h | rfl
    · exact Or.inl h
    · exact Or.inl hcb
  · rcases add_final hb with h | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · exact h
    all_goals exact absurd e (by decide)

theorem comp_k9_dup (P : Pre r0 sn st0) (hm : among (st0.about s).notarized ⟨s, id⟩ = true) :
    Post (addC sn 9 s id) st0 :=
  comp_dup P.h5 P.hc P.hf ((P.hi.about s).notarized _ ((among_iff _ _).mp hm)).2

theorem comp_k7_old (P : Pre r0 sn st0) (hm : (st0.about s).finalCert = true) : Post (addC sn 7 s id) st0 := by
  obtain ⟨i', h7⟩ := (P.hi.about s).finalCert hm
  rw [about_slot] at h7
  refine comp_same P.h5 P.hc P.hf (fun y hy => Or.inl ((add_skip hy).resolve_right (fun ⟨e, _⟩ => absurd e (by decide))))
    (fun q hq => Or.inl (add_cert_kind hq ⟨by decide, by decide, by decide⟩)) (fun b hb => Or.inl ?_)
    (fun s' i' hm => Or.inl ((add_9 hm).resolve_right (fun ⟨e, _⟩ => absurd e (by decide)))) (fun s' i'' hm => ?_) (fun x hx => hx)
  · rcases add_final hb with h | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, e, h9⟩
    · exact h
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · exact Or.inr ⟨⟨i', e ▸ h7⟩, e ▸ h9⟩
  · rcases add_7 hm with h | ⟨_, rfl⟩
    · exact Or.inl ⟨i'', h⟩
    · exact Or.inl ⟨i', h7⟩

theorem comp_k11 (P : Pre r0 sn st0) (hlt : st0.root < s) (hn : (st0.about s).skipCert = false) :
    Post (addC sn 11 s id) ((st0.put { st0.about s with skipCert := true }).spread (s + 1) (st0.about s).ready now) := by
  obtain ⟨Ec, gc⟩ := step_put_plain' st0 s { st0.about s with skipCert := true } (about_slot _ _)
    ⟨fun _ h => h, fun _ => rfl, fun h => h, fun _ h => h, fun _ h => h⟩ rfl rfl rfl rfl rfl P.g
  obtain ⟨Es, _⟩ := step_spread (st0.put { st0.about s with skipCert := true }) (s + 1) (st0.about s).ready now gc
  have E := ext_trans Ec Es
  have hr : ((st0.put { st0.about s with skipCert := true }).spread (s + 1) (st0.about s).ready now).root = st0.root := by
    rw [spread_root, put_root]
  have hcs : ((st0.put { st0.about s with skipCert := true }).about s).skipCert = true := by
    rw [about_put, if_pos (about_slot st0 s).symm]
  have h5 := comp5_ext P.h5 E
  refine ⟨⟨fun y hy hs => ?_, fun s' i' hm hl => h5.notar s' i' ((add_9 hm).resolve_right (fun ⟨e, _⟩ => absurd e (by decide))) hl,
    fun s' i' hm hl => h5.fcert s' i' ((add_7 hm).resolve_right (fun ⟨e, _⟩ => absurd e (by decide))) hl,
    fun b hb hl => ?_, h5.held⟩, ?_, fin_conv ⟨by decide, by decide, by decide⟩ (fin_ext P.hf E.root E.hmono)⟩
  · rcases add_skip hs with h | ⟨_, rfl⟩
    · exact h5.skip y hy h
    · exact (Es.recs y (UInt64.le_of_lt hy)).skipCert hcs
  · rcases add_final hb with h | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · exact h5.final b h hl
    all_goals exact absurd e (by decide)
  · intro q hq x hx hch
    have hq' : Src sn st0 q := src_back E hr hq (fun q h => add_cert_kind h ⟨by decide, by decide, by decide⟩)
    rw [hr] at hx
    by_cases hp : q.slot < s ∧ s < x
    · have hch1 : Chain sn q s := ⟨hp.1, fun y h1 h2 => (add_skip (hch.2.1 y h1 (UInt64.lt_trans h2 hp.2))).resolve_right
          (fun ⟨_, e⟩ => absurd e (fun e' => absurd h2 (by rw [e']; exact UInt64.lt_irrefl _))), by
          have := hch.2.2; have := UInt64.lt_iff_toNat_lt.mp hp.2; omega⟩
      have hq1 := P.hc q hq' s hlt hch1
      obtain ⟨_, hs1, hsx⟩ := succ_facts hp.2
      refine spread_clo _ (s + 1) _ now gc (by rw [put_root]; exact UInt64.lt_trans hlt (lt_succ _ (succ_facts hp.2).1))
        hsx (fun y h1 h2 => ?_) (by have := hch.2.2; have := UInt64.lt_iff_toNat_lt.mp hp.1; rw [hs1]; omega) q hq1
      have hy : s < y := UInt64.lt_of_lt_of_le (lt_succ _ (succ_facts hp.2).1) h1
      have hsk := (add_skip (hch.2.1 y (UInt64.lt_trans hp.1 hy) h2)).resolve_right
        (fun ⟨_, e⟩ => absurd hy (by rw [e]; exact UInt64.lt_irrefl _))
      exact (Ec.recs y (by rw [put_root]; exact UInt64.le_of_lt (UInt64.lt_trans hlt hy))).skipCert
        (P.h5.skip y (UInt64.lt_trans hlt hy) hsk)
    · have hch0 : Chain sn q x := ⟨hch.1, fun y h1 h2 => (add_skip (hch.2.1 y h1 h2)).resolve_right
          (fun ⟨_, e⟩ => hp ⟨e ▸ h1, e ▸ h2⟩), hch.2.2⟩
      exact (E.recs x (by rw [hr]; exact UInt64.le_of_lt hx)).ready q (P.hc q hq' x hx hch0)

end

section
variable {r0 : Block} {sn : Seen} {st0 : State} {s : UInt64} {id : ByteArray} {now : UInt64}

theorem lt_of_le_ne {a b : UInt64} (h : a ≤ b) (hn : b ≠ a) : a < b :=
  match UInt64.lt_or_eq_of_le h with
  | .inl h => h
  | .inr e => absurd e.symm hn

theorem comp_k9 (P : Pre r0 sn st0) (hlt : st0.root < s) (hn : ¬ among (st0.about s).notarized ⟨s, id⟩ = true)
    (hinv : Inv r0 (addC sn 9 s id) (if (st0.about s).finalCert = true then
      ((((st0.put { st0.about s with notarized := (st0.about s).notarized.push ⟨s, id⟩ }).tryFinal ⟨s, id⟩).wants ⟨s, id⟩).certifiedBlock ⟨s, id⟩ now).finalized ⟨s, id⟩ now
      else (((st0.put { st0.about s with notarized := (st0.about s).notarized.push ⟨s, id⟩ }).tryFinal ⟨s, id⟩).wants ⟨s, id⟩).certifiedBlock ⟨s, id⟩ now)) :
    Post (addC sn 9 s id) (if (st0.about s).finalCert = true then
      ((((st0.put { st0.about s with notarized := (st0.about s).notarized.push ⟨s, id⟩ }).tryFinal ⟨s, id⟩).wants ⟨s, id⟩).certifiedBlock ⟨s, id⟩ now).finalized ⟨s, id⟩ now
      else (((st0.put { st0.about s with notarized := (st0.about s).notarized.push ⟨s, id⟩ }).tryFinal ⟨s, id⟩).wants ⟨s, id⟩).certifiedBlock ⟨s, id⟩ now) := by
  have s1 := step_put_plain' st0 s { st0.about s with notarized := (st0.about s).notarized.push ⟨s, id⟩ } (about_slot _ _)
    ⟨fun _ h => h, fun h => h, fun h => h, fun x hx => by simp [hx], fun _ h => h⟩ rfl rfl rfl rfl rfl
  have nc1 := nc_put' st0 s { st0.about s with notarized := (st0.about s).notarized.push ⟨s, id⟩ } (about_slot _ _) rfl
  generalize hc1 : st0.put { st0.about s with notarized := (st0.about s).notarized.push ⟨s, id⟩ } = c1 at s1 nc1 hinv ⊢
  have hb1 : (⟨s, id⟩ : Block) ∈ (c1.about s).notarized.toList := by
    rw [← hc1, about_put, if_pos (about_slot st0 s).symm]; simp
  have hr1 : c1.root = st0.root := by rw [← hc1, put_root]
  have s3 := step_trans (step_trans s1 (step_tryFinal c1 ⟨s, id⟩)) (step_wants _ ⟨s, id⟩)
  have nc3 := nc_trans (nc_trans nc1 (nc_tryFinal c1 ⟨s, id⟩)) (nc_wants _ ⟨s, id⟩)
  have hr3 : ((c1.tryFinal ⟨s, id⟩).wants ⟨s, id⟩).root = st0.root := by rw [(fwd_wants _ _).root, tryFinal_root, hr1]
  obtain ⟨E1, g1⟩ := s1 P.g
  generalize hc3 : (c1.tryFinal ⟨s, id⟩).wants ⟨s, id⟩ = c3 at s3 nc3 hr3 hinv ⊢
  obtain ⟨E3, g3⟩ := s3 P.g
  have E13 : Ext c1 c3 := by rw [← hc3]; exact ext_trans ((step_tryFinal c1 _) g1).1 ((step_wants _ _) ((step_tryFinal c1 _) g1).2).1
  obtain ⟨E34, g4⟩ := step_certifiedBlock c3 ⟨s, id⟩ now g3
  have hr4 : (c3.certifiedBlock ⟨s, id⟩ now).root = st0.root := by unfold State.certifiedBlock; rw [certifiedAbove_root, hr3]
  have E4 := ext_trans E3 E34
  -- what is known at `c4`, but for the final block
  have k9 : (9 : UInt8) ≠ 11 := by decide
  have h5 := comp5_ext P.h5 E4
  have skip4 : ∀ y, (c3.certifiedBlock ⟨s, id⟩ now).root < y → isSkipped (addC sn 9 s id) y →
      ((c3.certifiedBlock ⟨s, id⟩ now).about y).skipCert = true := fun y hy hs =>
    h5.skip y hy ((add_skip hs).resolve_right (fun ⟨e, _⟩ => absurd e (by decide)))
  have notar4 : ∀ s' i', (9, s', i') ∈ (addC sn 9 s id).certs → (c3.certifiedBlock ⟨s, id⟩ now).root < s' →
      (⟨s', i'⟩ : Block) ∈ ((c3.certifiedBlock ⟨s, id⟩ now).about s').notarized.toList := by
    intro s' i' hm hl
    rcases add_9 hm with h | ⟨_, rfl, rfl⟩
    · exact h5.notar s' i' h hl
    · exact (ext_trans E13 E34).recs s' (UInt64.le_of_lt hl) |>.notarized _ hb1
  have fcert4 : ∀ s' i', (7, s', i') ∈ (addC sn 9 s id).certs → (c3.certifiedBlock ⟨s, id⟩ now).root < s' →
      ((c3.certifiedBlock ⟨s, id⟩ now).about s').finalCert = true := fun s' i' hm hl =>
    h5.fcert s' i' ((add_7 hm).resolve_right (fun ⟨e, _⟩ => absurd e (by decide))) hl
  have clo4 : CloC (addC sn 9 s id) (c3.certifiedBlock ⟨s, id⟩ now) := by
    intro q hq
    rcases hq with e | ⟨hcq, hlq⟩
    · exact cloq_ext (cloFrom_conv k9 (P.hc q (Or.inl (by rw [e, hr4, E4.rootId hr4])))) E4
    · rw [hr4] at hlq
      rcases add_cert hcq with hcq | rfl
      · exact cloq_ext (cloFrom_conv k9 (P.hc q (Or.inr ⟨hcq, hlq⟩))) E4
      · by_cases hm : (⟨s, id⟩ : Block) ∈ (st0.about s).certified.toList
        · exact cloq_ext (cloFrom_conv k9 (P.hc _ (Or.inr ⟨(P.hi.about s).certified _ hm, hlq⟩))) E4
        · unfold State.certifiedBlock
          refine certAbove_clo _ _ _ _ g3 (fun y hy hs => ?_) (by rw [hr3]; exact UInt64.le_of_lt hlt) (by rw [hr3]; exact hlt)
            (fun h => hm (nc3 s _ h))
          rw [hr3] at hy
          exact (E3.recs y (by rw [hr3]; exact UInt64.le_of_lt hy)).skipCert
            (P.h5.skip y hy ((add_skip hs).resolve_right (fun ⟨e, _⟩ => absurd e (by decide))))
  generalize hc4 : c3.certifiedBlock ⟨s, id⟩ now = c4 at E34 g4 hr4 E4 h5 skip4 notar4 fcert4 clo4 hinv ⊢
  split
  · rename_i hfc
    rw [if_pos hfc] at hinv
    obtain ⟨EF, _⟩ := step_finalized c4 ⟨s, id⟩ now g4
    have E := ext_trans E4 EF
    refine ⟨⟨fun y hy hs => (EF.recs y (UInt64.le_of_lt hy)).skipCert (skip4 y (UInt64.lt_of_le_of_lt EF.root hy) hs),
      fun s' i' hm hl => (EF.recs s' (UInt64.le_of_lt hl)).notarized _ (notar4 s' i' hm (UInt64.lt_of_le_of_lt EF.root hl)),
      fun s' i' hm hl => (EF.recs s' (UInt64.le_of_lt hl)).finalCert (fcert4 s' i' hm (UInt64.lt_of_le_of_lt EF.root hl)),
      fun b hb hl => ?_, (comp5_ext P.h5 E).held⟩,
      cloC_ext clo4 EF (root_cert hinv (by rw [hr4]; exact P.hge) EF.root), fun b p hb hp hl => ?_⟩
    · rcases add_final hb with h | ⟨e, _⟩ | ⟨_, rfl, _⟩ | ⟨e, _⟩
      · exact (comp5_ext P.h5 E).final b h hl
      · exact absurd e (by decide)
      · exact finalized_final c4 _ now g4 hl
      · exact absurd e (by decide)
    · rcases add_final hb with h | ⟨e, _⟩ | ⟨_, rfl, _⟩ | ⟨e, _⟩
      · exact fin_ext P.hf E.root E.hmono b p h hp hl
      · exact absurd e (by decide)
      · have hh0 := P.h5.held _ hp hlt
        obtain ⟨x, hx, ex⟩ := (holds_iff _ _).mp hh0
        have hl4 : c4.root < s := UInt64.lt_of_le_of_lt EF.root hl
        exact (finalized_fin c4 _ now g4 ((holds_iff _ _).mpr ⟨x, (E4.recs s (UInt64.le_of_lt hl4)).held x hx, ex⟩) hl).1
      · exact absurd e (by decide)
  · rename_i hfc
    have nf : ∀ b, isFinal (addC sn 9 s id) b → isFinal sn b := by
      intro b hb
      rcases add_final hb with h | ⟨e, _⟩ | ⟨_, rfl, i', h7⟩ | ⟨e, _⟩
      · exact h
      · exact absurd e (by decide)
      · exact absurd (P.h5.fcert s i' h7 hlt) hfc
      · exact absurd e (by decide)
    exact ⟨⟨skip4, notar4, fcert4, fun b hb hl => h5.final b (nf b hb) hl, h5.held⟩, clo4,
      fun b p hb hp hl => fin_ext P.hf E4.root E4.hmono b p (nf b hb) hp hl⟩

theorem comp_k8 (P : Pre r0 sn st0) (hlt : st0.root < s)
    (hinv : Inv r0 (addC sn 8 s id) ((st0.finalized ⟨s, id⟩ now).certifiedAbove ⟨s, id⟩ now st0.root)) :
    Post (addC sn 8 s id) ((st0.finalized ⟨s, id⟩ now).certifiedAbove ⟨s, id⟩ now st0.root) := by
  obtain ⟨E1, g1⟩ := step_finalized st0 ⟨s, id⟩ now P.g
  have nc1 := nc_finalized st0 ⟨s, id⟩ now
  have ff := finalized_final st0 ⟨s, id⟩ now P.g
  have fz := finalized_fin st0 ⟨s, id⟩ now P.g
  generalize hc1 : st0.finalized ⟨s, id⟩ now = c1 at E1 g1 nc1 ff fz hinv ⊢
  obtain ⟨E2, _⟩ := step_certifiedAbove c1 ⟨s, id⟩ now st0.root g1
  have hr2 : (c1.certifiedAbove ⟨s, id⟩ now st0.root).root = c1.root := certifiedAbove_root _ _ _ _
  have E := ext_trans E1 E2
  have h5 := comp5_ext P.h5 E
  have k8 : (8 : UInt8) ≠ 11 := by decide
  have spreadPart : c1.root ≤ s → CloFrom (addC sn 8 s id) (c1.certifiedAbove ⟨s, id⟩ now st0.root) ⟨s, id⟩ := by
    intro hle
    by_cases hm : (⟨s, id⟩ : Block) ∈ (c1.about s).certified.toList
    · exact cloq_ext (cloFrom_conv k8 (P.hc _ (Or.inr ⟨(P.hi.about s).certified _ (nc1 s _ hm), hlt⟩))) E
    · refine certAbove_clo c1 _ now st0.root g1 (fun y hy hs => ?_) hle hlt hm
      exact (comp5_ext P.h5 E1).skip y hy ((add_skip hs).resolve_right (fun ⟨e, _⟩ => absurd e (by decide)))
  generalize hc2 : c1.certifiedAbove ⟨s, id⟩ now st0.root = c2 at E2 hr2 E h5 spreadPart hinv ⊢
  refine ⟨⟨fun y hy hs => h5.skip y hy ((add_skip hs).resolve_right (fun ⟨e, _⟩ => absurd e (by decide))),
    fun s' i' hm hl => h5.notar s' i' ((add_9 hm).resolve_right (fun ⟨e, _⟩ => absurd e (by decide))) hl,
    fun s' i' hm hl => h5.fcert s' i' ((add_7 hm).resolve_right (fun ⟨e, _⟩ => absurd e (by decide))) hl,
    fun b hb hl => ?_, h5.held⟩, fun q hq => ?_, fun b p hb hp hl => ?_⟩
  · rcases add_final hb with h | ⟨_, rfl⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · exact h5.final b h hl
    · exact E2.final _ (ff (by rw [← hr2]; exact hl)) hl
    · exact absurd e (by decide)
    · exact absurd e (by decide)
  · rcases hq with e | ⟨hcq, hlq⟩
    · by_cases hr : c2.root = st0.root
      · exact cloq_ext (cloFrom_conv k8 (P.hc q (Or.inl (by rw [e, hr, E.rootId hr])))) E
      · have hc := root_cert hinv P.hge E.root hr
        rcases add_cert hc with hc | e'
        · rw [e]; exact cloq_ext (cloFrom_conv k8 (P.hc _ (Or.inr ⟨hc, lt_of_le_ne E.root hr⟩))) E
        · rw [e, e']
          have : c2.root = s := congrArg Block.slot e'
          exact spreadPart (by rw [← hr2, this]; exact UInt64.le_refl _)
    · rcases add_cert hcq with hcq | rfl
      · exact cloq_ext (cloFrom_conv k8 (P.hc q (Or.inr ⟨hcq, UInt64.lt_of_le_of_lt E.root hlq⟩))) E
      · exact spreadPart (by rw [← hr2]; exact UInt64.le_of_lt hlq)
  · rcases add_final hb with h | ⟨_, rfl⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · exact fin_ext P.hf E.root E.hmono b p h hp hl
    · have hh0 : (st0.about s).holds ⟨s, id⟩ = true := P.h5.held ⟨⟨s, id⟩, p⟩ hp hlt
      have hl1 : c1.root < s := by rw [← hr2]; exact hl
      rcases (fz hh0 hl1).1 with h | h
      · exact Or.inl h
      · exact Or.inr (UInt64.le_trans h E2.hmono)
    · exact absurd e (by decide)
    · exact absurd e (by decide)

theorem fz_loop (now : UInt64) : ∀ (l : List Block) (st : State), Good0 st →
    Ext st (forIn (m := Id) l st (fun x st => pure (ForInStep.yield (st.finalized x now)))) ∧
    Good0 (forIn (m := Id) l st (fun x st => pure (ForInStep.yield (st.finalized x now)))) ∧
    ∀ x ∈ l, (forIn (m := Id) l st (fun x st => pure (ForInStep.yield (st.finalized x now)))).root < x.slot →
      x ∈ (forIn (m := Id) l st (fun x st => pure (ForInStep.yield (st.finalized x now)))).final.toList ∧
      ((st.about x.slot).holds x = true →
        first x.slot = 0 ∨ first x.slot ≤ (forIn (m := Id) l st (fun x st => pure (ForInStep.yield (st.finalized x now)))).highest) := by
  intro l
  induction l with
  | nil => intro st g; exact ⟨ext_refl _, g, fun x hx => by simp at hx⟩
  | cons x rest ih =>
    intro st g
    have e : forIn (m := Id) (x :: rest) st (fun x st => pure (ForInStep.yield (st.finalized x now))) =
        forIn (m := Id) rest (st.finalized x now) (fun x st => pure (ForInStep.yield (st.finalized x now))) := by
      rw [List.forIn_cons]; rfl
    rw [e]
    obtain ⟨E1, g1⟩ := step_finalized st x now g
    obtain ⟨E2, g2, H⟩ := ih _ g1
    refine ⟨ext_trans E1 E2, g2, fun x' hm hl => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · have hl1 := UInt64.lt_of_le_of_lt E2.root hl
      refine ⟨E2.final _ (finalized_final st _ now g hl1) hl, fun hh => ?_⟩
      rcases (finalized_fin st _ now g hh hl1).1 with h | h
      · exact Or.inl h
      · exact Or.inr (UInt64.le_trans h E2.hmono)
    · obtain ⟨h1, h2⟩ := H x' hm hl
      refine ⟨h1, fun hh => h2 ?_⟩
      obtain ⟨y, hy, ey⟩ := (holds_iff _ _).mp hh
      exact (holds_iff _ _).mpr ⟨y, (E1.recs _ (UInt64.le_of_lt (UInt64.lt_of_le_of_lt E2.root hl))).held y hy, ey⟩

theorem comp_k7 (P : Pre r0 sn st0) (hlt : st0.root < s) (hn : (st0.about s).finalCert = false)
    (hinv : Inv r0 (addC sn 7 s id) (forIn (m := Id) (st0.about s).notarized.toList (st0.put { st0.about s with finalCert := true })
      (fun x st => pure (ForInStep.yield (st.finalized x now))))) :
    Post (addC sn 7 s id) (forIn (m := Id) (st0.about s).notarized.toList (st0.put { st0.about s with finalCert := true })
      (fun x st => pure (ForInStep.yield (st.finalized x now)))) := by
  obtain ⟨Ec, gc⟩ := step_put_plain' st0 s { st0.about s with finalCert := true } (about_slot _ _)
    ⟨fun _ h => h, fun h => h, fun _ => rfl, fun _ h => h, fun _ h => h⟩ rfl rfl rfl rfl rfl P.g
  have hfc : ((st0.put { st0.about s with finalCert := true }).about s).finalCert = true := by
    rw [about_put, if_pos (about_slot st0 s).symm]
  have hab : ∀ b, ((st0.put { st0.about s with finalCert := true }).about s).holds b = (st0.about s).holds b := by
    intro b; rw [about_put, if_pos (about_slot st0 s).symm]; rfl
  obtain ⟨EL, _, H⟩ := fz_loop now (st0.about s).notarized.toList _ gc
  generalize forIn (m := Id) (st0.about s).notarized.toList (st0.put { st0.about s with finalCert := true })
    (fun x st => pure (ForInStep.yield (st.finalized x now))) = c at EL H hinv ⊢
  have E := ext_trans Ec EL
  have h5 := comp5_ext P.h5 E
  have nb : ∀ b, b.slot = s → (9, s, b.id) ∈ sn.certs → b ∈ (st0.about s).notarized.toList := by
    intro b e h9
    have := P.h5.notar s b.id h9 hlt
    rwa [← blk_eq e rfl] at this
  refine ⟨⟨fun y hy hs => h5.skip y hy ((add_skip hs).resolve_right (fun ⟨e, _⟩ => absurd e (by decide))),
    fun s' i' hm hl => h5.notar s' i' ((add_9 hm).resolve_right (fun ⟨e, _⟩ => absurd e (by decide))) hl,
    fun s' i' hm hl => ?_, fun b hb hl => ?_, h5.held⟩,
    cloC_conv ⟨by decide, by decide, by decide, by decide⟩
      (cloC_ext P.hc E (fun hr => add_cert_kind (root_cert hinv P.hge E.root hr) ⟨by decide, by decide, by decide⟩)),
    fun b p hb hp hl => ?_⟩
  · rcases add_7 hm with h | ⟨_, rfl⟩
    · exact h5.fcert s' i' h hl
    · exact (EL.recs _ (UInt64.le_of_lt hl)).finalCert hfc
  · rcases add_final hb with h | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, e, h9⟩
    · exact h5.final b h hl
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · exact (H b (nb b e h9) (e ▸ hl)).1
  · rcases add_final hb with h | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, e, h9⟩
    · exact fin_ext P.hf E.root E.hmono b p h hp hl
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · have hh0 : (st0.about b.slot).holds b = true := P.h5.held ⟨b, p⟩ hp (by rw [e]; exact hlt)
      have hh1 : ((st0.put { st0.about s with finalCert := true }).about b.slot).holds b = true := by
        rw [e, hab]; rw [e] at hh0; exact hh0
      exact (H b (nb b e h9) hl).2 hh1

end

section
variable {r0 : Block} {sn : Seen} {st0 : State}

theorem comp_certificate (P : Pre r0 sn st0) (k : UInt8) (s : UInt64) (id : ByteArray) (now : UInt64)
    (hinv : Inv r0 (addC sn k s id) (st0.certificate k s id now)) : Post (addC sn k s id) (st0.certificate k s id now) := by
  unfold State.certificate at hinv ⊢
  simp only [Id.run] at hinv ⊢
  split
  · rename_i h1; exact (comp_low P.h5 P.hc P.hf (by simpa using h1) : Post _ st0)
  · rename_i h1
    have hlt : st0.root < s := UInt64.not_le.mp (by simpa using h1)
    rw [if_neg h1] at hinv
    split
    · rename_i h10
      have e : k = 10 := by simpa using h10
      subst e
      split
      · rename_i hn; exact comp_k10 P hlt (by simpa using hn)
      · rename_i hn; exact comp_k10_old P (by simpa using hn)
    · rename_i h10
      rw [if_neg h10] at hinv
      split
      · rename_i h9
        have e : k = 9 := by simpa using h9
        subst e
        rw [if_pos h9] at hinv
        split
        · rename_i hm; exact comp_k9_dup P hm
        · rename_i hm; rw [if_neg hm] at hinv; exact comp_k9 P hlt hm hinv
      · rename_i h9
        rw [if_neg h9] at hinv
        split
        · rename_i h7
          have e : k = 7 := by simpa using h7
          subst e
          rw [if_pos h7] at hinv
          split
          · rename_i hm; exact comp_k7_old P hm
          · rename_i hm
            rw [if_neg hm] at hinv
            rw [← Array.forIn_toList] at hinv ⊢
            exact comp_k7 P hlt (by simpa using hm) hinv
        · rename_i h7
          rw [if_neg h7] at hinv
          split
          · rename_i h8
            have e : k = 8 := by simpa using h8
            subst e
            rw [if_pos h8] at hinv
            exact comp_k8 P hlt hinv
          · rename_i h8
            have hk : k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9 ∧ k ≠ 10 :=
              ⟨by simpa using h7, by simpa using h8, by simpa using h9, by simpa using h10⟩
            split
            · rename_i h11
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h11
              obtain ⟨⟨e, hsk⟩, _⟩ := h11
              subst e
              exact comp_k11 P hlt hsk
            · rename_i h11
              refine comp_other P.h5 P.hc P.hf hk (fun e => ?_)
              subst e
              have hsk : (st0.about s).skipCert = true := by
                cases hc : (st0.about s).skipCert
                · exfalso; apply h11; simp [hc, hlt]
                · rfl
              have := ((P.hi.about s).skipCert hsk).1
              rwa [about_slot] at this

theorem hold_holds (st : State) (b p : Block) : ((st.hold b p).about b.slot).holds b = true := by
  unfold State.hold; dsimp only; split
  · assumption
  · rw [about_put, if_pos (about_slot st b.slot).symm]
    exact (holds_iff _ _).mpr ⟨⟨b, p⟩, by simp, rfl⟩

theorem comp_block (P : Pre r0 sn st0) (b p : Block) (now : UInt64)
    (hinv : Inv r0 { sn with held := ⟨b, p⟩ :: sn.held } (st0.block b p now)) :
    Post { sn with held := ⟨b, p⟩ :: sn.held } (st0.block b p now) := by
  have hpid : p.id.size ≠ 0 := (hinv.ids ⟨b, p⟩ (List.mem_cons_self ..)).2
  unfold State.block at hinv ⊢
  split
  · rename_i hle
    refine ⟨⟨P.h5.skip, P.h5.notar, P.h5.fcert, P.h5.final, fun h hm hl => ?_⟩, P.hc, fun b' p' hb hp hl => ?_⟩
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact absurd hl (UInt64.not_lt.mpr hle)
      · exact P.h5.held h hm hl
    · rcases List.mem_cons.mp hp with e | hp
      · cases e; exact absurd hl (UInt64.not_lt.mpr hle)
      · exact P.hf b' p' hb hp hl
  · rename_i hlt0
    have hlt := UInt64.not_le.mp hlt0
    rw [if_neg hlt0] at hinv
    have S1 := step_trans (step_trans (step_hold st0 b p hpid) (step_notarizeHeld _ b p hpid)) (step_safeAgain _)
    have hr1 : ((st0.hold b p).notarizeHeld b p).safeAgain.root = st0.root := by
      rw [safeAgain_root, notarizeHeld_root, hold_root]
    obtain ⟨Eh, gh⟩ := step_hold st0 b p hpid P.g
    obtain ⟨Eh2, _⟩ := step_trans (step_notarizeHeld _ b p hpid) (step_safeAgain _) gh
    have hh := hold_holds st0 b p
    generalize hc : ((st0.hold b p).notarizeHeld b p).safeAgain = c at S1 hr1 Eh2 hinv ⊢
    obtain ⟨E1, g1⟩ := S1 P.g
    have hhc : (c.about b.slot).holds b = true := by
      obtain ⟨x, hx, ex⟩ := (holds_iff _ _).mp hh
      exact (holds_iff _ _).mpr ⟨x, (Eh2.recs _ (by rw [hr1]; exact UInt64.le_of_lt hlt)).held x hx, ex⟩
    have h5c := comp5_ext P.h5 E1
    have h5c' : Comp5 { sn with held := ⟨b, p⟩ :: sn.held } c :=
      ⟨h5c.skip, h5c.notar, h5c.fcert, h5c.final, fun h hm hl => by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hhc
        · exact h5c.held h hm hl⟩
    have clc : CloC { sn with held := ⟨b, p⟩ :: sn.held } c :=
      cloC_ext P.hc E1 (fun hr => absurd hr1 hr)
    obtain ⟨E2, _⟩ := step_settle c b now g1
    refine ⟨comp5_ext h5c' E2, cloC_ext clc E2 (root_cert hinv (by rw [hr1]; exact P.hge) E2.root), fun b' p' hb hp hl => ?_⟩
    rcases List.mem_cons.mp hp with e | hp
    · cases e
      have hlc : c.root < b.slot := UInt64.lt_of_le_of_lt E2.root hl
      exact settle_fin c b now g1 (h5c.final b hb hlc) hhc hl
    · exact fin_ext P.hf (ext_trans E1 E2).root (ext_trans E1 E2).hmono b' p' hb hp hl

theorem comp_plain (P : Pre r0 sn st0) {b : State} (E : Ext st0 b)
    (hroot : b.root ≠ st0.root → isCertified sn ⟨b.root, b.rootId⟩) : Post sn b :=
  ⟨comp5_ext P.h5 E, cloC_ext P.hc E hroot, fin_ext P.hf E.root E.hmono⟩

/-- Only the certificates and the blocks held matter. -/
theorem post_congr {sn sn' : Seen} {st : State} (hc : sn'.certs = sn.certs) (hh : sn'.held = sn.held) (h : Post sn st) :
    Post sn' st := by
  have ks : ∀ y, isSkipped sn' y → isSkipped sn y := fun y ⟨i, h⟩ => ⟨i, hc ▸ h⟩
  have kc : ∀ q, isCertified sn' q → isCertified sn q := by
    intro q h; unfold isCertified at h ⊢; rw [hc] at h; exact h
  have kf : ∀ q, isFinal sn' q → isFinal sn q := by
    intro q h; unfold isFinal at h ⊢; rw [hc] at h; exact h
  obtain ⟨h5, hcl, hf⟩ := h
  refine ⟨⟨fun y hy hs => h5.skip y hy (ks y hs), fun s i hm hl => h5.notar s i (hc ▸ hm) hl,
    fun s i hm hl => h5.fcert s i (hc ▸ hm) hl, fun b hb hl => h5.final b (kf b hb) hl,
    fun x hx hl => h5.held x (hh ▸ hx) hl⟩, fun q hq x hx ⟨c1, c2, c3⟩ => ?_,
    fun b p hb hp hl => hf b p (kf b hb) (hh ▸ hp) hl⟩
  have hq' : Src sn st q := by
    rcases hq with e | ⟨h1, h2⟩
    · exact Or.inl e
    · exact Or.inr ⟨kc q h1, h2⟩
  exact hcl q hq' x hx ⟨c1, fun y h1 h2 => ks y (c2 y h1 h2), c3⟩

theorem comp_tick (P : Pre r0 sn st0) (now : UInt64) : Post sn (st0.tick now) := by
  obtain ⟨q1, _, q3, q4, q5, _, q7⟩ := tq_tick st0 now
  refine ⟨⟨fun y hy hs => (q7 y).2.2.1.skipCert (P.h5.skip y (by rw [← q1]; exact hy) hs),
    fun s' i' hm hl => (q7 s').2.2.1.notarized _ (P.h5.notar s' i' hm (by rw [← q1]; exact hl)),
    fun s' i' hm hl => (q7 s').2.2.1.finalCert (P.h5.fcert s' i' hm (by rw [← q1]; exact hl)),
    fun b hb hl => by rw [q4]; exact P.h5.final b hb (by rw [← q1]; exact hl), fun h hm hl => ?_⟩, fun q hq => ?_,
    fun b p hb hp hl => by rw [q3]; exact P.hf b p hb hp (by rw [← q1]; exact hl)⟩
  · obtain ⟨x, hx, ex⟩ := (holds_iff _ _).mp (P.h5.held h hm (by rw [← q1]; exact hl))
    exact (holds_iff _ _).mpr ⟨x, (q7 _).2.2.1.held x hx, ex⟩
  · have hq' : Src sn st0 q := by
      rcases hq with e | h
      · left; rw [e, q1, q5]
      · right; rw [q1] at h; exact h
    intro x hx hc
    rw [q1] at hx
    have hq1 := P.hc q hq' x hx hc
    rw [(q7 x).1]; exact hq1

end

end Dl

open Dl

/-! ## Over the run: every source of a window's deadlines covers it -/

namespace Run
variable {R : Run}

theorem sn_succ' (i : Nat) : R.sn (i + 1) = (R.sn i).add (R.ev i) := by
  simp [sn, seenOf, pre_succ, List.foldl_append]

theorem seen_le_trans {a b c : Seen} (h1 : a.le b) (h2 : b.le c) : a.le c :=
  ⟨fun x h => h2.1 x (h1.1 x h), fun x h => h2.2.1 x (h1.2.1 x h), fun x h => h2.2.2 x (h1.2.2 x h)⟩

theorem sn_mono {i j : Nat} (h : i ≤ j) : (R.sn i).le (R.sn j) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with e | e
    · rw [e]; exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
    · rw [sn_succ']; exact seen_le_trans (ih (by omega)) (le_add _ _)

theorem final_mono {a b : Seen} (h : a.le b) {x : Block} (hf : isFinal a x) : isFinal b x := by
  rcases hf with h8 | ⟨⟨id, h7⟩, h9⟩
  · exact Or.inl (h.1 _ h8)
  · exact Or.inr ⟨⟨id, h.1 _ h7⟩, h.1 _ h9⟩

end Run

/-- Slot `k`, by point `i` of the run: a deadline was set for it, or a block at or after it was final, or it
is not after the block the validator started from. -/
def Run.Cov (R : Run) (i : Nat) (k : UInt64) : Prop :=
  (∃ j ≤ i, ∃ t ∈ (R.st j).timers.toList, t.slot = k) ∨ (∃ j ≤ i, ∃ b, isFinal (R.sn j) b ∧ k ≤ b.slot) ∨ k ≤ R.r0.slot

/-- Every slot of `w`'s window from `w` on is covered by point `i`. -/
def Run.CovW (R : Run) (i : Nat) (w : UInt64) : Prop := ∀ k, first k = first w → w ≤ k → R.Cov i k

namespace Run
variable {R : Run}

theorem cov_mono {i i' : Nat} (h : i ≤ i') {k : UInt64} (hc : R.Cov i k) : R.Cov i' k := by
  rcases hc with ⟨j, hj, h'⟩ | ⟨j, hj, h'⟩ | h'
  · exact Or.inl ⟨j, by omega, h'⟩
  · exact Or.inr (Or.inl ⟨j, by omega, h'⟩)
  · exact Or.inr (Or.inr h')

theorem covw_mono {i i' : Nat} (h : i ≤ i') {w : UInt64} (hc : R.CovW i w) : R.CovW i' w :=
  fun k h1 h2 => cov_mono h (hc k h1 h2)

theorem win_cov (hids : R.Ids) {i : Nat} {w : UInt64} (h : Win (R.st i) w) : R.CovW i w := by
  intro k h1 h2
  rcases h k h1 h2 with h | h
  · exact Or.inl ⟨i, Nat.le_refl _, h⟩
  · rcases (inv hids i).root with e | e
    · right; right
      have hs : (R.st i).root = R.r0.slot := congrArg Block.slot e
      rw [← hs]; exact h
    · exact Or.inr (Or.inl ⟨i, Nat.le_refl _, _, e, h⟩)

end Run

theorem le_of_lt_succ {k s : UInt64} (h : k < s + 1) : k ≤ s := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at h
  rw [UInt64.le_iff_toNat_le]
  have := s.toNat_lt
  simp at h
  omega

theorem first_of_mod {x : UInt64} (h : x % 4 = 0) : first x = x := by
  unfold first; rw [h]; simp

theorem first_mono {a b : UInt64} (h : a ≤ b) : first a ≤ first b := by
  rw [UInt64.le_iff_toNat_le, first_toNat, first_toNat]
  have := UInt64.le_iff_toNat_le.mp h
  omega

/-- **The rule for the start.** Every slot after the block the validator starts from, to the end of its
window, has a deadline from the start. -/
theorem start_covers (R : Run) (h : R.r0.slot + 1 ≠ 0) :
    ∀ k, first k = first (R.r0.slot + 1) → R.r0.slot + 1 ≤ k → ∃ t ∈ (R.st 0).timers.toList, t.slot = k := by
  intro k h1 h2
  have e : R.st 0 = start R.r0 R.T R.now := rfl
  rw [e]; unfold start; dsimp only
  have hlt : R.r0.slot < R.r0.slot + 1 := lt_succ _ h
  rcases parentReady_arms (⟨R.r0.slot, Array.emptyWithCapacity 64, Array.emptyWithCapacity 4, Array.emptyWithCapacity 24, 0,
      R.T, 0, Array.emptyWithCapacity 8, false, 0, R.r0.id⟩ : State) (R.r0.slot + 1) R.r0 R.now hlt with ⟨t, ht, _⟩ | ⟨wait, _, a0, a1, a2, a3⟩
  · simp at ht
  · rcases win_cases h1 h2 with rfl | ⟨hh, rfl⟩ | ⟨hh, rfl⟩ | ⟨hh, rfl⟩
    · exact ⟨_, a0, rfl⟩
    · exact ⟨_, a1 hh, rfl⟩
    · exact ⟨_, a2 hh, rfl⟩
    · exact ⟨_, a3 hh, rfl⟩

namespace Run
variable {R : Run}

/-- The first window is covered from the start. -/
theorem cov_zero (i : Nat) : R.CovW i 0 := by
  intro k h1 _
  by_cases hk : k ≤ R.r0.slot
  · exact Or.inr (Or.inr hk)
  · have hlt := UInt64.not_le.mp hk
    have e0 : (first k).toNat = 0 := by rw [h1]; rfl
    rw [first_toNat] at e0
    have hk3 : k.toNat ≤ 3 := by omega
    have hr := UInt64.lt_iff_toNat_lt.mp hlt
    have hne : R.r0.slot + 1 ≠ 0 := by
      intro e; have := congrArg UInt64.toNat e; rw [UInt64.toNat_add] at this; simp at this; omega
    have hsucc : (R.r0.slot + 1).toNat = R.r0.slot.toNat + 1 := u64_succ _ hne
    have hf : first k = first (R.r0.slot + 1) := by
      apply UInt64.toNat_inj.mp; rw [first_toNat, first_toNat, hsucc]; omega
    have hle : R.r0.slot + 1 ≤ k := by rw [UInt64.le_iff_toNat_le, hsucc]; omega
    obtain ⟨t, ht, e⟩ := start_covers R hne k hf hle
    exact Or.inl ⟨0, Nat.zero_le _, t, ht, e⟩

/-- A deadline's slots from the start of its window on, given those from its ready slot on. -/
theorem timer_first (hids : R.Ids) {i : Nat} {t : Timer} (ht : t ∈ (R.st i).timers.toList) (hc : R.CovW i t.ready) :
    R.CovW i (first t.slot) := by
  obtain ⟨_, hf, hle, ho⟩ := (inv hids i).timers t ht
  intro k h1 h2
  rw [first_first] at h1
  by_cases hr : t.ready ≤ k
  · exact hc k (by rw [h1, hf]) hr
  · have hlt := UInt64.not_le.mp hr
    rcases ho with h0 | ⟨b, p, hb, _, e⟩ | e
    · rw [first_of_mod h0] at hf
      have := first_le k
      rw [h1, hf] at this
      exact absurd this (UInt64.not_le.mpr hlt)
    · exact Or.inr (Or.inl ⟨i, Nat.le_refl _, b, hb, by rw [e]; exact UInt64.le_of_lt hlt⟩)
    · rw [e] at hlt; exact Or.inr (Or.inr (le_of_lt_succ hlt))

/-- What is known of the deadlines, readiness, votes and blocks found safe, at point `i`. -/
structure RI (R : Run) (i : Nat) : Prop where
  timers : ∀ t ∈ (R.st i).timers.toList, R.CovW i t.ready
  ready : ∀ x q, x % 4 = 0 → (R.st i).root < x → q ∈ ((R.st i).about x).ready.toList → R.CovW i x
  any : ∀ x, ((R.st i).about x).any = true → R.CovW i (first x)
  safe : ∀ y, ∀ q ∈ ((R.st i).about y).safe.toList, R.CovW i (first q.slot)
  high : (R.st i).highest ≤ (R.st i).root ∨ ∃ j ≤ i, ∃ t ∈ (R.st j).timers.toList, t.ready = (R.st i).highest
  good : Good0 (R.st i)

theorem mod_of_first {w : UInt64} (hw : first w = w) : w % 4 = 0 := by
  apply UInt64.toNat_inj.mp; rw [← hw]; simp [UInt64.toNat_mod, (first_mod w).1]

/-- A source of the window `w` in a state `a` covers it at `i`, given what each source in `a` covers. -/
theorem prov_cov (hids : R.Ids) {a : State} {i : Nat}
    (hA : ∀ y, (a.about y).any = true → R.CovW i (first y))
    (hS : ∀ y, ∀ q ∈ (a.about y).safe.toList, R.CovW i (first q.slot))
    (hT : ∀ t ∈ a.timers.toList, R.CovW i t.ready ∧ R.CovW i (first t.slot))
    (hR : ∀ x q, x % 4 = 0 → a.root < x → q ∈ (a.about x).ready.toList → R.CovW i x)
    (hT' : ∀ t ∈ (R.st i).timers.toList, R.CovW i t.ready)
    {w : UInt64} (hw : first w = w) (h : ProvW a (R.st i) w) : R.CovW i w := by
  rcases h with ⟨y, hy, ha⟩ | ⟨y, q, hq, e⟩ | ⟨t, htt, e⟩ | ⟨t, htt, e⟩ | ⟨t, htt, e⟩ | h | h | ⟨hlt, q, hq⟩
  · rw [← hy]; exact hA y ha
  · rw [← e]; exact hS y q hq
  · rw [← e]; exact (hT t htt).2
  · rw [← e]; exact timer_first hids htt (hT' t htt)
  · rw [← e]; exact (hT t htt).1
  · exact win_cov hids h
  · rw [h]; exact cov_zero i
  · exact hR w q (mod_of_first hw) hlt hq

theorem ri_zero (hids : R.Ids) : R.RI 0 := by
  let a : State := ⟨R.r0.slot, Array.emptyWithCapacity 64, Array.emptyWithCapacity 4, Array.emptyWithCapacity 24,
    0, R.T, 0, Array.emptyWithCapacity 8, false, 0, R.r0.id⟩
  have e : R.st 0 = a.parentReady (R.r0.slot + 1) R.r0 R.now := rfl
  have ab : ∀ y, a.about y = blank y := fun y => by rw [about_eq]; rfl
  have g0 : Good0 a := ⟨fun r hr => by simp [a] at hr, by simp [Uniq, a]⟩
  obtain ⟨E, G⟩ := step_parentReady a (R.r0.slot + 1) R.r0 R.now g0
  rw [← e] at E G
  have hT : ∀ t ∈ (R.st 0).timers.toList, R.CovW 0 t.ready := by
    intro t ht
    rcases E.timers t ht with h | ⟨h, _, _⟩
    · simp [a] at h
    · exact win_cov hids h
  have pc : ∀ w, first w = w → ProvW a (R.st 0) w → R.CovW 0 w := fun w hw h =>
    prov_cov hids (fun y h => by rw [ab] at h; simp [blank, Slot.any] at h) (fun y q hq => by rw [ab] at hq; simp [blank] at hq)
      (fun t ht => by simp [a] at ht) (fun x q _ _ hq => by rw [ab] at hq; simp [blank] at hq) hT hw h
  refine ⟨hT, ?_, ?_, ?_, ?_, G⟩
  · intro x q h0 hlt hq
    rcases E.ready x q h0 hlt hq with h | h | ⟨t, ht, _⟩
    · rw [ab] at h; simp [blank] at h
    · exact win_cov hids h
    · simp [a] at ht
  · intro x h
    rcases E.any x h with h | h
    · rw [ab] at h; simp [blank, Slot.any] at h
    · exact pc _ (first_first x) h
  · intro y q hq
    rcases E.safe y q hq with ⟨y', h⟩ | h
    · rw [ab] at h; simp [blank] at h
    · exact pc _ (first_first _) h
  · rcases E.high with h | ⟨t, ht, _⟩ | ⟨t, ht, hr⟩ | h
    · left; rw [h]; exact UInt64.zero_le
    · simp [a] at ht
    · exact Or.inr ⟨0, Nat.le_refl _, t, ht, hr⟩
    · exact Or.inl h

theorem ri_succ (hids : R.Ids) {i : Nat} (h : R.RI i) : R.RI (i + 1) := by
  have hT1 : ∀ t ∈ (R.st i).timers.toList, R.CovW (i + 1) t.ready ∧ R.CovW (i + 1) (first t.slot) := fun t ht =>
    ⟨covw_mono (Nat.le_succ i) (h.timers t ht), covw_mono (Nat.le_succ i) (timer_first hids ht (h.timers t ht))⟩
  by_cases hk : ∃ now, R.ev i = .tick now
  · obtain ⟨now, hn⟩ := hk
    have e : R.st (i + 1) = (R.st i).tick now := by rw [st_succ, hn]; rfl
    obtain ⟨q1, _, q3, _, _, q6, q7⟩ := tq_tick (R.st i) now
    rw [← e] at q1 q3 q6 q7
    have sub := tick_timers_sub (R.st i) now
    rw [← e] at sub
    refine ⟨fun t ht => (hT1 t (sub t ht)).1, ?_, ?_, ?_, ?_, q6 h.good⟩
    · intro x q h0 hlt hq
      rw [(q7 x).1] at hq; rw [q1] at hlt
      exact covw_mono (Nat.le_succ i) (h.ready x q h0 hlt hq)
    · intro x hx
      rcases (q7 x).2.2.2 hx with h' | ⟨t, ht, hf⟩
      · exact covw_mono (Nat.le_succ i) (h.any x h')
      · rw [← hf]; exact (hT1 t ht).2
    · intro y q hq
      rw [(q7 y).2.1] at hq
      exact covw_mono (Nat.le_succ i) (h.safe y q hq)
    · rw [q3, q1]
      rcases h.high with h' | ⟨j, hj, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨j, by omega, h'⟩
  · have hn : ∀ now, R.ev i ≠ .tick now := fun now e => hk ⟨now, e⟩
    obtain ⟨E, G⟩ := step_apply (R.st i) (R.ev i) (hids i) hn h.good
    rw [← st_succ] at E G
    have hT : ∀ t ∈ (R.st (i + 1)).timers.toList, R.CovW (i + 1) t.ready := by
      intro t ht
      rcases E.timers t ht with h' | ⟨h', _, _⟩
      · exact (hT1 t h').1
      · exact win_cov hids h'
    have pc : ∀ w, first w = w → ProvW (R.st i) (R.st (i + 1)) w → R.CovW (i + 1) w := fun w hw hp =>
      prov_cov hids (fun y hy => covw_mono (Nat.le_succ i) (h.any y hy))
        (fun y q hq => covw_mono (Nat.le_succ i) (h.safe y q hq)) hT1
        (fun x q h0 hlt hq => covw_mono (Nat.le_succ i) (h.ready x q h0 hlt hq)) hT hw hp
    refine ⟨hT, ?_, ?_, ?_, ?_, G⟩
    · intro x q h0 hlt hq
      rcases E.ready x q h0 hlt hq with h' | h' | ⟨t, ht, hr⟩
      · exact covw_mono (Nat.le_succ i) (h.ready x q h0 (UInt64.lt_of_le_of_lt E.root hlt) h')
      · exact win_cov hids h'
      · rw [← hr]; exact (hT1 t ht).1
    · intro x hx
      rcases E.any x hx with h' | h'
      · exact covw_mono (Nat.le_succ i) (h.any x h')
      · exact pc _ (first_first x) h'
    · intro y q hq
      rcases E.safe y q hq with ⟨y', h'⟩ | h'
      · exact covw_mono (Nat.le_succ i) (h.safe y' q h')
      · exact pc _ (first_first _) h'
    · rcases E.high with e | ⟨t, ht, hr⟩ | ⟨t, ht, hr⟩ | h'
      · rw [e]
        rcases h.high with h' | ⟨j, hj, h'⟩
        · exact Or.inl (UInt64.le_trans h' E.root)
        · exact Or.inr ⟨j, by omega, h'⟩
      · exact Or.inr ⟨i, by omega, t, ht, hr⟩
      · exact Or.inr ⟨i + 1, Nat.le_refl _, t, ht, hr⟩
      · exact Or.inl h'

theorem ri (hids : R.Ids) (i : Nat) : R.RI i := by
  induction i with
  | zero => exact ri_zero hids
  | succ i ih => exact ri_succ hids ih

theorem st0_root : (R.st 0).root = R.r0.slot := parentReady_root _ _ _ _

theorem root_ge (i : Nat) : R.r0.slot ≤ (R.st i).root := by
  have := (keeps (R := R) (Nat.zero_le i)).1; rw [st0_root] at this; exact this

theorem post_zero : Post (R.sn 0) (R.st 0) := by
  have e0 : R.sn 0 = Seen.none := rfl
  rw [e0]
  let a : State := ⟨R.r0.slot, Array.emptyWithCapacity 64, Array.emptyWithCapacity 4, Array.emptyWithCapacity 24,
    0, R.T, 0, Array.emptyWithCapacity 8, false, 0, R.r0.id⟩
  have e : R.st 0 = a.parentReady (R.r0.slot + 1) R.r0 R.now := rfl
  have g0 : Good0 a := ⟨fun r hr => by simp [a] at hr, by simp [Uniq, a]⟩
  refine ⟨⟨fun y _ ⟨_, h⟩ => by simp [Seen.none] at h, fun s id h => by simp [Seen.none] at h,
    fun s id h => by simp [Seen.none] at h, fun b hb => ?_, fun h hm => by simp [Seen.none] at hm⟩, ?_,
    fun b p hb => ?_⟩
  · rcases hb with h | ⟨_, h⟩ <;> simp [Seen.none] at h
  · intro q hq x hx ⟨c1, c2, _⟩
    rcases hq with hq | ⟨hc, _⟩
    · have hq0 : q.slot = R.r0.slot := by rw [hq]; exact st0_root
      obtain ⟨hne, _, hle⟩ := succ_facts c1
      have hx1 : x = q.slot + 1 := by
        rcases UInt64.lt_or_eq_of_le hle with h | h
        · obtain ⟨_, h'⟩ := c2 (q.slot + 1) (lt_succ _ hne) h
          simp [Seen.none] at h'
        · exact h.symm
      rw [hx1, hq0, e]
      have hne' : R.r0.slot + 1 ≠ 0 := by rw [← hq0]; exact hne
      have hid : (R.st 0).rootId = R.r0.id := by
        rw [e]; exact ((step_parentReady a _ _ _) g0).1.rootId (parentReady_root _ _ _ _)
      have hqr : q = R.r0 := by rw [hq, st0_root, hid]
      rw [hqr]
      exact parentReady_ready a _ _ _ g0 (show a.root < R.r0.slot + 1 from lt_succ R.r0.slot hne')
    · rcases hc with h | h | h <;> simp [Seen.none] at h
  · rcases hb with h | ⟨_, h⟩ <;> simp [Seen.none] at h

/-- What the rules know of what they were told, at every point of the run. -/
theorem post (hids : R.Ids) (i : Nat) : Post (R.sn i) (R.st i) := by
  induction i with
  | zero => exact post_zero
  | succ i ih =>
    have P : Pre R.r0 (R.sn i) (R.st i) := ⟨(ri hids i).good, ih.1, ih.2.1, ih.2.2, inv hids i, root_ge i⟩
    have hinv := inv hids (i + 1)
    rw [sn_succ', st_succ] at hinv ⊢
    generalize R.ev i = e at hinv ⊢
    cases e with
    | block b p now => exact comp_block P b p now hinv
    | certificate k s id now => exact comp_certificate P k s id now hinv
    | weigh s notar skip total =>
      obtain ⟨E, _⟩ := step_weigh (R.st i) s notar skip total P.g
      exact post_congr (sn := R.sn i) rfl rfl (comp_plain P E (fun hr => by have := root_cert hinv P.hge E.root hr; exact this))
    | stall f =>
      obtain ⟨E, _⟩ := step_stall (R.st i) f P.g
      exact post_congr (sn := R.sn i) rfl rfl (comp_plain P E (fun hr => by have := root_cert hinv P.hge E.root hr; exact this))
    | tick now => exact comp_tick P now

/-- A window whose slot `w` the root has reached: covered. -/
theorem covw_root (hids : R.Ids) {i : Nat} {w : UInt64} (hlt : R.r0.slot < w) (hle : w ≤ (R.st i).root) : R.CovW i w := by
  intro k h1 h2
  have hfin : isFinal (R.sn i) ⟨(R.st i).root, (R.st i).rootId⟩ := by
    rcases (inv hids i).root with e | e
    · have : (R.st i).root = R.r0.slot := congrArg Block.slot e
      rw [this] at hle; exact absurd (UInt64.lt_of_lt_of_le hlt hle) (UInt64.lt_irrefl _)
    · exact e
  by_cases hk : k ≤ (R.st i).root
  · exact Or.inr (Or.inl ⟨i, Nat.le_refl _, _, hfin, hk⟩)
  · have hk' := UInt64.not_le.mp hk
    have hf : first (R.st i).root = first k := by
      apply UInt64.le_antisymm (first_mono (UInt64.le_of_lt hk'))
      rw [h1]; exact first_mono hle
    rcases root_voted (R := R) i with h0 | hv
    · rw [h0] at hle; exact absurd (UInt64.lt_of_lt_of_le hlt hle) (UInt64.lt_irrefl _)
    · exact (ri hids i).any _ hv k (by rw [first_first, hf]) (by rw [hf, h1]; exact UInt64.le_trans (first_le w) h2)

theorem cov_strip {i : Nat} {k : UInt64} (h : R.Cov i k) (hk : R.r0.slot < k) :
    (∃ j, ∃ t ∈ (R.st j).timers.toList, t.slot = k) ∨ ∃ j b, isFinal (R.sn j) b ∧ k ≤ b.slot := by
  rcases h with ⟨j, _, h⟩ | ⟨j, _, h⟩ | h
  · exact Or.inl ⟨j, h⟩
  · exact Or.inr ⟨j, h⟩
  · exact absurd (UInt64.lt_of_lt_of_le hk h) (UInt64.lt_irrefl _)

end Run

/-- **Where a deadline comes from** (`readyOf`). A deadline of the run's was set for a window found ready at a
slot `w` of it, at or before the deadline's slot: the window's first slot, ready by Definition 15; the slot of
a final block held here; the slot after the block the validator started from; or (the departure for a final
block's window, `ByFinal`) the window's first slot, when a final block before it is held and every slot from
that block's up to it is certified skipped — which, the final block's slot being skipped too, a network does
not show. -/
theorem readyOf (R : Run) (hids : R.Ids) {i : Nat} {t : Timer} (ht : t ∈ (R.st i).timers.toList) :
    ∃ w, first w = first t.slot ∧ w ≤ t.slot ∧
      ((w % 4 = 0 ∧ ∃ p, Ready R.r0 (R.sn i) w p) ∨
       (∃ b p, isFinal (R.sn i) b ∧ (⟨b, p⟩ : Held) ∈ (R.sn i).held ∧ b.slot = w) ∨
       w = R.r0.slot + 1 ∨
       (w % 4 = 0 ∧ ∃ b, isFinal (R.sn i) b ∧ isSkipped (R.sn i) b.slot ∧ b.slot < w)) := by
  obtain ⟨⟨p, hp⟩, hf, hle, ho⟩ := (Run.inv hids i).timers t ht
  refine ⟨t.ready, hf.symm, hle, ?_⟩
  rcases ho with h0 | h | h
  · rcases hp with hr | ⟨b, hb, hh, hbl, hsk⟩
    · exact Or.inl ⟨h0, p, hr⟩
    · rcases UInt64.lt_or_eq_of_le hbl with hlt | heq
      · exact Or.inr (Or.inr (Or.inr ⟨h0, b, hb, hsk b.slot (UInt64.le_refl _) hlt, hlt⟩))
      · exact Or.inr (Or.inl ⟨b, p, hb, hh, heq⟩)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

/-- **The rule for readiness** (`ready`). A window's first slot `w`, after the block the validator started
from, ready at some point of the run by Definition 15: every slot of
the window has a deadline at some point of the run, or a block final at or after it. -/
theorem ready_covers (R : Run) (hids : R.Ids) {i : Nat} {w : UInt64} {p : Block} (hR : Ready R.r0 (R.sn i) w p)
    (hw : w % 4 = 0) (hlt : R.r0.slot < w) :
    ∀ k, first k = w → (∃ j, ∃ t ∈ (R.st j).timers.toList, t.slot = k) ∨ ∃ j b, isFinal (R.sn j) b ∧ k ≤ b.slot := by
  have hfw : first w = w := first_of_mod hw
  -- a window's first slot is at most 2⁶⁴ - 4, so any parent is close enough for the walk
  have hwb : w.toNat ≤ 18446744073709551612 := by
    have e : w.toNat % 4 = 0 := by
      have := congrArg UInt64.toNat hw; rw [UInt64.toNat_mod] at this; simpa using this
    have := w.toNat_lt; omega
  suffices H : R.CovW i w by
    intro k hk
    have hwk : w ≤ k := by rw [← hk]; exact first_le k
    exact Run.cov_strip (H k (by rw [hk, hfw]) hwk) (UInt64.lt_of_lt_of_le hlt hwk)
  by_cases hrw : w ≤ (R.st i).root
  · exact Run.covw_root hids hlt hrw
  · have hrt := UInt64.not_le.mp hrw
    obtain ⟨hp, hpw, hsk⟩ := hR
    have hge := Run.root_ge (R := R) i
    obtain ⟨_, hc, _⟩ := Run.post hids i
    have src : ∃ q, Src (R.sn i) (R.st i) q ∧ Chain (R.sn i) q w := by
      by_cases hq : (R.st i).root < p.slot
      · refine ⟨p, Or.inr ⟨?_, hq⟩, hpw, hsk, by omega⟩
        rcases hp with h | rfl
        · exact h
        · exact absurd (UInt64.lt_of_le_of_lt hge hq) (UInt64.lt_irrefl _)
      · have hq' := UInt64.not_lt.mp hq
        refine ⟨⟨(R.st i).root, (R.st i).rootId⟩, Or.inl rfl, hrt,
          fun y h1 h2 => hsk y (UInt64.lt_of_le_of_lt hq' h1) h2, ?_⟩
        have := UInt64.le_iff_toNat_le.mp hq'
        show w.toNat - (R.st i).root.toNat ≤ 18446744073709551612
        omega
    obtain ⟨q, hsq, hch⟩ := src
    exact (Run.ri hids i).ready w q hw hrt (hc q hsq w hrt hch)

/-- **The rule for a final block** (`final`). A block final at some point of the run, after the block the
validator started from, and held at some point: every slot of its window from it on has a deadline at some
point of the run, or a block final at or after it; or a deadline was set for a slot of a later window. -/
theorem final_covers (R : Run) (hids : R.Ids) {i i' : Nat} {b p : Block} (hf : isFinal (R.sn i) b)
    (hh : (⟨b, p⟩ : Held) ∈ (R.sn i').held) (hlt : R.r0.slot < b.slot) :
    (∀ k, first k = first b.slot → b.slot ≤ k →
      (∃ j, ∃ t ∈ (R.st j).timers.toList, t.slot = k) ∨ ∃ j c, isFinal (R.sn j) c ∧ k ≤ c.slot) ∨
    ∃ j, ∃ t ∈ (R.st j).timers.toList, first b.slot < first t.slot := by
  let m := max i i'
  have hf' : isFinal (R.sn m) b := Run.final_mono (Run.sn_mono (Nat.le_max_left i i')) hf
  have hh' : (⟨b, p⟩ : Held) ∈ (R.sn m).held := (Run.sn_mono (Nat.le_max_right i i')).2.1 _ hh
  suffices H : R.CovW m b.slot ∨ ∃ j, ∃ t ∈ (R.st j).timers.toList, first b.slot < first t.slot by
    rcases H with H | H
    · exact Or.inl fun k h1 h2 => Run.cov_strip (H k h1 h2) (UInt64.lt_of_lt_of_le hlt h2)
    · exact Or.inr H
  by_cases hle : b.slot ≤ (R.st m).root
  · exact Or.inl (Run.covw_root hids hlt hle)
  · have hrt := UInt64.not_le.mp hle
    have RI := Run.ri hids m
    obtain ⟨_, _, hfin⟩ := Run.post hids m
    rcases hfin b p hf' hh' hrt with h0 | hhi
    · left; intro k h1 h2
      exact Run.cov_zero m k (by rw [h1, h0]; rfl) (UInt64.zero_le)
    · rcases RI.high with hr | ⟨j, hj, t, ht, htr⟩
      · -- the root is in the window, before the block
        left
        have hfr : first (R.st m).root = first b.slot := by
          apply UInt64.le_antisymm (first_mono (UInt64.le_of_lt hrt))
          have := first_mono (UInt64.le_trans hhi hr); rw [first_first] at this; exact this
        intro k h1 h2
        rcases Run.root_voted (R := R) m with h0 | hv
        · have hne : R.r0.slot + 1 ≠ 0 := (succ_facts hlt).1
          have hsl : R.r0.slot + 1 ≤ k := UInt64.le_trans (succ_facts hlt).2.2 h2
          have hf1 : first k = first (R.r0.slot + 1) := by
            apply UInt64.le_antisymm _ (first_mono hsl)
            rw [h1, ← hfr, h0]; exact first_mono (UInt64.le_of_lt (lt_succ _ hne))
          obtain ⟨t, ht, e⟩ := start_covers R hne k hf1 hsl
          exact Or.inl ⟨0, Nat.zero_le _, t, ht, e⟩
        · exact RI.any _ hv k (by rw [first_first, hfr, h1]) (by rw [hfr]; exact UInt64.le_trans (first_le _) h2)
      · obtain ⟨_, hft, hrs, _⟩ := (Run.inv hids j).timers t ht
        have hfh : first b.slot ≤ first t.ready := by
          have := first_mono (htr ▸ hhi : first b.slot ≤ t.ready); rw [first_first] at this; exact this
        rcases UInt64.lt_or_eq_of_le hfh with hlt' | heq
        · right; exact ⟨j, t, ht, by rw [hft]; exact hlt'⟩
        · left
          have hc := Run.covw_mono hj (Run.timer_first hids ht ((Run.ri hids j).timers t ht))
          intro k h1 h2
          exact hc k (by rw [first_first, hft, ← heq, h1]) (by rw [hft, ← heq]; exact UInt64.le_trans (first_le _) h2)

end Voter.Stream
