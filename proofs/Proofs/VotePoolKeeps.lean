import Proofs.VotePool
set_option linter.deprecated false

namespace VoteService
namespace Keeps

/-! ## Loops, in `Id` -/

theorem bind_any {β γ : Type} (x : Id β) (k : β → Id γ) (Q : γ → Prop) (h : ∀ b, Q (k b)) : Q (x >>= k) := h _

theorem bind_inv {β γ : Type} (P : β → Prop) (x : Id β) (k : β → Id γ) (Q : γ → Prop) (hx : P x)
    (hk : ∀ b, P b → Q (k b)) : Q (x >>= k) := hk _ hx

theorem forIn_inv {α β : Type} (P : β → Prop) (l : List α) (f : α → β → Id (ForInStep β))
    (hs : ∀ a ∈ l, ∀ b, P b → P (f a b).value) : ∀ b, P b → P (forIn l b f) := by
  induction l with
  | nil => intro b h; exact h
  | cons a l ih =>
    intro b h
    rw [List.forIn_cons]
    have h1 := hs a (List.mem_cons_self ..) b h
    show P ((match f a b with | .done b => pure b | .yield b => forIn l b f : Id β))
    cases hf : f a b with
    | done b' => rw [hf] at h1; exact h1
    | yield b' => rw [hf] at h1; exact ih (fun a' m b P' => hs a' (List.mem_cons_of_mem _ m) b P') b' h1

theorem forIn_range_inv {β : Type} (P : β → Prop) (r : Std.Legacy.Range) (f : Nat → β → Id (ForInStep β))
    (hs : ∀ a b, P b → P (f a b).value) : ∀ b, P b → P (forIn r b f) := by
  intro b h
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_inv P _ f (fun a _ b h => hs a b h) b h

theorem forIn_array_inv {α β : Type} (P : β → Prop) (xs : Array α) (f : α → β → Id (ForInStep β))
    (hs : ∀ a ∈ xs, ∀ b, P b → P (f a b).value) : ∀ b, P b → P (forIn xs b f) := by
  intro b h
  rw [← Array.forIn_toList]
  exact forIn_inv P _ f (fun a m b h => hs a (Array.mem_def.mpr m) b h) b h

/-- A loop's invariant that may speak of what is still to come (`P rest b`), for a loop with no break. -/
theorem forIn'_rest {α β : Type} (P : List α → β → Prop) :
    ∀ (l : List α) (f : (a : α) → a ∈ l → β → Id (ForInStep β)),
    (∀ a (h : a ∈ l) l' b, P (a :: l') b → ∃ b', f a h b = .yield b' ∧ P l' b') →
    ∀ b, P l b → P [] (forIn' l b f) := by
  intro l
  induction l with
  | nil => intro f _ b h; exact h
  | cons a l ih =>
    intro f hs b h
    rw [List.forIn'_cons]
    obtain ⟨b', e, h'⟩ := hs a (List.mem_cons_self ..) l b h
    show P [] ((match f a _ b with | .done b => pure b | .yield b => forIn' l b _ : Id β))
    rw [e]
    exact ih _ (fun a' m l' b hp => hs a' (List.mem_cons_of_mem _ m) l' b hp) b' h'

/-! ## Bytes -/

/-- A rank's mark, as `Tally.admits` reads it. -/
def mk (b : ByteArray) (r : Nat) : UInt8 := (Wire.u8 b r).toUInt8

theorem bsize_set (b : ByteArray) (i : Nat) (v : UInt8) (h : i < b.size) : (b.set i v h).size = b.size := by
  cases b; simp [ByteArray.set, ByteArray.size]

theorem u8_set (b : ByteArray) (i : Nat) (v : UInt8) (h : i < b.size) (r : Nat) :
    Wire.u8 (b.set i v h) r = if i = r then v.toUInt64 else Wire.u8 b r := by
  cases b with
  | mk d =>
    have e : (ByteArray.mk d).set i v h = ByteArray.mk (d.set i v h) := rfl
    rw [e]; unfold Wire.u8
    by_cases hr : r < d.size
    · have hr' : r < (ByteArray.mk (d.set i v h)).size := by
        show r < (d.set i v h).size; rw [Array.size_set]; exact hr
      have hr'' : r < (ByteArray.mk d).size := hr
      rw [dif_pos hr', dif_pos hr'', ByteArray.getElem_eq_getElem_data, ByteArray.getElem_eq_getElem_data]
      simp only [Array.getElem_set]
      split <;> rfl
    · have hi : i ≠ r := fun e => hr (e ▸ h)
      have hr' : ¬ r < (ByteArray.mk (d.set i v h)).size := by
        show ¬ r < (d.set i v h).size; rw [Array.size_set]; exact hr
      have hr'' : ¬ r < (ByteArray.mk d).size := hr
      rw [dif_neg hr', dif_neg hr'', if_neg hi]

theorem u8_dset (b : ByteArray) (i : Nat) (v : UInt8) (r : Nat) :
    Wire.u8 (if h : i < b.size then b.set i v h else b) r = if i = r ∧ i < b.size then v.toUInt64 else Wire.u8 b r := by
  by_cases h : i < b.size
  · simp only [h, dite_true, u8_set, and_true]
  · simp only [h, dite_false, and_false, ite_false]

theorem bsize_dset (b : ByteArray) (i : Nat) (v : UInt8) :
    (if h : i < b.size then b.set i v h else b).size = b.size := by
  by_cases h : i < b.size
  · simp only [h, dite_true, bsize_set]
  · simp only [h, dite_false]

theorem mk_dset (b : ByteArray) (i : Nat) (v : UInt8) (r : Nat) :
    mk (if h : i < b.size then b.set i v h else b) r = if i = r ∧ i < b.size then v else mk b r := by
  unfold mk; rw [u8_dset]; split <;> simp [UInt8.toUInt8_toUInt64]

theorem u8_push0 (b : ByteArray) (hb : ∀ r, Wire.u8 b r = 0) (r : Nat) : Wire.u8 (b.push 0) r = 0 := by
  have hr := hb r
  unfold Wire.u8 at hr ⊢
  by_cases h : r < (b.push 0).size
  · rw [dif_pos h, ByteArray.getElem_eq_getElem_data]
    simp only [ByteArray.data_push, Array.getElem_push]
    split
    · rename_i h2
      have h3 : r < b.size := h2
      rw [dif_pos h3, ByteArray.getElem_eq_getElem_data] at hr
      exact hr
    · rfl
  · rw [dif_neg h]

theorem zeros_loop (l : List Nat) : ∀ b : ByteArray, (∀ r, Wire.u8 b r = 0) →
    (∀ r, Wire.u8 (forIn (m := Id) l b (fun _ out => pure (ForInStep.yield (out.push 0)))) r = 0) ∧
    (forIn (m := Id) l b (fun _ out => pure (ForInStep.yield (out.push 0)))).size = b.size + l.length := by
  induction l with
  | nil => intro b hb; exact ⟨hb, rfl⟩
  | cons a l ih =>
    intro b hb
    have e : forIn (m := Id) (a :: l) b (fun _ out => pure (ForInStep.yield (out.push 0))) =
        forIn (m := Id) l (b.push 0) (fun _ out => pure (ForInStep.yield (out.push 0))) := by
      rw [List.forIn_cons]; rfl
    rw [e]
    obtain ⟨h1, h2⟩ := ih (b.push 0) (u8_push0 b hb)
    refine ⟨h1, ?_⟩
    rw [h2, ByteArray.size_push, List.length_cons]; omega

theorem zeroed_spec (n c : Nat) : (∀ r, Wire.u8 (Fast.zeroed n c) r = 0) ∧ (Fast.zeroed n c).size = n := by
  have e : Fast.zeroed n c = forIn (m := Id) (List.range' [:n].start [:n].size [:n].step)
      (ByteArray.emptyWithCapacity (if c > n then c else n)) (fun _ out => pure (ForInStep.yield (out.push 0))) := by
    unfold Fast.zeroed Fast.pushZeros
    simp only [Id.run]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    rfl
  have h0 : ∀ r, Wire.u8 (ByteArray.emptyWithCapacity (if c > n then c else n)) r = 0 := fun r => by
    unfold Wire.u8
    rw [dif_neg (show ¬ r < (ByteArray.emptyWithCapacity (if c > n then c else n)).size from Nat.not_lt_zero _)]
  obtain ⟨h1, h2⟩ := zeros_loop _ _ h0
  rw [e]
  refine ⟨h1, ?_⟩
  rw [h2, List.length_range']
  show 0 + _ = n
  simp [Std.Legacy.Range.size]

/-! ## `findHeard` and `putHeard` -/

/-- The message a count of votes is of. -/
def key (x : Heard) : UInt8 × ByteArray := (x.kind, x.block)

def same (x y : Heard) : Bool := y.kind == x.kind && y.block == x.block

theorem same_iff (x y : Heard) : same x y = true ↔ key y = key x := by
  simp [same, key, Prod.ext_iff]

theorem find_loop (k : UInt8) (b : ByteArray) (l : List Heard) :
    (forIn (m := Id) l ((none : Option (Option Heard)), ()) (fun x _ =>
      if (x.kind == k && x.block == b) = true then pure (ForInStep.done (some (some x), ()))
      else pure (ForInStep.yield (none, ())))).fst = (l.find? (fun x => x.kind == k && x.block == b)).map some := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, List.find?_cons]
    by_cases h : (a.kind == k && a.block == b) = true
    · simp only [h]; rfl
    · simp only [h]; exact ih

theorem findHeard_eq (hs : Array Heard) (k : UInt8) (b : ByteArray) :
    findHeard hs k b = hs.toList.find? (fun x => x.kind == k && x.block == b) := by
  unfold findHeard; simp only [Id.run]; rw [← Array.forIn_toList]
  have := find_loop k b hs.toList
  generalize forIn (m := Id) hs.toList ((none : Option (Option Heard)), ()) (fun x _ =>
      if (x.kind == k && x.block == b) = true then pure (ForInStep.done (some (some x), ()))
      else pure (ForInStep.yield (none, ()))) = r at this ⊢
  obtain ⟨r1, r2⟩ := r
  simp only at this
  subst this
  cases List.find? _ hs.toList <;> rfl

theorem findHeard_some {hs : Array Heard} {k : UInt8} {b : ByteArray} {x : Heard} (h : findHeard hs k b = some x) :
    x ∈ hs.toList ∧ x.kind = k ∧ x.block = b := by
  rw [findHeard_eq] at h
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp at h2
  exact ⟨h1, h2⟩

theorem findHeard_none {hs : Array Heard} {k : UInt8} {b : ByteArray} (h : findHeard hs k b = none) :
    ∀ x ∈ hs.toList, ¬ (x.kind = k ∧ x.block = b) := by
  rw [findHeard_eq, List.find?_eq_none] at h
  intro x hx e
  have := h x hx
  simp [e.1, e.2] at this

def putF (x : Heard) : Heard → Array Heard × Bool → Id (ForInStep (Array Heard × Bool)) :=
  fun y s => if (y.kind == x.kind && y.block == x.block) = true then pure (ForInStep.yield (s.1.push x, true))
    else pure (ForInStep.yield (s.1.push y, s.2))

def putG (x y : Heard) : Heard := if same x y = true then x else y

theorem put_loop (x : Heard) (l : List Heard) : ∀ (out : Array Heard) (placed : Bool),
    (forIn (m := Id) l (out, placed) (putF x)).1.toList = out.toList ++ l.map (putG x) ∧
    (forIn (m := Id) l (out, placed) (putF x)).2 = (placed || l.any (same x)) := by
  induction l with
  | nil => intro out placed; simp; exact ⟨rfl, rfl⟩
  | cons a l ih =>
    intro out placed
    rw [List.forIn_cons]
    by_cases h : same x a = true
    · have h' : (a.kind == x.kind && a.block == x.block) = true := h
      obtain ⟨i1, i2⟩ := ih (out.push x) true
      rw [show putF x a (out, placed) = pure (ForInStep.yield (out.push x, true)) by simp [putF, h']]
      refine ⟨?_, ?_⟩
      · show (forIn (m := Id) l (out.push x, true) (putF x)).1.toList = _
        rw [i1]; simp [putG, h]
      · show (forIn (m := Id) l (out.push x, true) (putF x)).2 = _
        rw [i2]; simp [h]
    · have h' : (a.kind == x.kind && a.block == x.block) = false := by simpa [same] using h
      obtain ⟨i1, i2⟩ := ih (out.push a) placed
      rw [show putF x a (out, placed) = pure (ForInStep.yield (out.push a, placed)) by simp [putF, h']]
      refine ⟨?_, ?_⟩
      · show (forIn (m := Id) l (out.push a, placed) (putF x)).1.toList = _
        rw [i1]; simp [putG, h]
      · show (forIn (m := Id) l (out.push a, placed) (putF x)).2 = _
        rw [i2]; simp [h]

theorem putHeard_eq (hs : Array Heard) (x : Heard) :
    (putHeard hs x).toList =
      if hs.toList.any (same x) then hs.toList.map (putG x) else hs.toList ++ [x] := by
  have h : putHeard hs x = (if (!(forIn (m := Id) hs.toList (Array.emptyWithCapacity (hs.size + 1), false) (putF x)).2) = true
      then (forIn (m := Id) hs.toList (Array.emptyWithCapacity (hs.size + 1), false) (putF x)).1.push x
      else (forIn (m := Id) hs.toList (Array.emptyWithCapacity (hs.size + 1), false) (putF x)).1) := by
    unfold putHeard; simp only [Id.run]; rw [← Array.forIn_toList]; rfl
  rw [h]
  obtain ⟨e1, e2⟩ := put_loop x hs.toList (Array.emptyWithCapacity (hs.size + 1)) false
  generalize forIn (m := Id) hs.toList (Array.emptyWithCapacity (hs.size + 1), false) (putF x) = r at e1 e2 ⊢
  rw [e2]
  have e0 : (Array.emptyWithCapacity (α := Heard) (hs.size + 1)).toList = [] := rfl
  rw [e0, List.nil_append] at e1
  by_cases h : hs.toList.any (same x) = true
  · simp [h, e1]
  · have hm : hs.toList.map (putG x) = hs.toList := by
      conv => rhs; rw [← List.map_id hs.toList]
      apply List.map_congr_left; intro y hy; simp only [putG, id]
      rw [if_neg]; exact fun e => h (List.any_eq_true.mpr ⟨y, hy, e⟩)
    simp only [Bool.false_or, h, Bool.not_false, ite_true, Array.toList_push, e1, hm]
    simp [h]

theorem mem_put {hs : Array Heard} {x z : Heard} (h : z ∈ (putHeard hs x).toList) :
    z = x ∨ (z ∈ hs.toList ∧ key z ≠ key x) := by
  rw [putHeard_eq] at h
  by_cases hany : hs.toList.any (same x) = true
  · rw [if_pos hany] at h
    obtain ⟨y, hy, e⟩ := List.mem_map.mp h
    unfold putG at e
    by_cases hs' : same x y = true
    · rw [if_pos hs'] at e; exact Or.inl e.symm
    · rw [if_neg hs'] at e; subst e
      exact Or.inr ⟨hy, fun k => hs' ((same_iff x _).mpr k)⟩
  · rw [if_neg hany] at h
    rcases List.mem_append.mp h with h | h
    · exact Or.inr ⟨h, fun k => hany (List.any_eq_true.mpr ⟨z, h, (same_iff x z).mpr k⟩)⟩
    · exact Or.inl (List.mem_singleton.mp h)

theorem self_mem_put (hs : Array Heard) (x : Heard) : x ∈ (putHeard hs x).toList := by
  rw [putHeard_eq]
  split
  · rename_i h
    obtain ⟨y, hy, e⟩ := List.any_eq_true.mp h
    exact List.mem_map.mpr ⟨y, hy, by simp [putG, e]⟩
  · simp

theorem keep_put {hs : Array Heard} {x z : Heard} (hz : z ∈ hs.toList) (hk : key z ≠ key x) :
    z ∈ (putHeard hs x).toList := by
  rw [putHeard_eq]
  split
  · exact List.mem_map.mpr ⟨z, hz, by simp [putG, show ¬ same x z = true from fun e => hk ((same_iff x z).mp e)]⟩
  · exact List.mem_append_left _ hz

theorem keys_put {hs : Array Heard} (x : Heard) (h : (hs.toList.map key).Nodup) :
    ((putHeard hs x).toList.map key).Nodup := by
  rw [putHeard_eq]
  split
  · have : (hs.toList.map (putG x)).map key = hs.toList.map key := by
      rw [List.map_map]
      apply List.map_congr_left
      intro y _
      simp only [Function.comp, putG]
      split
      · rename_i e; exact ((same_iff x y).mp e).symm
      · rfl
    rw [this]; exact h
  · rename_i hn
    rw [List.map_append, List.nodup_append]
    refine ⟨h, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb e
    simp at hb; subst hb; subst e
    obtain ⟨y, hy, e⟩ := List.mem_map.mp ha
    exact hn (List.any_eq_true.mpr ⟨y, hy, (same_iff x y).mpr e⟩)

/-! ## A count of votes, and one taken out of it -/

/-- A count of votes to notarize a block or to skip: the kinds `Counts` is about. -/
def k13 (x : Heard) : Prop := x.kind = 1 ∨ x.kind = 3

/-- Rank `r`'s vote is counted in `x`. -/
def ones (x : Heard) (r : Nat) : Prop := Wire.u8 x.ranks r = 1

/-- Rank `r`'s stake in epoch `e`, as `cleanHeard` adds it up. -/
def stakeN (e : Epoch) (r : Nat) : Nat := if h : r < e.members.size then e.members[r].stake.toNat else 0

/-- A count of votes as `Pool.vote` keeps it, in epoch `e`: a byte for each rank; each vote's rank once, and
counted; and the stake no more than its votes' stake. -/
structure Good (e : Epoch) (x : Heard) : Prop where
  size : x.ranks.size = e.members.size
  nodup : (x.sigs.toList.map Prod.fst).Nodup
  sig1 : ∀ v ∈ x.sigs.toList, ones x v.1
  stake : x.stake.toNat ≤ (x.sigs.toList.map (fun v => stakeN e v.1)).sum

/-- `z` is `y` with votes taken out (or as it is): the same message, and if `y` counts as `Good` says, so does
`z`, with no vote counted that `y` did not count. -/
structure Below (e : Epoch) (y z : Heard) : Prop where
  key : key z = key y
  good : k13 y → Good e y → Good e z ∧ ∀ r, ones z r → ones y r

theorem below_refl (e : Epoch) (y : Heard) : Below e y y := ⟨rfl, fun _ g => ⟨g, fun _ h => h⟩⟩

theorem below_trans {e : Epoch} {x y z : Heard} (h1 : Below e x y) (h2 : Below e y z) : Below e x z := by
  refine ⟨h2.key.trans h1.key, fun k g => ?_⟩
  have k' : k13 y := by
    have := h1.key; simp only [key, Prod.ext_iff] at this; unfold k13 at k ⊢; rw [this.1]; exact k
  obtain ⟨g1, o1⟩ := h1.good k g
  obtain ⟨g2, o2⟩ := h2.good k' g1
  exact ⟨g2, fun r h => o1 r (o2 r h)⟩

theorem toNat_add_le (a b : UInt64) : (a + b).toNat ≤ a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_le _ _

theorem stakeN_eq (e : Epoch) (r : Nat) :
    (if hm : r < e.members.size then e.members[r].stake else 0).toNat = stakeN e r := by
  unfold stakeN; split <;> rfl

theorem u8_ne_of_ne (b : ByteArray) (i : Nat) (r : Nat) (hr : Wire.u8 b r = 1) (hi : i ≠ r) :
    Wire.u8 (if h : i < b.size then b.set i 2 h else b) r = 1 := by
  rw [u8_dset, if_neg (fun h => hi h.1)]; exact hr

theorem u8_one_set2 (b : ByteArray) (i r : Nat) (h : Wire.u8 (if h : i < b.size then b.set i 2 h else b) r = 1) :
    Wire.u8 b r = 1 := by
  rw [u8_dset] at h
  split at h
  · exact absurd h (by decide)
  · exact h

/-- The final loop of `cleanHeard`'s splitting: what is still to come, and what is kept so far. -/
def CleanInv (e : Epoch) (x : Heard) (rest : List Nat)
    (st : ByteArray × Array (Nat × ByteArray) × Bls12381.Point × UInt64) : Prop :=
  rest.Nodup ∧ (∀ j ∈ rest, j < x.sigs.size) ∧
  st.1.size = x.ranks.size ∧
  (∀ r, Wire.u8 st.1 r = 1 → Wire.u8 x.ranks r = 1) ∧
  (∀ w ∈ st.2.1.toList, ∃ j, ∃ hj : j < x.sigs.size, w = x.sigs[j] ∧ j ∉ rest) ∧
  (st.2.1.toList.map Prod.fst).Nodup ∧
  (∀ w ∈ st.2.1.toList, Wire.u8 st.1 w.1 = 1) ∧
  (∀ j ∈ rest, ∀ hj : j < x.sigs.size, Wire.u8 st.1 (x.sigs[j]).1 = Wire.u8 x.ranks (x.sigs[j]).1) ∧
  st.2.2.2.toNat ≤ (st.2.1.toList.map (fun v => stakeN e v.1)).sum

theorem sig_ne {x : Heard} (hd : (x.sigs.toList.map Prod.fst).Nodup) {i j : Nat} (hi : i < x.sigs.size)
    (hj : j < x.sigs.size) (ne : i ≠ j) : (x.sigs[i]).1 ≠ (x.sigs[j]).1 := by
  have hp := List.pairwise_iff_getElem.mp hd
  have hl : (x.sigs.toList.map Prod.fst).length = x.sigs.size := by simp
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · have := hp i j (by rw [hl]; exact hi) (by rw [hl]; exact hj) h
    simpa using this
  · have := hp j i (by rw [hl]; exact hj) (by rw [hl]; exact hi) h
    simp at this
    exact fun e => this e.symm

theorem cleanHeard_below (e : Epoch) (x : Heard) (slot version : UInt64) : Below e x (cleanHeard e x slot version) := by
  unfold cleanHeard
  unfold Id.run
  extract_lets n keyed h
  split
  · exact below_refl e x
  split
  · refine ⟨rfl, fun _ g => ?_⟩
    refine bind_inv (fun (r : ByteArray) => r.size = x.ranks.size ∧ ∀ i, Wire.u8 r i = 1 → Wire.u8 x.ranks i = 1)
      _ _ (fun y => Good e y ∧ ∀ r, ones y r → ones x r) ?_ ?_
    · refine forIn_array_inv (fun (r : ByteArray) => r.size = x.ranks.size ∧ ∀ i, Wire.u8 r i = 1 → Wire.u8 x.ranks i = 1)
        _ _ ?_ _ ⟨rfl, fun _ h => h⟩
      intro v _ r ⟨h1, h2⟩
      show (if hr : v.fst < r.size then r.set v.fst 2 hr else r).size = x.ranks.size ∧
        ∀ i, Wire.u8 (if hr : v.fst < r.size then r.set v.fst 2 hr else r) i = 1 → Wire.u8 x.ranks i = 1
      exact ⟨by rw [bsize_dset]; exact h1, fun i hi => h2 i (u8_one_set2 r v.1 i hi)⟩
    · intro r ⟨h1, h2⟩
      refine ⟨⟨h1.trans g.size, List.nodup_nil, fun v hv => absurd hv List.not_mem_nil, Nat.zero_le _⟩, h2⟩
  · refine bind_any _ _ _ ?_
    intro s
    refine ⟨rfl, fun _ g => ?_⟩
    extract_lets
    refine bind_inv (CleanInv e x []) _ _ (fun y => Good e y ∧ ∀ r, ones y r → ones x r) ?_ ?_
    · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
      refine forIn'_rest (CleanInv e x) _ _ ?_ _ ?_
      · intro a ha l' st hq
        obtain ⟨nd, lt, sz, sub, wj, wnd, w1, same, stk⟩ := hq
        have ai : a < x.sigs.size := lt a (List.mem_cons_self ..)
        have anl : a ∉ l' := (List.nodup_cons.mp nd).1
        have nd' : l'.Nodup := (List.nodup_cons.mp nd).2
        have lt' : ∀ j ∈ l', j < x.sigs.size := fun j hj => lt j (List.mem_cons_of_mem _ hj)
        by_cases hb : hasIndex s.fst a = true
        · refine ⟨(if hr : (x.sigs[a]).1 < st.1.size then st.1.set (x.sigs[a]).1 2 hr else st.1,
            st.2.1, st.2.2.1, st.2.2.2), ?_, ?_⟩
          · show (if hasIndex s.fst a = true then _ else _) = _
            rw [if_pos hb]; rfl
          refine ⟨nd', lt', by simp only; rw [bsize_dset]; exact sz, fun r hr => sub r (u8_one_set2 _ _ _ hr), ?_,
            wnd, ?_, ?_, stk⟩
          · intro w hw
            obtain ⟨j, hj, ew, jn⟩ := wj w hw
            exact ⟨j, hj, ew, fun m => jn (List.mem_cons_of_mem _ m)⟩
          · intro w hw
            obtain ⟨j, hj, ew, jn⟩ := wj w hw
            have jne : j ≠ a := fun e => jn (e ▸ List.mem_cons_self ..)
            simp only
            apply u8_ne_of_ne _ _ _ (w1 w hw)
            rw [ew]; exact sig_ne g.nodup ai hj (Ne.symm jne)
          · intro j hj hjl
            have jne : j ≠ a := fun e => anl (e ▸ hj)
            simp only
            rw [u8_dset, if_neg (fun hh => sig_ne g.nodup ai hjl (Ne.symm jne) hh.1)]
            exact same j (List.mem_cons_of_mem _ hj) hjl
        · refine ⟨(st.1, st.2.1.push x.sigs[a], st.2.2.1.add (Votes.point ⟨x.kind, slot, x.block, (x.sigs[a]).2, ByteArray.empty⟩),
            st.2.2.2 + (if hm : (x.sigs[a]).1 < e.members.size then e.members[(x.sigs[a]).1].stake else 0)), ?_, ?_⟩
          · show (if hasIndex s.fst a = true then _ else _) = _
            rw [if_neg hb]; rfl
          refine ⟨nd', lt', sz, sub, ?_, ?_, ?_, ?_, ?_⟩
          · intro w hw
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hw
            rcases hw with hw | hw
            · obtain ⟨j, hj, ew, jn⟩ := wj w hw
              exact ⟨j, hj, ew, fun m => jn (List.mem_cons_of_mem _ m)⟩
            · exact ⟨a, ai, hw, anl⟩
          · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
            rw [List.nodup_append]
            refine ⟨wnd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
            intro u hu v hv
            simp only [List.mem_singleton] at hv
            subst hv
            obtain ⟨w, hw, ew⟩ := List.mem_map.mp hu
            obtain ⟨j, hj, ew', jn⟩ := wj w hw
            have jne : j ≠ a := fun e => jn (e ▸ List.mem_cons_self ..)
            rw [← ew, ew']
            exact sig_ne g.nodup hj ai jne
          · intro w hw
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hw
            rcases hw with hw | hw
            · exact w1 w hw
            · subst hw
              rw [same a (List.mem_cons_self ..) ai]
              exact g.sig1 _ (Array.mem_def.mp (Array.getElem_mem ai))
          · intro j hj hjl
            exact same j (List.mem_cons_of_mem _ hj) hjl
          · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.sum_append,
              List.sum_cons, List.sum_nil, Nat.add_zero]
            refine Nat.le_trans (toNat_add_le _ _) ?_
            rw [stakeN_eq]
            exact Nat.add_le_add_right stk _
      · refine ⟨List.nodup_range' .., fun j hj => ?_, rfl, fun _ h => h, fun w hw => absurd hw List.not_mem_nil,
          List.nodup_nil, fun w hw => absurd hw List.not_mem_nil, fun _ _ _ => rfl, Nat.zero_le _⟩
        simp [List.mem_range', Std.Legacy.Range.size] at hj
        omega
    · intro st hq
      obtain ⟨_, _, sz, sub, wj, wnd, w1, _, stk⟩ := hq
      exact ⟨⟨sz.trans g.size, wnd, w1, stk⟩, sub⟩

end Keeps
end VoteService
