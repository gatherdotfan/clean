import Proofs.VotePool
set_option linter.deprecated false

/-!
# The vote service's Pool counts as `Counts` says

`VotePool` takes `Counts` as given: how `Pool.vote` keeps the votes of a slot. Here, of the code of
`Pool.vote`, `Pool.prune` and `Pool.certificate` (`lib/Solana/VoteService.lean`), that every Pool they make from
the empty Pool counts so (`pool_counts`), for the votes it counts (`cntOf`: a rank whose byte is 1 in a count
of votes of the slot), when each vote of the slot is checked against the slot's epoch and that epoch's ranks
are distinct nodes of the network with no more stake than they have in it.

The invariant (`Inv`, `HI`): one tally a slot; in the slot's tally, counts of distinct messages, each count
of votes to notarize or to skip with a byte for each rank, its votes' ranks distinct and counted, and its stake
no more than theirs (`Good`); a rank counted in such a count has its mark (1 or 4) set; and a rank is counted
in at most one of them. A vote the tally admits keeps it (`HI_vote`: `Tally.admits` refuses a vote to notarize
or to skip after either); taking false signatures out keeps it (`cleanHeard_below`, through the splitting
loop and the rebuilding of the count); and so do both of `Pool.vote`'s loops, which put counts with votes taken
out in place of the counts they came from (`HI_put`), `Pool.prune` (`inv_prune`) and `Pool.certificate`
(`inv_certificate`).
-/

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
    simp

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

/-! ## A slot's tally -/

theorem u8_forall (P : UInt8 → Prop) (h : ∀ n < 256, P (UInt8.ofNat n)) (x : UInt8) : P x := by
  have := h x.toNat (UInt8.toNat_lt x)
  rwa [UInt8.ofNat_toNat] at this

set_option maxRecDepth 100000 in
theorem bits_or (x c b : UInt8) (hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 4 ∨ c = 8) (hb : b = 1 ∨ b = 4)
    (h : x &&& b ≠ 0) : (x ||| c) &&& b ≠ 0 := by
  revert x h
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    exact u8_forall _ (by decide)

set_option maxRecDepth 100000 in
theorem bits_add (x b : UInt8) (hb : b = 1 ∨ b = 4) (h3 : x >>> 4 < 3) (h : x &&& b ≠ 0) : (x + 16) &&& b ≠ 0 := by
  revert x
  rcases hb with rfl | rfl <;> exact u8_forall _ (by decide)

set_option maxRecDepth 100000 in
theorem bits_or_self (x : UInt8) : (x ||| 1) &&& 1 ≠ 0 ∧ (x ||| 4) &&& 4 ≠ 0 := by
  revert x; exact u8_forall _ (by decide)

set_option maxRecDepth 100000 in
theorem bits_five (x : UInt8) : (x &&& 5 = 0 → x &&& 1 = 0 ∧ x &&& 4 = 0) ∧ (x &&& 15 = 0 → x &&& 1 = 0 ∧ x &&& 4 = 0) := by
  revert x; exact u8_forall _ (by decide)

theorem markOf_cases (k : UInt8) : markOf k = 0 ∨ markOf k = 1 ∨ markOf k = 2 ∨ markOf k = 4 ∨ markOf k = 8 := by
  unfold markOf
  split
  · exact Or.inr (Or.inl rfl)
  split
  · exact Or.inr (Or.inr (Or.inl rfl))
  split
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  split
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · exact Or.inl rfl

theorem markOf_1 : markOf 1 = 1 := rfl
theorem markOf_3 : markOf 3 = 4 := rfl

/-- What `Tally.admits` says of a rank's mark. -/
theorem admits_bits {t : Tally} {rank : Nat} {m : Votes.Message} (h : t.admits rank m = true) :
    (m.kind = 1 → mk t.marks rank &&& 5 = 0) ∧ (m.kind = 3 → mk t.marks rank &&& 15 = 0) ∧
    (m.kind = 4 → mk t.marks rank >>> 4 < 3) := by
  unfold Tally.admits at h
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · simp only [k] at h; simp at h; exact h.1
  · simp only [k] at h; simp at h; exact h
  · simp only [k] at h; simp at h; exact h.1.1.2

/-- The invariant of a slot's tally (`marks`, and the counts of votes `hs`), in its epoch `e`: each rank's mark
of a vote to notarize (1) or to skip (4) is set if a count of such votes counts it; the counts are of distinct
messages; and each rank is counted in at most one count of votes to notarize or to skip, which `got` says it
sent. -/
structure HI (e : Epoch) (got : Nat → UInt8 → ByteArray → Prop) (marks : ByteArray) (hs : Array Heard) : Prop where
  msize : marks.size = e.members.size
  keys : (hs.toList.map key).Nodup
  good : ∀ x ∈ hs.toList, k13 x → Good e x
  mark1 : ∀ x ∈ hs.toList, x.kind = 1 → ∀ r, ones x r → mk marks r &&& 1 ≠ 0
  mark3 : ∀ x ∈ hs.toList, x.kind = 3 → ∀ r, ones x r → mk marks r &&& 4 ≠ 0
  one : ∀ x ∈ hs.toList, ∀ y ∈ hs.toList, k13 x → k13 y → ∀ r, ones x r → ones y r → key x = key y
  got : ∀ x ∈ hs.toList, k13 x → ∀ r, ones x r → got r x.kind x.block

theorem key_kind {x y : Heard} (h : key x = key y) : x.kind = y.kind := by
  simp only [key, Prod.ext_iff] at h; exact h.1

theorem key_block {x y : Heard} (h : key x = key y) : x.block = y.block := by
  simp only [key, Prod.ext_iff] at h; exact h.2

theorem k13_of_key {x y : Heard} (h : key x = key y) (k : k13 y) : k13 x := by
  unfold k13; rw [key_kind h]; exact k

/-- Putting in place of a count of votes the same with votes taken out keeps the invariant. -/
theorem HI_put {e : Epoch} {got : Nat → UInt8 → ByteArray → Prop} {marks : ByteArray} {hs : Array Heard} {y z : Heard}
    (hI : HI e got marks hs) (hy : y ∈ hs.toList) (hb : Below e y z) : HI e got marks (putHeard hs z) := by
  have zk : ∀ (k : k13 z), Good e z ∧ ∀ r, ones z r → ones y r := fun k =>
    hb.good (k13_of_key hb.key.symm k) (hI.good y hy (k13_of_key hb.key.symm k))
  refine ⟨hI.msize, keys_put z hI.keys, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw k
    rcases mem_put hw with rfl | ⟨hw, _⟩
    · exact (zk k).1
    · exact hI.good w hw k
  · intro w hw k r o
    rcases mem_put hw with rfl | ⟨hw, _⟩
    · have k' : k13 w := Or.inl k
      exact hI.mark1 y hy (by rw [← key_kind hb.key]; exact k) r ((zk k').2 r o)
    · exact hI.mark1 w hw k r o
  · intro w hw k r o
    rcases mem_put hw with rfl | ⟨hw, _⟩
    · have k' : k13 w := Or.inr k
      exact hI.mark3 y hy (by rw [← key_kind hb.key]; exact k) r ((zk k').2 r o)
    · exact hI.mark3 w hw k r o
  · intro a ha b hb' ka kb r oa ob
    rcases mem_put ha with rfl | ⟨ha2, _⟩ <;> rcases mem_put hb' with rfl | ⟨hb2, _⟩
    · rfl
    · exact hb.key.trans (hI.one y hy b hb2 (k13_of_key hb.key.symm ka) kb r ((zk ka).2 r oa) ob)
    · exact (hI.one a ha2 y hy ka (k13_of_key hb.key.symm kb) r oa ((zk kb).2 r ob)).trans hb.key.symm
    · exact hI.one a ha2 b hb2 ka kb r oa ob
  · intro w hw k r o
    rcases mem_put hw with rfl | ⟨hw, _⟩
    · have := hI.got y hy (k13_of_key hb.key.symm k) r ((zk k).2 r o)
      rw [key_kind hb.key, key_block hb.key]; exact this
    · exact hI.got w hw k r o

theorem below_made (e : Epoch) (y : Heard) (mde : UInt8) :
    Below e y ⟨y.kind, y.block, y.ranks, y.signature, y.stake, mde, y.sigs⟩ :=
  ⟨rfl, fun _ g => ⟨⟨g.size, g.nodup, g.sig1, g.stake⟩, fun _ h => h⟩⟩

theorem HI_fresh (e : Epoch) (got : Nat → UInt8 → ByteArray → Prop) (c : Nat) (hc : c = e.members.size) :
    HI e got (Fast.zeroed c c) (Array.emptyWithCapacity 3) := by
  refine ⟨by rw [(zeroed_spec c c).2, hc], List.nodup_nil, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro x hx <;> exact absurd hx List.not_mem_nil

/-- The marks after a vote `Tally.admits`: no mark of a vote to notarize or to skip is lost. -/
theorem marks_keep {t : Tally} {rank : Nat} {m : Votes.Message} (hadm : t.admits rank m = true) (r : Nat) (b : UInt8)
    (hb : b = 1 ∨ b = 4) (h : mk t.marks r &&& b ≠ 0) :
    mk (if h : rank < t.marks.size then t.marks.set rank
      (if (m.kind == 4) = true then mk t.marks rank + 16 else mk t.marks rank ||| markOf m.kind) h else t.marks) r
      &&& b ≠ 0 := by
  rw [mk_dset]
  split
  · rename_i hh
    obtain ⟨rfl, _⟩ := hh
    split
    · rename_i k4
      exact bits_add _ _ hb ((admits_bits hadm).2.2 (by simpa using k4)) h
    · exact bits_or _ _ _ (markOf_cases _) hb h
  · exact h

/-- **A vote counted keeps a tally's invariant**: the vote of rank `rank`, `m`, that the tally admits, its mark set
and it counted in the count of votes of its message (`was`, or a new one). -/
theorem HI_vote {e : Epoch} {got : Nat → UInt8 → ByteArray → Prop} {t : Tally} {rank : Nat} {m : Votes.Message}
    (hI : HI e got t.marks t.heard) (hr : rank < e.members.size) (hadm : t.admits rank m = true)
    (hg : (m.kind = 1 ∨ m.kind = 3) → got rank m.kind m.block) (was : Heard)
    (hwas : findHeard t.heard m.kind m.block = some was ∨ (findHeard t.heard m.kind m.block = none ∧
      was = ⟨m.kind, m.block, Fast.zeroed e.members.size e.members.size, Bls12381.Point.infinity, 0, 0,
        Array.emptyWithCapacity 4⟩))
    (sig : Bls12381.Point) :
    HI e got (if h : rank < t.marks.size then t.marks.set rank
        (if (m.kind == 4) = true then mk t.marks rank + 16 else mk t.marks rank ||| markOf m.kind) h else t.marks)
      (putHeard t.heard ⟨m.kind, m.block, (if h : rank < was.ranks.size then was.ranks.set rank 1 h else was.ranks),
        sig, was.stake + (e.members[rank]'hr).stake, was.made, was.sigs.push (rank, m.signature)⟩) := by
  generalize hH : (⟨m.kind, m.block, (if h : rank < was.ranks.size then was.ranks.set rank 1 h else was.ranks),
        sig, was.stake + (e.members[rank]'hr).stake, was.made, was.sigs.push (rank, m.signature)⟩ : Heard) = H
  have Hk : H.kind = m.kind := by rw [← hH]
  have Hb : H.block = m.block := by rw [← hH]
  have wk : was.kind = m.kind ∧ was.block = m.block := by
    rcases hwas with h | ⟨_, rfl⟩
    · exact (findHeard_some h).2
    · exact ⟨rfl, rfl⟩
  have HW : key H = key was := by simp only [key, Hk, Hb, wk.1, wk.2]
  have wones : ∀ r, ones was r → was ∈ t.heard.toList := by
    intro r o
    rcases hwas with h | ⟨_, rfl⟩
    · exact (findHeard_some h).1
    · unfold ones at o; rw [(zeroed_spec _ _).1] at o; exact absurd o (by decide)
  have hones : ∀ r, ones H r → r = rank ∨ ones was r := by
    intro r o
    unfold ones at o; rw [← hH] at o; simp only at o
    rw [u8_dset] at o
    split at o
    · rename_i hh; exact Or.inl hh.1.symm
    · exact Or.inr o
  have wgood : (m.kind = 1 ∨ m.kind = 3) → Good e was := by
    intro k
    rcases hwas with h | ⟨_, rfl⟩
    · obtain ⟨h1, h2⟩ := findHeard_some h
      exact hI.good was h1 (by unfold k13; rw [h2.1]; exact k)
    · exact ⟨(zeroed_spec _ _).2, List.nodup_nil, fun v hv => absurd hv List.not_mem_nil, Nat.zero_le _⟩
  have mk0 : (m.kind = 1 ∨ m.kind = 3) → mk t.marks rank &&& 1 = 0 ∧ mk t.marks rank &&& 4 = 0 := by
    intro k
    rcases k with k | k
    · exact (bits_five _).1 ((admits_bits hadm).1 k)
    · exact (bits_five _).2 ((admits_bits hadm).2.1 k)
  have noprior : (m.kind = 1 ∨ m.kind = 3) → ∀ y ∈ t.heard.toList, k13 y → ¬ ones y rank := by
    intro k y hy ky o
    rcases ky with ky | ky
    · exact hI.mark1 y hy ky rank o (mk0 k).1
    · exact hI.mark3 y hy ky rank o (mk0 k).2
  refine ⟨by rw [bsize_dset]; exact hI.msize, keys_put H hI.keys, ?_, ?_, ?_, ?_, ?_⟩
  · -- each count is as `Good` says
    intro w hw k
    rcases mem_put hw with rfl | ⟨hw, _⟩
    · have km : m.kind = 1 ∨ m.kind = 3 := by rw [← Hk]; exact k
      have g := wgood km
      have rs : rank < was.ranks.size := by rw [g.size]; exact hr
      have notw : ¬ ones was rank := fun o => noprior km was (wones rank o) (by unfold k13; rw [wk.1]; exact km) o
      rw [← hH]
      refine ⟨by simp only; rw [bsize_dset]; exact g.size, ?_, ?_, ?_⟩
      · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
        rw [List.nodup_append]
        refine ⟨g.nodup, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
        intro u hu v hv
        simp only [List.mem_singleton] at hv
        subst hv
        obtain ⟨w, hw, ew⟩ := List.mem_map.mp hu
        intro e'
        rw [← ew] at e'
        exact notw (e' ▸ g.sig1 w hw)
      · intro v hv
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hv
        unfold ones; simp only
        rw [u8_dset]
        rcases hv with hv | hv
        · split
          · rfl
          · exact g.sig1 v hv
        · subst hv; rw [if_pos ⟨rfl, rs⟩]; rfl
      · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.sum_append,
          List.sum_cons, List.sum_nil, Nat.add_zero]
        refine Nat.le_trans (toNat_add_le _ _) ?_
        have : (e.members[rank]'hr).stake.toNat = stakeN e rank := by unfold stakeN; rw [dif_pos hr]
        rw [this]
        exact Nat.add_le_add_right g.stake _
    · exact hI.good w hw k
  · -- marks of votes to notarize
    intro w hw k r o
    rcases mem_put hw with rfl | ⟨hw, _⟩
    · rcases hones r o with rfl | o'
      · rw [mk_dset, if_pos ⟨rfl, by rw [hI.msize]; exact hr⟩]
        have k1 : m.kind = 1 := by rw [← Hk]; exact k
        simp only [k1]
        exact (bits_or_self _).1
      · exact marks_keep hadm r 1 (Or.inl rfl) (hI.mark1 was (wones r o') (by rw [wk.1, ← Hk]; exact k) r o')
    · exact marks_keep hadm r 1 (Or.inl rfl) (hI.mark1 w hw k r o)
  · -- marks of votes to skip
    intro w hw k r o
    rcases mem_put hw with rfl | ⟨hw, _⟩
    · rcases hones r o with rfl | o'
      · rw [mk_dset, if_pos ⟨rfl, by rw [hI.msize]; exact hr⟩]
        have k3 : m.kind = 3 := by rw [← Hk]; exact k
        simp only [k3]
        exact (bits_or_self _).2
      · exact marks_keep hadm r 4 (Or.inr rfl) (hI.mark3 was (wones r o') (by rw [wk.1, ← Hk]; exact k) r o')
    · exact marks_keep hadm r 4 (Or.inr rfl) (hI.mark3 w hw k r o)
  · -- each rank counted once
    have side : ∀ y ∈ t.heard.toList, k13 H → k13 y → ∀ r, ones H r → ones y r → key H = key y := by
      intro y hy kH ky r oH oy
      have km : m.kind = 1 ∨ m.kind = 3 := by rw [← Hk]; exact kH
      rcases hones r oH with rfl | o'
      · exact absurd oy (noprior km y hy ky)
      · exact HW.trans (hI.one was (wones r o') y hy (by unfold k13; rw [wk.1]; exact km) ky r o' oy)
    intro a ha b hb ka kb r oa ob
    rcases mem_put ha with rfl | ⟨ha2, _⟩ <;> rcases mem_put hb with rfl | ⟨hb2, _⟩
    · rfl
    · exact side b hb2 ka kb r oa ob
    · exact (side a ha2 kb ka r ob oa).symm
    · exact hI.one a ha2 b hb2 ka kb r oa ob
  · -- what is counted was sent
    intro w hw k r o
    rcases mem_put hw with rfl | ⟨hw, _⟩
    · rw [Hk, Hb]
      have km : m.kind = 1 ∨ m.kind = 3 := by rw [← Hk]; exact k
      rcases hones r o with rfl | o'
      · exact hg km
      · have := hI.got was (wones r o') (by unfold k13; rw [wk.1]; exact km) r o'
        rw [wk.1, wk.2] at this; exact this
    · exact hI.got w hw k r o

/-! ## The Pool -/

/-- **The Pool's invariant** for `slot`, whose epoch is `e`: one tally for each slot, and the tally of `slot` as
`HI` says. -/
structure Inv (e : Epoch) (got : Nat → UInt8 → ByteArray → Prop) (slot : UInt64) (p : Pool) : Prop where
  slots : (p.tallies.toList.map Tally.slot).Nodup
  tally : ∀ t ∈ p.tallies.toList, t.slot = slot → HI e got t.marks t.heard

theorem inv_empty (e : Epoch) (got : Nat → UInt8 → ByteArray → Prop) (slot : UInt64) : Inv e got slot Pool.empty :=
  ⟨List.nodup_nil, fun _ ht => absurd ht List.not_mem_nil⟩

/-- Where `Pool.vote` finds the tally of a slot: one of that slot, or past the end if there is none. -/
def AtP (ts : Array Tally) (sl : UInt64) (rest : List Nat) (a : Nat) : Prop :=
  (∀ k ∈ rest, k < ts.size) ∧ (∀ h : a < ts.size, (ts[a]'h).slot = sl) ∧
  (ts.size ≤ a → ∀ k (hk : k < ts.size), k ∉ rest → (ts[k]'hk).slot ≠ sl)

theorem prune_tallies (p : Pool) (root : UInt64) :
    (p.prune root).tallies.toList = p.tallies.toList.filter (fun t => decide (t.slot + rewardDelay > root)) := by
  have loop : ∀ (l : List Tally) (acc : Array Tally),
      (forIn (m := Id) l acc (fun t r => if t.slot + rewardDelay > root then pure (ForInStep.yield (r.push t))
        else pure (ForInStep.yield r))).toList = acc.toList ++ l.filter (fun t => decide (t.slot + rewardDelay > root)) := by
    intro l
    induction l with
    | nil => intro acc; simp; rfl
    | cons a l ih =>
      intro acc
      rw [List.forIn_cons]
      by_cases h : a.slot + rewardDelay > root
      · rw [if_pos h]
        show (forIn (m := Id) l (acc.push a) _).toList = _
        rw [ih]; simp [h]
      · rw [if_neg h]
        show (forIn (m := Id) l acc _).toList = _
        rw [ih]; simp [h]
  have e : (p.prune root).tallies = forIn (m := Id) p.tallies (Array.emptyWithCapacity p.tallies.size)
      (fun t r => if t.slot + rewardDelay > root then pure (ForInStep.yield (r.push t)) else pure (ForInStep.yield r)) :=
    rfl
  rw [e, ← Array.forIn_toList, loop]
  rfl

theorem inv_prune {e : Epoch} {got : Nat → UInt8 → ByteArray → Prop} {slot : UInt64} {p : Pool} (h : Inv e got slot p)
    (root : UInt64) : Inv e got slot (p.prune root) := by
  refine ⟨?_, fun t ht hs => ?_⟩
  · rw [prune_tallies]; exact (List.Sublist.map _ List.filter_sublist).nodup h.slots
  · rw [prune_tallies] at ht; exact h.tally t (List.mem_filter.mp ht).1 hs

theorem inv_certificate {e : Epoch} {got : Nat → UInt8 → ByteArray → Prop} {slot : UInt64} {p : Pool}
    (h : Inv e got slot p) (schedule : EpochSchedule.Schedule) (epochs : Array Epoch) (m : Votes.Message)
    (version : UInt64) : Inv e got slot (p.certificate schedule epochs m version).1 := by
  unfold Pool.certificate
  split
  · exact h
  · split
    · exact h
    · split
      · exact ⟨h.slots, h.tally⟩
      · exact h

theorem vote_keeps {es : Epoch} {got : Nat → UInt8 → ByteArray → Prop} {slot : UInt64} {p : Pool}
    (hI : Inv es got slot p) (e : Epoch) (rank : Nat) (m : Votes.Message) (version : UInt64)
    (he : m.slot = slot → e = es) (hg : m.slot = slot → (m.kind = 1 ∨ m.kind = 3) → got rank m.kind m.block) :
    Inv es got slot (p.vote e rank m version).1 := by
  unfold Pool.vote
  unfold Id.run
  extract_lets count at0 made0 known0 total sk
  split
  · exact hI
  split
  · exact hI
  rename_i hrank
  refine bind_inv (AtP p.tallies m.slot []) _ _ (fun (r : Pool × Option Votes.Message) => Inv es got slot r.1) ?_ ?_
  · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    refine forIn'_rest (AtP p.tallies m.slot) _ _ ?_ _ ?_
    · intro k hk l' a0 ⟨hlt, hm, hn⟩
      have kl : k < p.tallies.size := hlt k (List.mem_cons_self ..)
      have lt' : ∀ j ∈ l', j < p.tallies.size := fun j hj => hlt j (List.mem_cons_of_mem _ hj)
      by_cases hs : (p.tallies[k]'kl).slot = m.slot
      · refine ⟨k, ?_, lt', fun _ => hs, fun h => absurd kl (by omega)⟩
        dsimp only
        split
        · rfl
        · rename_i hne; exact absurd (by simp [hs]) hne
      · refine ⟨a0, ?_, lt', hm, fun hge j hj hjn => ?_⟩
        · dsimp only
          split
          · rename_i heq; exact absurd (by simpa using heq) hs
          · rfl
        · by_cases hjk : j = k
          · subst hjk; exact hs
          · exact hn hge j hj (fun hm' => by
              rcases List.mem_cons.mp hm' with h | h
              · exact hjk h
              · exact hjn h)
    · refine ⟨fun j hj => ?_, fun h => absurd h (Nat.lt_irrefl _), fun _ j hj hjn => absurd ?_ hjn⟩
      · simp [List.mem_range', Std.Legacy.Range.size] at hj; omega
      · simp [List.mem_range', Std.Legacy.Range.size]; omega
  · intro a ha
    extract_lets at2 t mark marks was ranks stake heard heards jp nf block cKind jp2
    have hr : rank < e.members.size := by omega
    have tslot : t.slot = m.slot := by
      show (if h : a < p.tallies.size then p.tallies[a] else _).slot = m.slot
      split
      · rename_i h; exact ha.2.1 h
      · rfl
    have tHI : m.slot = slot → HI es got t.marks t.heard := by
      intro hc
      show HI es got (if h : a < p.tallies.size then p.tallies[a] else _).marks
        (if h : a < p.tallies.size then p.tallies[a] else _).heard
      split
      · rename_i h
        exact hI.tally _ (Array.mem_def.mp (Array.getElem_mem h)) ((ha.2.1 h).trans hc)
      · exact HI_fresh es got count (by show e.members.size = _; rw [he hc])
    have hjp : ∀ u hd hs mk kn, (m.slot = slot → HI es got marks hs) → Inv es got slot (jp u hd hs mk kn).1 := by
      intro u hd hs mk kn hc
      show Inv es got slot ⟨p.root, if h : a < p.tallies.size then p.tallies.set a ⟨t.slot, marks, hs⟩ h
        else p.tallies.push ⟨t.slot, marks, hs⟩, kn⟩
      split
      · rename_i h
        refine ⟨?_, ?_⟩
        · show ((p.tallies.set a ⟨t.slot, marks, hs⟩ h).toList.map Tally.slot).Nodup
          rw [Array.toList_set, List.map_set]
          have hl : a < (p.tallies.toList.map Tally.slot).length := by simp; exact h
          have : t.slot = (p.tallies.toList.map Tally.slot)[a]'hl := by
            rw [tslot]; simp; exact (ha.2.1 h).symm
          rw [this, List.set_getElem_self]; exact hI.slots
        · intro t' ht' hs'
          have ht'' : t' ∈ (p.tallies.toList.set a ⟨t.slot, marks, hs⟩) := by
            rw [← Array.toList_set (h := h)]; exact ht'
          rcases List.mem_or_eq_of_mem_set ht'' with ht' | rfl
          · exact hI.tally t' ht' hs'
          · exact hc (tslot.symm.trans hs')
      · rename_i h
        refine ⟨?_, ?_⟩
        · show ((p.tallies.push ⟨t.slot, marks, hs⟩).toList.map Tally.slot).Nodup
          rw [Array.toList_push, List.map_append, List.nodup_append]
          refine ⟨hI.slots, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
          intro u hu v hv ee
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hv
          subst hv; subst ee
          obtain ⟨t', ht', e1⟩ := List.mem_map.mp hu
          obtain ⟨k, hk, e2⟩ := List.mem_iff_getElem.mp ht'
          have hk' : k < p.tallies.size := by simpa using hk
          refine ha.2.2 (by omega) k hk' List.not_mem_nil ?_
          rw [← tslot, ← e1, ← e2, Array.getElem_toList]
        · intro t' ht' hs'
          have ht'' : t' ∈ p.tallies.toList ++ [⟨t.slot, marks, hs⟩] := by
            rw [← Array.toList_push]; exact ht'
          rcases List.mem_append.mp ht'' with ht' | ht'
          · exact hI.tally t' ht' hs'
          · simp only [List.mem_singleton] at ht'; subst ht'; exact hc (tslot.symm.trans hs')
    -- (a vote passed an epoch of another size than the slot's tally is not counted: the Pool is unchanged)
    split
    · exact hI
    split
    · exact hI
    rename_i hadm0
    have hadm : t.admits rank m = true := by simpa using hadm0
    have hwas : m.slot = slot → findHeard t.heard m.kind m.block = some was ∨
        (findHeard t.heard m.kind m.block = none ∧ was = ⟨m.kind, m.block, Fast.zeroed es.members.size es.members.size,
          Bls12381.Point.infinity, 0, 0, Array.emptyWithCapacity 4⟩) := by
      intro hc
      have ee := he hc; subst ee
      rcases hf : findHeard t.heard m.kind m.block with _ | x
      · exact Or.inr ⟨rfl, by simp only [was, hf]; rfl⟩
      · exact Or.inl (by simp only [was, hf])
    have h0 : m.slot = slot → HI es got marks heards := by
      intro hc
      have h1 := tHI hc
      have h2 := hwas hc
      have h3 := hg hc
      have ee := he hc; subst ee
      exact HI_vote h1 hr hadm h3 was h2 _
    have hmem0 : heard ∈ heards.toList := self_mem_put _ _
    have hjp2 : ∀ u hd hs mk kn, (m.slot = slot → HI es got marks hs) → Inv es got slot (jp2 u hd hs mk kn).1 := by
      intro u hd hs mk kn hc
      simp only [jp2]
      split
      · split
        · exact hjp () hd hs mk kn hc
        · rename_i second0 hs0
          have ckey : ∀ f, findHeard hs (if nf = true then 1 else 3) block = some f → key f ≠ key second0 := by
            intro f hf hk
            have k1 := (findHeard_some hf).2.1
            have k2 := (findHeard_some hs0).2.1
            have := key_kind hk
            rw [k1, k2] at this
            by_cases hn : nf = true <;> simp [hn] at this
          refine bind_inv (fun (st : Array Heard × Option Votes.Message × Array Voter.Act × Heard × Option Heard) =>
              (m.slot = slot → HI es got marks st.1) ∧ st.2.2.2.1 ∈ st.1.toList ∧
                ∀ f, st.2.2.2.2 = some f → f ∈ st.1.toList ∧ key f ≠ key st.2.2.2.1)
            _ _ (fun (r : Pool × Option Votes.Message) => Inv es got slot r.1) ?_ ?_
          · refine forIn_range_inv (fun (st : Array Heard × Option Votes.Message × Array Voter.Act × Heard × Option Heard) =>
              (m.slot = slot → HI es got marks st.1) ∧ st.2.2.2.1 ∈ st.1.toList ∧
                ∀ f, st.2.2.2.2 = some f → f ∈ st.1.toList ∧ key f ≠ key st.2.2.2.1) _ _ ?_ _
              ⟨hc, (findHeard_some hs0).1, fun f hf => ⟨(findHeard_some hf).1, ckey f hf⟩⟩
            intro i st ⟨h1, h2, h3⟩
            split
            · exact ⟨h1, h2, h3⟩
            · split
              · exact ⟨h1, h2, h3⟩
              · split
                · rename_i x hx
                  have bs := cleanHeard_below e st.2.2.2.1 m.slot version
                  have bx := cleanHeard_below e x m.slot version
                  obtain ⟨xm, xk⟩ := h3 x hx
                  have xk' : key x ≠ key (cleanHeard e st.2.2.2.1 m.slot version) := by rw [bs.key]; exact xk
                  have xm' := keep_put (x := cleanHeard e st.2.2.2.1 m.slot version) xm xk'
                  have yk : key (cleanHeard e st.2.2.2.1 m.slot version) ≠ key (cleanHeard e x m.slot version) := by
                    rw [bx.key]; exact fun h => xk' h.symm
                  refine ⟨fun hc' => ?_, keep_put (self_mem_put _ _) yk, ?_⟩
                  · have ee := he hc'; subst ee
                    exact HI_put (HI_put (h1 hc') h2 bs) xm' bx
                  · intro f hf
                    have hf' : some (cleanHeard e x m.slot version) = some f := hf
                    cases hf'
                    exact ⟨self_mem_put _ _, fun h => yk h.symm⟩
                · refine ⟨fun hc' => ?_, self_mem_put _ _, ?_⟩
                  · have ee := he hc'; subst ee
                    exact HI_put (h1 hc') h2 (cleanHeard_below _ _ _ _)
                  · intro f hf
                    rename_i hn
                    have hf' : st.2.2.2.2 = some f := hf
                    rw [hn] at hf'; cases hf'
          · intro st hst
            exact hjp () hd st.1 st.2.1 st.2.2.1 hst.1
      · exact hjp () hd hs mk kn hc
    split
    · split
      · refine bind_inv (fun (st : Heard × Option Votes.Message × Array Voter.Act) => m.slot = slot → Below es heard st.1)
          _ _ (fun (r : Pool × Option Votes.Message) => Inv es got slot r.1) ?_ ?_
        · refine forIn_range_inv (fun (st : Heard × Option Votes.Message × Array Voter.Act) =>
            m.slot = slot → Below es heard st.1) _ _ ?_ _ (fun _ => below_refl es heard)
          intro i st hst hc
          specialize hst hc
          dsimp only
          have ee := he hc; subst ee
          repeat' split
          all_goals first
            | exact hst
            | exact below_trans hst (below_made _ _ _)
            | exact below_trans hst (cleanHeard_below _ _ _ _)
        · intro st hst
          dsimp only
          exact hjp2 () st.1 (putHeard heards st.1) st.2.1 st.2.2 (fun hc => HI_put (h0 hc) hmem0 (hst hc))
      · exact hjp2 () heard heards made0 known0 h0
    · exact hjp () heard heards made0 known0 h0

/-- The Pools that calls to `Pool.vote`, `Pool.prune` and `Pool.certificate` make from the empty Pool, in which
each vote of `slot` is checked against the slot's epoch `e` and, if it is to notarize or to skip, is one that
`got` says its rank sent. -/
inductive Reach (e : Epoch) (got : Nat → UInt8 → ByteArray → Prop) (slot : UInt64) : Pool → Prop where
  | empty : Reach e got slot Pool.empty
  | vote {p : Pool} (e' : Epoch) (rank : Nat) (m : Votes.Message) (version : UInt64) :
      Reach e got slot p → (m.slot = slot → e' = e) →
      (m.slot = slot → (m.kind = 1 ∨ m.kind = 3) → got rank m.kind m.block) →
      Reach e got slot (p.vote e' rank m version).1
  | prune {p : Pool} (root : UInt64) : Reach e got slot p → Reach e got slot (p.prune root)
  | certificate {p : Pool} (schedule : EpochSchedule.Schedule) (epochs : Array Epoch) (m : Votes.Message)
      (version : UInt64) : Reach e got slot p → Reach e got slot (p.certificate schedule epochs m version).1

theorem reach_inv {e : Epoch} {got : Nat → UInt8 → ByteArray → Prop} {slot : UInt64} {p : Pool}
    (h : Reach e got slot p) : Inv e got slot p := by
  induction h with
  | empty => exact inv_empty e got slot
  | vote e' rank m version _ he hg ih => exact vote_keeps ih e' rank m version he hg
  | prune root _ ih => exact inv_prune ih root
  | certificate schedule epochs m version _ ih => exact inv_certificate ih schedule epochs m version

theorem mem_entries {slot : UInt64} {ts : List Tally} {x : Heard} :
    x ∈ entries slot ts ↔ ∃ t ∈ ts, t.slot = slot ∧ x ∈ t.heard.toList := by
  unfold entries
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨t, ht, hx⟩
    by_cases hs : t.slot = slot
    · rw [if_pos hs] at hx; exact ⟨t, ht, hs, hx⟩
    · rw [if_neg hs] at hx; exact absurd hx List.not_mem_nil
  · rintro ⟨t, ht, hs, hx⟩
    exact ⟨t, ht, by rw [if_pos hs]; exact hx⟩

theorem eq_of_nodup_map {α β : Type} (f : α → β) : ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l →
    f a = f b → a = b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | c :: l, h, a, b, ha, hb, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with ha2 | ha2 <;> rcases List.mem_cons.mp hb with hb2 | hb2
    · rw [ha2, hb2]
    · subst ha2; exact absurd (List.mem_map.mpr ⟨b, hb2, e.symm⟩) h.1
    · subst hb2; exact absurd (List.mem_map.mpr ⟨a, ha2, e⟩) h.1
    · exact eq_of_nodup_map f h.2 ha2 hb2 e

section
open Alpenglow.Safety
variable {N : Type} (X : Net N ByteArray)

theorem stake_le_sum (S : N → Bool) {n : N} (hS : S n = true) : ∀ {l : List N}, n ∈ l → X.stake n ≤ X.sum S l
  | [], h => absurd h List.not_mem_nil
  | c :: l, h => by
    simp only [Net.sum]
    rcases List.mem_cons.mp h with rfl | h
    · rw [if_pos hS]; exact Nat.le_add_right _ _
    · exact Nat.le_trans (stake_le_sum S hS h) (Nat.le_add_left _ _)

/-- The votes the Pool counts in `slot`, of the epoch `e` whose rank `r` is node `nodeOf r`: node `n`'s vote of
kind `k` for block `b` is counted if a count of votes of that message in the slot counts `n`'s rank. -/
def cntOf (e : Epoch) (nodeOf : Nat → N) (p : Pool) (slot : UInt64) (n : N) (k : UInt8) (b : ByteArray) : Prop :=
  ∃ x ∈ entries slot p.tallies.toList, x.kind = k ∧ x.block = b ∧ ∃ r < e.members.size, nodeOf r = n ∧ ones x r

attribute [local instance] Classical.propDecidable in
/-- **The Pool counts as `Counts` says.** Of any Pool made from the empty Pool by `Pool.vote`, `Pool.prune` and
`Pool.certificate` (`Reach`), where each vote of `slot` is checked against the slot's epoch `e`, whose ranks are
distinct nodes of the network (`nodeOf`), each with no more stake in `e` than it has in the network: the votes
it counts (`cntOf`) are as `Counts` says, and each counted vote to notarize or to skip is one that `got` says its
rank sent. -/
theorem pool_counts {e : Epoch} {got : Nat → UInt8 → ByteArray → Prop} {slot : UInt64} {p : Pool}
    (h : Reach e got slot p) (nodeOf : Nat → N)
    (hinj : ∀ r r', r < e.members.size → r' < e.members.size → nodeOf r = nodeOf r' → r = r')
    (hmem : ∀ r < e.members.size, nodeOf r ∈ X.nodes)
    (hstake : ∀ r (hr : r < e.members.size), (e.members[r]'hr).stake.toNat ≤ X.stake (nodeOf r)) :
    Counts X p slot (cntOf e nodeOf p slot) ∧
      ∀ n k b, (k = 1 ∨ k = 3) → cntOf e nodeOf p slot n k b → ∃ r < e.members.size, nodeOf r = n ∧ got r k b := by
  have hI := reach_inv h
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · -- no two counts of the slot are of the same message
    unfold entries
    rw [List.pairwise_flatMap]
    refine ⟨fun t ht => ?_, ?_⟩
    · by_cases hs : t.slot = slot
      · rw [if_pos hs]
        have hk := (hI.tally t ht hs).keys
        rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hk
        exact hk.imp (fun ne _ _ => ne)
      · rw [if_neg hs]; exact List.Pairwise.nil
    · have hp := hI.slots
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hp
      refine hp.imp (fun {a b} ne x hx y hy => ?_)
      by_cases ha : a.slot = slot
      · by_cases hb : b.slot = slot
        · exact absurd (ha.trans hb.symm) ne
        · rw [if_neg hb] at hy; exact absurd hy List.not_mem_nil
      · rw [if_neg ha] at hx; exact absurd hx List.not_mem_nil
  · -- each count at most the stake of the nodes it counts
    intro x hx k
    obtain ⟨t, ht, hs, hxt⟩ := mem_entries.mp hx
    have g := (hI.tally t ht hs).good x hxt k
    obtain ⟨S, hS, hm⟩ := union_st X x.sigs.toList (fun v => stakeN e v.1)
      (fun v n => v.1 < e.members.size ∧ n = nodeOf v.1 ∧ v ∈ x.sigs.toList)
      (fun v hv => by
        by_cases hr : v.1 < e.members.size
        · refine ⟨fun n => decide (n = nodeOf v.1), ?_, fun n _ hn => ⟨hr, by simpa using hn, hv⟩⟩
          have : stakeN e v.1 = (e.members[v.1]'hr).stake.toNat := by unfold stakeN; rw [dif_pos hr]
          rw [this]
          exact Nat.le_trans (hstake v.1 hr) (stake_le_sum X _ (by simp) (hmem v.1 hr))
        · refine ⟨fun _ => false, ?_, fun n _ hn => absurd hn (by simp)⟩
          have : stakeN e v.1 = 0 := by unfold stakeN; rw [dif_neg hr]
          rw [this]; exact Nat.zero_le _)
      (by
        have hp := g.nodup
        rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hp
        exact hp.imp (fun {a b} ne n _ ⟨ha, ea, _⟩ ⟨hb, eb, _⟩ => ne (hinj _ _ ha hb (ea.symm.trans eb))))
    refine ⟨S, Nat.le_trans g.stake hS, fun n hn hSn => ?_⟩
    obtain ⟨v, _, hr, ev, hv⟩ := hm n hn hSn
    exact ⟨x, hx, rfl, rfl, v.1, hr, ev.symm, g.sig1 v hv⟩
  · -- of each node at most one vote to notarize or to skip
    intro n _ k b k' b' hk hk' ⟨x, hx, xk, xb, r, hr, er, ox⟩ ⟨y, hy, yk, yb, r', hr', er', oy⟩
    obtain ⟨t, ht, hs, hxt⟩ := mem_entries.mp hx
    obtain ⟨t', ht', hs', hyt⟩ := mem_entries.mp hy
    have tt : t = t' := eq_of_nodup_map Tally.slot hI.slots ht ht' (hs.trans hs'.symm)
    subst tt
    have rr : r = r' := hinj r r' hr hr' (er.trans er'.symm)
    subst rr
    have := (hI.tally t ht hs).one x hxt y hyt (by unfold k13; rw [xk]; exact hk) (by unfold k13; rw [yk]; exact hk') r ox oy
    rw [← xk, ← yk, ← xb, ← yb]
    exact ⟨key_kind this, key_block this⟩
  · -- what is counted was sent
    intro n k b hk ⟨x, hx, xk, xb, r, hr, er, ox⟩
    obtain ⟨t, ht, hs, hxt⟩ := mem_entries.mp hx
    have := (hI.tally t ht hs).got x hxt (by unfold k13; rw [xk]; exact hk) r ox
    rw [xk, xb] at this
    exact ⟨r, hr, er, this⟩

end

end Keeps
end VoteService
