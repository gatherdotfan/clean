import Proofs.VoterRefines
import Proofs.AlpenglowSafety
import Solana.VoteService

/-!
# What the vote service's stake reports say of its Pool

`RunVote`'s `Side.weighed` tells `Voter` the stake voted in a slot, after each vote to notarize or to skip
that the Pool counts: `Pool.weights` of the slot, with the epoch's total stake (`Voter.State.weigh`). Here,
of `Pool.weights`'s code: what it reports is read off the Pool's tallies of the slot (`weights_char`), and if
the Pool counts as `Counts` says, the report is true of the votes counted (`weights_skip`, `weights_notar`):

* `SafeToSkip` (`skipStake`): for every block `h0`, nodes holding two fifths of the stake had a vote to skip
  the slot, or to notarize a block other than `h0`, counted;
* `SafeToNotar` (`notarStake`) for `h`: nodes holding two fifths had a vote for `h` counted; or three fifths
  one for `h` or to skip, and one fifth one for `h`.

`Counts` is what the Pool must be for that, an interface over `Pool.vote`'s bookkeeping, taken as given here:
in the slot's tallies, each count of votes to notarize a block or to skip (`Heard`) is of one message (no two
for the same kind and block), at most the stake of a set of nodes whose vote of that message the Pool counted,
and the Pool counts at most one vote to notarize or to skip of each node in the slot (`Tally.admits`).
-/

namespace VoteService

open Voter Alpenglow.Safety

/-! ## `Pool.weights`, read off the tallies -/

abbrev W := Array (ByteArray × UInt64) × UInt64

def wIn (x : Heard) (a : W) : Id (ForInStep W) :=
  if (x.kind == 1) = true then pure (.yield (a.1.push (x.block, x.stake), a.2))
  else if (x.kind == 3) = true then pure (.yield (a.1, x.stake)) else pure (.yield (a.1, a.2))

def wOut (slot : UInt64) (t : Tally) (a : W) : Id (ForInStep W) :=
  if (t.slot == slot) = true then do
    let r ← forIn t.heard (a.1, a.2) wIn
    pure (.yield (r.1, r.2))
  else pure (.yield (a.1, a.2))

theorem weights_eq (p : Pool) (slot : UInt64) :
    p.weights slot = forIn (m := Id) p.tallies ((Array.emptyWithCapacity 2 : Array (ByteArray × UInt64)), (0 : UInt64))
      (wOut slot) := rfl

/-- The votes heard in the tallies of `slot`, by message. -/
def entries (slot : UInt64) (ts : List Tally) : List Heard :=
  ts.flatMap (fun t => if t.slot = slot then t.heard.toList else [])

def notarOf (x : Heard) : ByteArray × UInt64 := (x.block, x.stake)

theorem wIn_run (l : List Heard) (a : W) :
    (forIn (m := Id) l a wIn).1.toList = a.1.toList ++ (l.filter (fun x => x.kind == 1)).map notarOf ∧
    ((forIn (m := Id) l a wIn).2 = a.2 ∨ ∃ x ∈ l, x.kind = 3 ∧ (forIn (m := Id) l a wIn).2 = x.stake) := by
  induction l generalizing a with
  | nil => exact ⟨by simp; rfl, Or.inl rfl⟩
  | cons x rest ih =>
    by_cases h1 : x.kind = 1
    · have e : forIn (m := Id) (x :: rest) a wIn = forIn (m := Id) rest (a.1.push (x.block, x.stake), a.2) wIn := by
        rw [List.forIn_cons]; simp [wIn, h1]
      rw [e]
      obtain ⟨i1, i2⟩ := ih (a.1.push (x.block, x.stake), a.2)
      refine ⟨by rw [i1]; simp [h1, notarOf], ?_⟩
      rcases i2 with h | ⟨y, hy, k3, hs⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, k3, hs⟩
    · by_cases h3 : x.kind = 3
      · have e : forIn (m := Id) (x :: rest) a wIn = forIn (m := Id) rest (a.1, x.stake) wIn := by
          rw [List.forIn_cons]; simp [wIn, h3]
        rw [e]
        obtain ⟨i1, i2⟩ := ih (a.1, x.stake)
        refine ⟨by rw [i1]; simp [h1], ?_⟩
        rcases i2 with h | ⟨y, hy, k3, hs⟩
        · exact Or.inr ⟨x, List.mem_cons_self .., h3, h⟩
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, k3, hs⟩
      · have e : forIn (m := Id) (x :: rest) a wIn = forIn (m := Id) rest (a.1, a.2) wIn := by
          rw [List.forIn_cons]; simp [wIn, h1, h3]
        rw [e]
        obtain ⟨i1, i2⟩ := ih (a.1, a.2)
        refine ⟨by rw [i1]; simp [h1], ?_⟩
        rcases i2 with h | ⟨y, hy, k3, hs⟩
        · exact Or.inl h
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, k3, hs⟩

theorem wOut_run (slot : UInt64) (ts : List Tally) (a : W) :
    (forIn (m := Id) ts a (wOut slot)).1.toList = a.1.toList ++ ((entries slot ts).filter (fun x => x.kind == 1)).map notarOf ∧
    ((forIn (m := Id) ts a (wOut slot)).2 = a.2 ∨
      ∃ x ∈ entries slot ts, x.kind = 3 ∧ (forIn (m := Id) ts a (wOut slot)).2 = x.stake) := by
  induction ts generalizing a with
  | nil => exact ⟨by simp [entries]; rfl, Or.inl rfl⟩
  | cons t rest ih =>
    by_cases hs : t.slot = slot
    · have hi := wIn_run t.heard.toList (a.1, a.2)
      rw [Array.forIn_toList] at hi
      have e : forIn (m := Id) (t :: rest) a (wOut slot) =
          forIn (m := Id) rest ((forIn (m := Id) t.heard (a.1, a.2) wIn).1, (forIn (m := Id) t.heard (a.1, a.2) wIn).2) (wOut slot) := by
        rw [List.forIn_cons]; simp only [wOut, hs, beq_self_eq_true, ite_true]; rfl
      rw [e]
      generalize forIn (m := Id) t.heard (a.1, a.2) wIn = r at hi ⊢
      obtain ⟨i1, i2⟩ := ih (r.1, r.2)
      refine ⟨by rw [i1]; simp only [hi.1]; simp [entries, hs], ?_⟩
      rcases i2 with h | ⟨y, hy, k3, hy2⟩
      · rcases hi.2 with h' | ⟨y, hy, k3, hy2⟩
        · exact Or.inl (h.trans h')
        · exact Or.inr ⟨y, by simp [entries, hs, hy], k3, h.trans hy2⟩
      · exact Or.inr ⟨y, by simp only [entries, List.flatMap_cons, List.mem_append] at hy ⊢; exact Or.inr hy, k3, hy2⟩
    · have e : forIn (m := Id) (t :: rest) a (wOut slot) = forIn (m := Id) rest (a.1, a.2) (wOut slot) := by
        rw [List.forIn_cons]; simp [wOut, hs]
      rw [e]
      obtain ⟨i1, i2⟩ := ih (a.1, a.2)
      refine ⟨by rw [i1]; simp [entries, hs], ?_⟩
      rcases i2 with h | ⟨y, hy, k3, hy2⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, by simp only [entries, List.flatMap_cons, List.mem_append] at hy ⊢; exact Or.inr hy, k3, hy2⟩

/-- **What `Pool.weights` reports**, of the Pool's tallies of `slot`: for each count of votes to notarize a
block, the block and its stake, in order; and to skip, the stake of a count of votes to skip, or none. -/
theorem weights_char (p : Pool) (slot : UInt64) :
    (p.weights slot).1.toList = ((entries slot p.tallies.toList).filter (fun x => x.kind == 1)).map notarOf ∧
    ((p.weights slot).2 = 0 ∨ ∃ x ∈ entries slot p.tallies.toList, x.kind = 3 ∧ (p.weights slot).2 = x.stake) := by
  rw [weights_eq, ← Array.forIn_toList]
  have := wOut_run slot p.tallies.toList ((Array.emptyWithCapacity 2 : Array (ByteArray × UInt64)), (0 : UInt64))
  simpa using this

/-! ## How the Pool counts -/

section
variable {N : Type} (X : Net N ByteArray)

/-- **How the Pool counts** the votes of `slot`, as `Pool.vote` keeps them (taken as given here): `cnt m k b`,
that the Pool counted node `m`'s vote of kind `k` (1 to notarize, 3 to skip) for block `b`. No two counts of
the slot are of the same message; each is at most the stake of nodes whose vote of its message was counted;
and of each node at most one vote to notarize or to skip is counted in the slot. -/
structure Counts (p : Pool) (slot : UInt64) (cnt : N → UInt8 → ByteArray → Prop) : Prop where
  keys : (entries slot p.tallies.toList).Pairwise
    (fun x y => (x.kind = 1 ∨ x.kind = 3) → (y.kind = 1 ∨ y.kind = 3) → (x.kind, x.block) ≠ (y.kind, y.block))
  stake : ∀ x ∈ entries slot p.tallies.toList, (x.kind = 1 ∨ x.kind = 3) →
    ∃ S : N → Bool, x.stake.toNat ≤ X.st S ∧ ∀ m ∈ X.nodes, S m = true → cnt m x.kind x.block
  one : ∀ m ∈ X.nodes, ∀ k b k' b', (k = 1 ∨ k = 3) → (k' = 1 ∨ k' = 3) → cnt m k b → cnt m k' b' → k = k' ∧ b = b'

theorem sum_none (S : N → Bool) : ∀ l : List N, (∀ m ∈ l, S m = false) → X.sum S l = 0
  | [] => fun _ => rfl
  | m :: l => fun h => by
    simp only [Net.sum, h m (List.mem_cons_self ..)]
    simpa using sum_none S l (fun m' hm => h m' (List.mem_cons_of_mem _ hm))

/-- Stake of sets apart adds up. -/
theorem union_st {α : Type} (L : List α) (val : α → Nat) (P : α → N → Prop)
    (hS : ∀ a ∈ L, ∃ S : N → Bool, val a ≤ X.st S ∧ ∀ m ∈ X.nodes, S m = true → P a m)
    (hd : L.Pairwise (fun a b => ∀ m ∈ X.nodes, P a m → P b m → False)) :
    ∃ S : N → Bool, (L.map val).sum ≤ X.st S ∧ ∀ m ∈ X.nodes, S m = true → ∃ a ∈ L, P a m := by
  induction L with
  | nil => exact ⟨fun _ => false, Nat.zero_le _, fun _ _ h => absurd h (by simp)⟩
  | cons a L ih =>
    obtain ⟨hda, hdL⟩ := List.pairwise_cons.mp hd
    obtain ⟨Sa, ha, pa⟩ := hS a (List.mem_cons_self ..)
    obtain ⟨SL, hL, pL⟩ := ih (fun b hb => hS b (List.mem_cons_of_mem _ hb)) hdL
    refine ⟨fun m => Sa m || SL m, ?_, ?_⟩
    · have e := X.sum_or_and Sa SL X.nodes
      have z : X.sum (fun n => Sa n && SL n) X.nodes = 0 := by
        apply sum_none
        intro m hm
        cases h1 : Sa m <;> cases h2 : SL m <;> simp
        obtain ⟨b, hb, pb⟩ := pL m hm h2
        exact hda b hb m hm (pa m hm h1) pb
      simp only [List.map_cons, List.sum_cons]
      unfold Net.st at ha hL ⊢
      omega
    · intro m hm h
      cases h1 : Sa m
      · simp only [h1, Bool.false_or] at h
        obtain ⟨b, hb, pb⟩ := pL m hm h
        exact ⟨b, List.mem_cons_of_mem _ hb, pb⟩
      · exact ⟨a, List.mem_cons_self .., pa m hm h1⟩

end

theorem le_sum_of_mem {α : Type} (f : α → Nat) : ∀ {L : List α} {x : α}, x ∈ L → f x ≤ (L.map f).sum
  | _ :: _, _, .head _ => by simp
  | _ :: _, _, .tail _ h => by simp only [List.map_cons, List.sum_cons]; have := le_sum_of_mem f h; omega

theorem sum_le_sum {α : Type} (f g : α → Nat) (h : ∀ x, f x ≤ g x) : ∀ L : List α, (L.map f).sum ≤ (L.map g).sum
  | [] => Nat.le_refl _
  | x :: L => by simp only [List.map_cons, List.sum_cons]; have := sum_le_sum f g h L; have := h x; omega

theorem sum_filter_or {α : Type} (f : α → Nat) (a b : α → Bool) (hd : ∀ x, a x = true → b x = true → False) :
    ∀ L : List α, ((L.filter a).map f).sum + ((L.filter b).map f).sum = ((L.filter (fun x => a x || b x)).map f).sum
  | [] => rfl
  | x :: L => by
    have ih := sum_filter_or f a b hd L
    cases ha : a x <;> cases hb : b x
    · simp [List.filter_cons, ha, hb, ih]
    · simp [List.filter_cons, ha, hb]; omega
    · simp [List.filter_cons, ha, hb]; omega
    · exact absurd (hd x ha hb) id

theorem foldl_max_ge (L : List Nat) (m : Nat) : m ≤ L.foldl max m := by
  induction L generalizing m with
  | nil => exact Nat.le_refl _
  | cons x L ih => exact Nat.le_trans (Nat.le_max_left m x) (ih _)

theorem foldl_max_mono (L : List Nat) {m m' : Nat} (h : m ≤ m') : L.foldl max m ≤ L.foldl max m' := by
  induction L generalizing m m' with
  | nil => exact h
  | cons x L ih => exact ih (by simp only [Nat.max_def]; split <;> split <;> omega)

attribute [local instance] Classical.propDecidable in
/-- Leaving out the most of the counts, or that of one block: of counts of distinct blocks, what the others
add up to is at least the whole less the most. -/
theorem sum_but_max (c : Heard → Nat) (h0 : ByteArray) (L : List Heard) :
    L.Pairwise (fun x y => (x.kind = 1 ∨ x.kind = 3) → (y.kind = 1 ∨ y.kind = 3) → (x.kind, x.block) ≠ (y.kind, y.block)) →
    ∀ m, ((L.filter (fun x => x.kind == 1)).map c).sum ≤
      ((L.filter (fun x => x.kind == 1 && decide (x.block ≠ h0))).map c).sum +
        ((L.filter (fun x => x.kind == 1)).map c).foldl max m := by
  induction L with
  | nil => intro _ _; exact Nat.zero_le _
  | cons x L ih =>
    intro hp m
    obtain ⟨hx, hL⟩ := List.pairwise_cons.mp hp
    by_cases k1 : x.kind = 1
    · have e1 : (x :: L).filter (fun x => x.kind == 1) = x :: L.filter (fun x => x.kind == 1) := by
        simp [List.filter_cons, k1]
      rw [e1]
      by_cases hb : x.block = h0
      · have same : L.filter (fun x => x.kind == 1 && decide (x.block ≠ h0)) = L.filter (fun x => x.kind == 1) := by
          apply List.filter_congr
          intro y hy
          by_cases ky : y.kind = 1
          · have := hx y hy (Or.inl k1) (Or.inl ky)
            have hne : y.block ≠ h0 := fun e => this (by rw [k1, ky, hb, e])
            simp [ky, hne]
          · simp [ky]
        have e2 : (x :: L).filter (fun x => x.kind == 1 && decide (x.block ≠ h0)) =
            L.filter (fun x => x.kind == 1 && decide (x.block ≠ h0)) := by
          simp [List.filter_cons, hb]
        rw [e2, same]
        simp only [List.map_cons, List.sum_cons, List.foldl_cons]
        have := foldl_max_ge ((L.filter (fun x => x.kind == 1)).map c) (max m (c x))
        have := Nat.le_max_right m (c x)
        omega
      · have e2 : (x :: L).filter (fun x => x.kind == 1 && decide (x.block ≠ h0)) =
            x :: L.filter (fun x => x.kind == 1 && decide (x.block ≠ h0)) := by
          simp [List.filter_cons, k1, hb]
        rw [e2]
        simp only [List.map_cons, List.sum_cons, List.foldl_cons]
        have := ih hL m
        have := foldl_max_mono ((L.filter (fun x => x.kind == 1)).map c) (Nat.le_max_left m (c x))
        omega
    · have e1 : (x :: L).filter (fun x => x.kind == 1) = L.filter (fun x => x.kind == 1) := by
        simp [List.filter_cons, k1]
      have e2 : (x :: L).filter (fun x => x.kind == 1 && decide (x.block ≠ h0)) =
          L.filter (fun x => x.kind == 1 && decide (x.block ≠ h0)) := by
        simp [List.filter_cons, k1]
      rw [e1, e2]
      exact ih hL m

/-! ## The reports are true of the counted votes -/

section
variable {N : Type} {X : Net N ByteArray} {p : Pool} {slot : UInt64} {cnt : N → UInt8 → ByteArray → Prop}

theorem pick_st (hc : Counts X p slot cnt) (pick : Heard → Bool) (hp : ∀ y, pick y = true → y.kind = 1 ∨ y.kind = 3) :
    ∃ S : N → Bool, (((entries slot p.tallies.toList).filter pick).map (fun y => y.stake.toNat)).sum ≤ X.st S ∧
      ∀ m ∈ X.nodes, S m = true → ∃ y ∈ entries slot p.tallies.toList, pick y = true ∧ cnt m y.kind y.block := by
  obtain ⟨S, hS, hm⟩ := union_st X ((entries slot p.tallies.toList).filter pick) (fun y => y.stake.toNat)
    (fun y m => cnt m y.kind y.block)
    (fun y hy => by
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hy
      exact hc.stake y h1 (hp y h2))
    (by
      rw [List.pairwise_filter]
      refine List.Pairwise.imp (fun {x y} hk => ?_) hc.keys
      intro px py m hm cx cy
      have kx := hp x px
      have ky := hp y py
      obtain ⟨e1, e2⟩ := hc.one m hm _ _ _ _ kx ky cx cy
      exact hk kx ky (by rw [e1, e2]))
  exact ⟨S, hS, fun m hm' h => by
    obtain ⟨y, hy, c⟩ := hm m hm' h
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hy
    exact ⟨y, h1, h2, c⟩⟩

theorem skip_le (hc : Counts X p slot cnt) :
    (p.weights slot).2.toNat ≤ (((entries slot p.tallies.toList).filter (fun y => y.kind == 3)).map (fun y => y.stake.toNat)).sum := by
  rcases (weights_char p slot).2 with h | ⟨z, hz, k3, e⟩
  · rw [h]; exact Nat.zero_le _
  · rw [e]; exact le_sum_of_mem (fun y : Heard => y.stake.toNat) (List.mem_filter.mpr ⟨hz, by simp [k3]⟩)

attribute [local instance] Classical.propDecidable in
/-- **`SafeToSkip` is true of the Pool.** If the report of `slot` shows the stake to skip it (`skipStake`), then
for any block `h0`, nodes with two fifths of the stake had a vote to skip the slot or to notarize another block
than `h0` counted. -/
theorem weights_skip (hc : Counts X p slot cnt) {total : UInt64} (htot : X.total ≤ total.toNat)
    (hs : skipStake ⟨slot, (p.weights slot).1.toList, (p.weights slot).2, total⟩) (h0 : ByteArray) :
    ∃ S : N → Bool, 2 * X.total ≤ 5 * X.st S ∧
      ∀ m ∈ X.nodes, S m = true → (∃ b, cnt m 3 b) ∨ ∃ b, b ≠ h0 ∧ cnt m 1 b := by
  have hd : ∀ y : Heard, (y.kind == 3) = true → (y.kind == 1 && decide (y.block ≠ h0)) = true → False := by
    intro y a b; simp at a b; rw [a] at b; exact absurd b.1 (by decide)
  obtain ⟨S, hS, hm⟩ := pick_st hc (fun y => y.kind == 3 || (y.kind == 1 && decide (y.block ≠ h0))) (by
    intro y h; simp at h; rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h.1)
  refine ⟨S, ?_, fun m hm' h => ?_⟩
  · have split := sum_filter_or (fun y : Heard => y.stake.toNat) _ _ hd (entries slot p.tallies.toList)
    have sk := skip_le hc
    have bm := sum_but_max (fun x => capped x.stake total) h0 _ hc.keys 0
    have cap := sum_le_sum (fun x : Heard => capped x.stake total) (fun y => y.stake.toNat)
      (fun x => Nat.min_le_left _ _) ((entries slot p.tallies.toList).filter (fun x => x.kind == 1 && decide (x.block ≠ h0)))
    obtain ⟨_, hss⟩ := hs
    simp only [stakes, (weights_char p slot).1, List.map_map] at hss
    have e : (fun x : ByteArray × UInt64 => capped x.2 total) ∘ notarOf = fun x => capped x.stake total := rfl
    rw [e] at hss
    generalize ((List.filter (fun x => x.kind == 1) (entries slot p.tallies.toList)).map fun x => capped x.stake total) = cs at bm hss
    omega
  · obtain ⟨y, _, py, cy⟩ := hm m hm' h
    simp at py
    rcases py with k | ⟨k, hb⟩
    · exact Or.inl ⟨y.block, by rw [← k]; exact cy⟩
    · exact Or.inr ⟨y.block, hb, by rw [← k]; exact cy⟩

attribute [local instance] Classical.propDecidable in
/-- **`SafeToNotar` is true of the Pool.** If the report of `slot` shows the stake for block `h` (`notarStake`),
nodes with two fifths of the stake had a vote for `h` counted; or three fifths one for `h` or to skip, and one
fifth one for `h`. -/
theorem weights_notar (hc : Counts X p slot cnt) {total : UInt64} (htot : X.total ≤ total.toNat) (h : ByteArray)
    (hn : notarStake ⟨slot, (p.weights slot).1.toList, (p.weights slot).2, total⟩ h) :
    (∃ S : N → Bool, 2 * X.total ≤ 5 * X.st S ∧ ∀ m ∈ X.nodes, S m = true → cnt m 1 h) ∨
    ((∃ S : N → Bool, 3 * X.total ≤ 5 * X.st S ∧ ∀ m ∈ X.nodes, S m = true → cnt m 1 h ∨ ∃ b, cnt m 3 b) ∧
      ∃ S : N → Bool, 1 * X.total ≤ 5 * X.st S ∧ ∀ m ∈ X.nodes, S m = true → cnt m 1 h) := by
  obtain ⟨_, y, hy, hyh, he⟩ := hn
  rw [(weights_char p slot).1] at hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  obtain ⟨hxE, hx1⟩ := List.mem_filter.mp hx
  have k1 : x.kind = 1 := by simpa using hx1
  have hb : x.block = h := hyh
  obtain ⟨Sx, hSx, px⟩ := hc.stake x hxE (Or.inl k1)
  have px' : ∀ m ∈ X.nodes, Sx m = true → cnt m 1 h := fun m hm hs => by
    have := px m hm hs; rw [k1, hb] at this; exact this
  have hcap : capped x.stake total ≤ x.stake.toNat := Nat.min_le_left _ _
  unfold enough at he
  try simp only [notarOf] at he
  rcases he with he | ⟨he1, he2⟩
  · exact Or.inl ⟨Sx, by omega, px'⟩
  · refine Or.inr ⟨?_, ⟨Sx, by omega, px'⟩⟩
    have hd : ∀ y : Heard, (y.kind == 3) = true → (y.kind == 1 && decide (y.block = h)) = true → False := by
      intro y a b; simp at a b; rw [a] at b; exact absurd b.1 (by decide)
    obtain ⟨S, hS, hm⟩ := pick_st hc (fun y => y.kind == 3 || (y.kind == 1 && decide (y.block = h))) (by
      intro y h; simp at h; rcases h with h | h
      · exact Or.inr h
      · exact Or.inl h.1)
    have split := sum_filter_or (fun y : Heard => y.stake.toNat) _ _ hd (entries slot p.tallies.toList)
    have sk := skip_le hc
    have xin := le_sum_of_mem (fun y : Heard => y.stake.toNat)
      (List.mem_filter.mpr ⟨hxE, by simp [k1, hb]⟩ : x ∈ (entries slot p.tallies.toList).filter (fun y => y.kind == 1 && decide (y.block = h)))
    refine ⟨S, by omega, fun m hm' hs => ?_⟩
    obtain ⟨z, _, pz, cz⟩ := hm m hm' hs
    simp at pz
    rcases pz with k | ⟨k, hzb⟩
    · exact Or.inr ⟨z.block, by rw [← k]; exact cz⟩
    · exact Or.inl (by rw [← k, ← hzb]; exact cz)

end

end VoteService
