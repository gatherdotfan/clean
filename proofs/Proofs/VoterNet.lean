import Proofs.VoterLive
import Proofs.VoterSafety
import Proofs.AlpenglowProgress

/-!
# A network of nodes running `Voter`, in the liveness model's terms

`Proofs.AlpenglowProgress` proves that a network keeps going, for nodes that act on their Pool as
`LHonest` says. Here each correct node runs `Voter` on an endless run (`Proofs.VoterLive`), and the
model's `Live` is read off the runs:

- a node holds a certificate from the time it is told it;
- it sets the timeout of a slot above the start block when a deadline for that slot is among its timers;
- its votes are its acts, each from the time it is among them.

What a node's Pool holds of the other nodes' votes (`obs`) is the vote service's, not the rules': it is
given. The times: boundary `i` of a node's run (after its first `i` events) is at time `τ i`.
-/

namespace Voter.Stream

open Voter Alpenglow Alpenglow.Safety

/-- A certificate the rules were told by `sn`, in the model's terms. -/
def holds (sn : Seen) : Cert ByteArray → Prop
  | .notar s h => ∃ x, (9, x, h) ∈ sn.certs ∧ x.toNat = s
  | .nf s h => ∃ x, (10, x, h) ∈ sn.certs ∧ x.toNat = s
  | .fast s h => ∃ x, (8, x, h) ∈ sn.certs ∧ x.toNat = s
  | .final s => ∃ x id, (7, x, id) ∈ sn.certs ∧ x.toNat = s
  | .skip s => ∃ x id, (11, x, id) ∈ sn.certs ∧ x.toNat = s

/-- A node's votes: each act read as a vote, from the time it is among the acts. -/
def votesOf (R : Run) (τ : Nat → Nat) : VoteSet ByteArray :=
  ⟨fun p => ∃ i a, a ∈ (R.st i).acts.toList ∧ Paper.ofAct a = some p.1 ∧ τ i ≤ p.2⟩

variable {N : Type}

/-- The model's `Live`, read off each node's run `R n` and times `τ n`; `obs` is the vote service's. -/
def liveOf (X : Net N ByteArray) (R : N → Run) (τ : N → Nat → Nat) (obs : N → Nat → N → Vote ByteArray → Prop) :
    Live X where
  obs := obs
  held n t c := ∃ i, τ n i ≤ t ∧ holds ((R n).sn i) c
  timeout n k t := ∃ i tm, τ n i ≤ t ∧ tm ∈ ((R n).st i).timers.toList ∧ tm.slot.toNat = k ∧ (R n).r0.slot < tm.slot

/-! ## What the environment does -/

/-- The clock: every deadline among the timers is passed by a later tick. -/
def Run.Clock (R : Run) : Prop :=
  ∀ i tm, tm ∈ (R.st i).timers.toList → ∃ j now, i ≤ j ∧ R.ev j = .tick now ∧ tm.at_ ≤ now

/-- A block id named by a certificate for a block belongs to the certificate's slot. -/
def Slots (X : Net N ByteArray) (R : Run) : Prop :=
  ∀ i k x id, (k, x, id) ∈ (R.sn i).certs → (k = 8 ∨ k = 9 ∨ k = 10) → X.slotOf id = x.toNat

section
variable {X : Net N ByteArray} {R : N → Run} {τ : N → Nat → Nat} {obs : N → Nat → N → Vote ByteArray → Prop}

theorem Run.sn_mono (R : Run) {i j : Nat} (h : i ≤ j) : ∀ c ∈ (R.sn i).certs, c ∈ (R.sn j).certs := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact fun _ hc => hc
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with e | e
    · rw [e]; exact fun _ hc => hc
    · intro c hc
      have := ih (by omega) c hc
      simp only [Run.sn, Run.pre_succ, seenOf, List.foldl_append, List.foldl_cons, List.foldl_nil] at this ⊢
      cases e : R.ev j <;> simp only [Seen.add] <;> first | exact List.mem_cons_of_mem _ this | exact this

/-- A final block the rules were told of is one the model's Pool holds final. -/
theorem fin_of {n : N} (hs : Slots X (R n)) {i : Nat} {b : Block} (hb : isFinal ((R n).sn i) b) :
    (liveOf X R τ obs).FinH n (τ n i) b.id ∧ X.slotOf b.id = b.slot.toNat := by
  have e : X.slotOf b.id = b.slot.toNat := by
    rcases hb with h | ⟨_, h⟩
    · exact hs i 8 _ _ h (Or.inl rfl)
    · exact hs i 9 _ _ h (Or.inr (Or.inl rfl))
  refine ⟨?_, e⟩
  rcases hb with h | ⟨⟨id, h7⟩, h9⟩
  · exact Or.inl ⟨i, Nat.le_refl _, b.slot, by rw [e]; exact ⟨h, rfl⟩⟩
  · exact Or.inr ⟨⟨i, Nat.le_refl _, b.slot, id, by rw [e]; exact ⟨h7, rfl⟩⟩,
      ⟨i, Nat.le_refl _, b.slot, by rw [e]; exact ⟨h9, rfl⟩⟩⟩

/-- **The timeout rule, in the model's terms** (`LHonest.tvote`). -/
theorem voter_tvote {n : N} (hids : (R n).Ids) (hclk : (R n).Clock) (hs : Slots X (R n))
    (hv : X.votes n = votesOf (R n) (τ n)) (s t : Nat) (ht : (liveOf X R τ obs).timeout n s t) :
    (∃ x u, (x, u) ∈ X.votes n ∧ x.initial = true ∧ x.slot = s) ∨
      ∃ b t', s < X.slotOf b ∧ (liveOf X R τ obs).FinH n t' b := by
  obtain ⟨i, tm, _, hm, hk, hg⟩ := ht
  obtain ⟨j, now, hij, hev, hdue⟩ := hclk i tm hm
  rcases timer_voted hids hm hij hev hdue hg with ⟨a, ha, hsl, hkd⟩ | ⟨b, hb, hlt⟩
  · -- a vote in the slot
    have ho : ∃ x, Paper.ofAct a = some x := by
      unfold Paper.ofAct; rcases hkd with k | k <;> simp [k]
    obtain ⟨x, hx⟩ := ho
    obtain ⟨e1, e2, _⟩ := Paper.ofAct_eq hx
    refine Or.inl ⟨x, τ n (j + 1), ?_, e2.mpr hkd, by rw [e1, hsl, hk]⟩
    rw [hv]; exact ⟨j + 1, a, ha, hx, Nat.le_refl _⟩
  · -- a block final in a later slot
    obtain ⟨hf, e⟩ := fin_of (τ := τ) (obs := obs) hs hb
    refine Or.inr ⟨b.id, _, ?_, hf⟩
    rw [e, ← hk]; exact hlt
end

end Voter.Stream
