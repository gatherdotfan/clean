import Proofs.VoterNetReady
import Proofs.VoterNetWitness

/-!
# A network of nodes running `Voter` keeps going

`Proofs.AlpenglowProgress` proves that a network keeps going (`keeps_going`), for nodes that act on their
Pool as `LHonest` says. This file proves each of `LHonest`'s rules of `Voter`'s own code
(`voter_lcorrect`), on a network whose correct nodes run `Voter` on endless runs, read as the model's
`Live` (`liveOf`). So every correct node gets to every slot `Voter` can name (`voter_keeps_going`).

The theorem rests on what the network does (`Fair`, from the liveness model), and on what each correct
node's surroundings do (`Env`):
- its clock passes every deadline (`Run.Clock`);
- times move forward (`Mono`);
- the blocks and certificates it is told of are true (`Blocks`, `Slots`);
- a block that correct nodes voted for reaches it (`Arrives`);
- the vote service reports, in `Voter`'s terms, what its Pool holds (`RepSkip`, `RepNotar`).

`voter_hypotheses_hold` checks that all of it can hold at once, on a run of `Voter` itself
(`Proofs.VoterNetWitness`). There the validator gets to every slot.
-/

namespace Voter.Stream

open Voter Alpenglow Alpenglow.Safety

variable {N : Type}

/-- What a correct node's run, and what it is told, are like. -/
structure Env (X : Net N ByteArray) (R : N → Run) (τ : N → Nat → Nat)
    (obs : N → Nat → N → Vote ByteArray → Prop) (n : N) : Prop where
  ids : (R n).Ids
  clock : (R n).Clock
  mono : Mono (τ n)
  slots : Slots X (R n)
  blocks : Blocks X (R n)
  arrives : Arrives X R n
  repSkip : RepSkip X R τ obs n
  repNotar : RepNotar X R τ obs n
  /-- Its votes are its acts. -/
  votes : X.votes n = votesOf (R n) (τ n)
  /-- It starts from the network's genesis block, at slot 3 or later (windows of four from slot 4 on),
  and not at the last slot. -/
  gslot : X.slotOf X.genesis = (R n).r0.slot.toNat
  genesis : X.genesis = (R n).r0.id
  three : 3 ≤ (R n).r0.slot.toNat
  last : (R n).r0.slot.toNat < 18446744073709551615

section
variable {X : Net N ByteArray} {R : N → Run} {τ : N → Nat → Nat} {obs : N → Nat → N → Vote ByteArray → Prop}

/-- **Every correct node running `Voter` keeps to the rules** that keep a network going. -/
theorem voter_lcorrect (hA : X.A1) (hC : X.Correct) (hF : (liveOf X R τ obs).Fair)
    (hfirst : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1))
    (hE : ∀ n ∈ X.nodes, X.correct n = true → Env X R τ obs n) :
    (liveOf X R τ obs).LCorrect 18446744073709551615 := by
  intro n hn cn
  have e := hE n hn cn
  exact {
    tvote := voter_tvote e.ids e.clock e.slots e.votes
    sfire := voter_sfire e.ids e.mono e.slots e.votes e.gslot e.repSkip
    nfire := voter_nfire hA hC hF hn cn e.ids e.mono e.slots e.votes e.gslot e.genesis hfirst e.repNotar
      e.blocks e.arrives
    ready := voter_ready hA hC hF hn cn e.ids e.slots e.gslot e.genesis hfirst e.three
    final := voter_final hA hF hn cn e.ids e.slots e.arrives e.gslot hfirst e.three
    start := voter_start e.slots e.gslot hfirst e.three e.last
    readyOf := voter_readyOf hA hC hF hn cn e.ids e.slots e.gslot e.genesis hfirst e.three
    bound := voter_bound }

/-- **A network of `Voter`s keeps going.** Byzantine nodes hold less than a fifth of the stake, the correct
nodes' votes are `Honest`, the network is `Fair`, and every correct node runs `Voter` in surroundings as
`Env` says. Then every correct node gets to every slot `Voter` can name: it sets the timeout of a slot
from there on, or holds a block final from there on. -/
theorem voter_keeps_going (hA : X.A1) (hC : X.Correct) (hF : (liveOf X R τ obs).Fair)
    (hfirst : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1))
    (hE : ∀ n ∈ X.nodes, X.correct n = true → Env X R τ obs n) :
    ∀ K, K ≤ 18446744073709551615 → ∀ v ∈ X.nodes, X.correct v = true → (liveOf X R τ obs).Reach v K :=
  Live.keeps_going hA hC hF (voter_lcorrect hA hC hF hfirst hE)

end

/-! ## The hypotheses hold together -/

namespace Witness

theorem env : Env X (fun _ => run) (fun _ => τ) obs () where
  ids := ids
  clock := clock
  mono := mono
  slots := slots
  blocks := blocks
  arrives := arrives
  repSkip := repSkip
  repNotar := repNotar
  votes := rfl
  gslot := rfl
  genesis := rfl
  three := by decide
  last := by decide

/-- **`voter_keeps_going`'s hypotheses hold together**, of a network with a correct node running `Voter`. -/
theorem voter_hypotheses_hold : X.A1 ∧ X.Correct ∧ V.Fair ∧ (∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1)) ∧
    (∀ n ∈ X.nodes, X.correct n = true → Env X (fun _ => run) (fun _ => τ) obs n) ∧
    ∃ v ∈ X.nodes, X.correct v = true :=
  ⟨A1, correct, fair, fun _ => rfl, fun _ _ _ => env, (), List.mem_singleton_self _, rfl⟩

/-- So on that run, `Voter` gets to every slot it can name. -/
theorem voter_reaches : ∀ K, K ≤ 18446744073709551615 → V.Reach () K := fun K hK =>
  voter_keeps_going A1 correct fair (fun _ => rfl) (fun _ _ _ => env) K hK () (List.mem_singleton_self _) rfl

end Witness

end Voter.Stream
