import Proofs.AlpenglowTimed
import Proofs.VoterNetLive
import Proofs.VoterLiveFinal
import Proofs.VoterLiveNotar
import Proofs.VoterArms
import Proofs.VotePool

/-!
# `Voter` in the timed model: the rules of `THonest` its code keeps

`Proofs.AlpenglowTimed` proves Theorem 2 for nodes that act as `THonest` says. Here the timed model is read
off `Voter`'s runs (`tliveOf`, on top of `liveOf`): a node holds a block from the boundary after it was
given it, and it set the deadline of slot `k`, its window found ready at slot `k0`, from a boundary at which
that deadline is among its timers. The leaders, what they send and the blocks they make are given: they are
the block producer's, not `Voter`'s.

Proven of `Voter`'s code here:
* `arm` (`voter_arm`): a deadline is set only for a window found ready at its first slot (Definition 15),
  at the slot of a block final at the node, or just after the block the node started from. Agave's votor
  does the same: its kick-off `ParentReady` is for the slot after the root (`initial_parent_ready`), and a
  final block of a window with no `ParentReady` yet starts the window's timeouts from its own slot
  (`add_missing_parent_ready`). So the model's rule is this one, not one that allows only the window's
  first slot;
* `held` (`voter_held`): a vote to notarize is for a block the node was given;
* `chain` (`voter_chain`): a vote to notarize past a window's first slot follows, no later, the node's
  own vote for the block's parent in the slot before (`tryNotarize`'s guard);
* `enter` (`voter_enter`): a vote to notarize in a window's first slot is cast with a parent ready for it
  (Definition 15), or with a block final at or before the slot and the slots from it certified skipped
  (`tryNotarize`'s guard, `ReadyAt`);
* `nf` (`voter_nf`): a notar-fallback vote follows the node's own vote in the slot, not for that block;
* `final` (`voter_tryFinal`): holding a notarization certificate for the block it voted for, with no skip or
  fallback vote in the slot, it has voted to finalize the slot, or its root has passed the slot (`RootPast`,
  `root_past`). Every function keeps it (`FinI`, `final_fire` in `Proofs.VoterLiveFinal`);
* `skip` (`voter_skip`), under `TEnv`: each skip has a reason of its window by its time. A deadline passed
  (with `Fires`: the deadline was set the model's fire time before), or `SafeToSkip` or `SafeToNotar` (with
  `RepTrue`: the report weighed is true of the Pool then). A `SafeToNotar` that follows a skip in the slot
  takes that skip's reason instead (`skip_why`, by induction on the acts before).

* `notar` (`voter_notar`): holding a block whose parent is ready (a window's first slot, Definition 15) or
  voted for in the slot before (a later slot), it has voted in the slot by then, or its root has passed the
  slot. Every function keeps `NotI` (`Proofs.VoterLiveNotar`): past the root, a held block whose parent
  `tryNotarize` would accept has its slot voted in; `tryWaiting` goes through the records in order of slot,
  so a vote in one slot reaches the next slot's blocks in the same pass. A ready parent is among the slot's
  `ready` (`CloC`, now for that parent itself): it is the root's block or certified after the root, since a
  certified parent at or below the root but not its block would sit beside a final block, or before one in a
  slot certified skipped (`fin_nf`, `fin_skip`). A parent voted for is the record's vote in its slot (`Marks`;
  at the root's slot, by the node's single vote to notarize there).

`voter_thonest` puts them together: `THonest` holds of a correct node running `Voter`, given `one` and
`produce`. `voter_theorem2` is then Theorem 2 for a network of `Voter`s, by `theorem2_live`: that some correct
node finds a parent ready for the window comes from the layer-1 rules `Voter` keeps (`voter_lcorrect`, up to
the last slot `Voter` can name, so the window's first slot must be one).

Not proven here: `one` and `produce`, the leader's, not `Voter`'s.

What `TEnv` takes as given:
* `Time` (`TEnv.time`), the clock only: each event that tells a time tells the model's time at the boundary
  after it, the run starts at the model's time, times fit in `UInt64` with an hour and four slot times to
  spare, `Δt ≤ 400` ms and `Δb ≤` the slot time. `Fires` follows (`fires_of_time`), from `Voter`'s code: each
  deadline is set at an event's time, no earlier than `400 + (k - k0 + 1) · slotTime` after it, and never
  moved (`timer_origin`, `Proofs.VoterArms`).
* `PoolRep` (`TEnv.pool`): each stake report is `Pool.weights` of a Pool that counts as `VoteService.Counts`
  says, of a total no less than the network's stake, its counted votes in the node's Pool by then. `RepTrue`
  follows (`rep_true`), from `Pool.weights`'s code (`Proofs.VotePool`). Not proven: that `Pool.vote` keeps
  `Counts`, that `RunVote` reports as `Side.weighed` does, and that the epoch's validators are the network's.
-/

namespace Voter.Stream

open Voter Alpenglow Alpenglow.Safety Voter.Safety

variable {N : Type}

/-- The timed model read off the runs (see the module doc). -/
def tliveOf (X : Net N ByteArray) (R : N → Run) (τ : N → Nat → Nat) (obs : N → Nat → N → Vote ByteArray → Prop)
    (leader : Nat → N) (sent : Nat → Nat → ByteArray → Prop) (blk : Nat → ByteArray) : TLive X where
  toLive := liveOf X R τ obs
  block n k t h := ∃ j b p now, (R n).ev j = .block b p now ∧ b.id = h ∧ b.slot.toNat = k ∧ τ n (j + 1) ≤ t
  leader := leader
  sent := sent
  blk := blk
  armed n k0 k r := ∃ i tm, tm ∈ ((R n).st i).timers.toList ∧ tm.ready.toNat = k0 ∧ tm.slot.toNat = k ∧
    (R n).r0.slot < tm.slot ∧ τ n i ≤ r

/-! ## A run's acts and what it was given -/

theorem Run.pre_take (R : Run) {i j : Nat} (h : j ≤ i) : (R.pre i).take j = R.pre j := by
  simp only [Run.pre, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem Run.pre_length (R : Run) (i : Nat) : (R.pre i).length = i := by simp [Run.pre]

/-- A block the rules were told of came in an event before. -/
theorem Run.held_event (R : Run) : ∀ i {b p : Block}, (⟨b, p⟩ : Held) ∈ (R.sn i).held →
    ∃ j now, j < i ∧ R.ev j = .block b p now
  | 0, b, p, h => by simp [Run.sn, Run.pre, seenOf, Seen.none] at h
  | i + 1, b, p, h => by
    simp only [Run.sn, Run.pre_succ, seenOf, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    have back : (⟨b, p⟩ : Held) ∈ (R.sn i).held → ∃ j now, j < i + 1 ∧ R.ev j = .block b p now := fun h' => by
      obtain ⟨j, now, hj, hev⟩ := R.held_event i h'
      exact ⟨j, now, by omega, hev⟩
    cases e : R.ev i with
    | block b' p' now =>
      rw [e] at h
      simp only [Seen.add] at h
      rcases List.mem_cons.mp h with h | h
      · injection h with h1 h2
        subst h1; subst h2
        exact ⟨i, now, by omega, e⟩
      · exact back h
    | certificate _ _ _ _ => rw [e] at h; exact back h
    | weigh _ _ _ _ => rw [e] at h; exact back h
    | stall _ => rw [e] at h; exact back h
    | tick _ => rw [e] at h; exact back h

/-- Each act of a run met its guard (`VoteOk`) on what the rules were told by the event it was cast in,
given acts before it, all of them among the acts. -/
theorem Run.act_ok (R : Run) (hids : R.Ids) {i : Nat} {a : Act} (ha : a ∈ (R.st i).acts.toList) :
    ∃ i', i' ≤ i ∧ ∃ pre : List Act, (∀ x ∈ pre, x ∈ (R.st i).acts.toList) ∧
      ∃ c, VoteOk R.r0 (R.sn i') c pre a := by
  obtain ⟨L, hL, hT⟩ := Voter.Safety.timed R.r0 R.T R.now (R.pre i) (fun x hx => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; exact hids k)
  have ha' : a ∈ L.map Prod.fst := by rw [hL]; exact ha
  obtain ⟨⟨a', i'⟩, hm, e⟩ := List.mem_map.mp ha'
  simp only at e
  subst e
  have hle : i' ≤ i := by have := hT.le _ hm; simpa [R.pre_length] using this
  obtain ⟨pre, hp, c, hok⟩ := hT.get hm
  refine ⟨i', hle, pre.map Prod.fst, ?_, c, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have : y.1 ∈ L.map Prod.fst := List.mem_map.mpr ⟨y, (hp y hy).1, rfl⟩
    rw [hL] at this; exact this
  · rw [R.pre_take hle] at hok; exact hok

/-! ## Where each act was first cast -/

section
variable {R : Run}

theorem Run.step_acts (hids : R.Ids) (j : Nat) :
    ∃ l, (R.st (j + 1)).acts.toList = (R.st j).acts.toList ++ l ∧
      NewOk R.r0 (R.sn (j + 1)) ((R.ev j).ctx (R.st j)) (R.st j).acts.toList l := by
  have h := votes_refine R.r0 R.T R.now (R.pre j) (R.ev j) (fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; exact hids k
    · rw [List.mem_singleton.mp hx]; exact hids j)
  have e1 : R.sn (j + 1) = seenOf (R.pre j ++ [R.ev j]) := by rw [Run.sn, Run.pre_succ]
  rw [Run.st_succ, e1]
  exact h

/-- The acts only grow, by appending. -/
theorem Run.acts_prefix (hids : R.Ids) {i i' : Nat} (h : i ≤ i') :
    (R.st i).acts.toList <+: (R.st i').acts.toList := by
  induction i' with
  | zero =>
    have : i = 0 := by omega
    subst this; exact List.prefix_refl _
  | succ i' ih =>
    rcases Nat.eq_or_lt_of_le h with e | e
    · rw [e]; exact List.prefix_refl _
    · obtain ⟨l, el, _⟩ := Run.step_acts hids i'
      rw [el]; exact (ih (by omega)).trans (List.prefix_append _ _)

theorem newOk_get {r0 : Block} {sn : Seen} {c : Ctx} {base L : List Act} (h : NewOk r0 sn c base L) :
    ∀ l1 a l2, L = l1 ++ a :: l2 → VoteOk r0 sn c (base ++ l1) a := by
  induction h with
  | nil => intro l1 a l2 e; simp at e
  | push l a' _ hok ih =>
    intro l1 a l2 e
    rcases List.eq_nil_or_concat l2 with rfl | ⟨l2', z, rfl⟩
    · obtain ⟨e1, e2⟩ := List.append_inj' e rfl
      simp only [List.cons.injEq, and_true] at e2
      subst e1; subst e2; exact hok
    · have e' : l ++ [a'] = (l1 ++ a :: l2') ++ [z] := by rw [e]; simp
      exact ih l1 a l2' (List.append_inj' e' rfl).1

theorem first_split {α : Type} {a : α} : ∀ {L : List α}, a ∈ L → ∃ l1 l2, L = l1 ++ a :: l2 ∧ a ∉ l1
  | [], h => absurd h List.not_mem_nil
  | b :: L, h => by
    classical
    by_cases e : b = a
    · subst e; exact ⟨[], L, rfl, List.not_mem_nil⟩
    · have : a ∈ L := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm e
        · exact h
      obtain ⟨l1, l2, el, hn⟩ := first_split this
      refine ⟨b :: l1, l2, by rw [el]; rfl, ?_⟩
      intro hm
      rcases List.mem_cons.mp hm with h' | h'
      · exact e h'.symm
      · exact hn h'

/-- Where an act was first cast: at `start`, or in event `j` before `i`, after the acts `pre`, meeting its
guard there. -/
theorem Run.act_src (hids : R.Ids) {i : Nat} {a : Act} (ha : a ∈ (R.st i).acts.toList) :
    ∃ pre, pre ++ [a] <+: (R.st i).acts.toList ∧ a ∉ pre ∧
      (VoteOk R.r0 Seen.none ⟨none, [], [], 0⟩ pre a ∨
        ∃ j, j < i ∧ (R.st j).acts.toList <+: pre ∧ pre ++ [a] <+: (R.st (j + 1)).acts.toList ∧
          VoteOk R.r0 (R.sn (j + 1)) ((R.ev j).ctx (R.st j)) pre a) := by
  induction i with
  | zero =>
    obtain ⟨l1, l2, e, hn⟩ := first_split ha
    have e' : (start R.r0 R.T R.now).acts.toList = l1 ++ a :: l2 := e
    have hok := newOk_get (votes_refine_start R.r0 R.T R.now) l1 a l2 e'
    exact ⟨l1, ⟨l2, by rw [e]; simp⟩, hn, Or.inl (by simpa using hok)⟩
  | succ i ih =>
    obtain ⟨l, el, nl⟩ := Run.step_acts hids i
    by_cases hin : a ∈ (R.st i).acts.toList
    · obtain ⟨pre, hp, hn, hsrc⟩ := ih hin
      have hpi : (R.st i).acts.toList <+: (R.st (i + 1)).acts.toList := by
        rw [el]; exact List.prefix_append _ _
      refine ⟨pre, hp.trans hpi, hn, ?_⟩
      rcases hsrc with h0 | ⟨j, hj, h1, h2, h3⟩
      · exact Or.inl h0
      · exact Or.inr ⟨j, by omega, h1, h2, h3⟩
    · rw [el] at ha
      have hal : a ∈ l := by
        rcases List.mem_append.mp ha with h | h
        · exact absurd h hin
        · exact h
      obtain ⟨l1, l2, e, hn⟩ := first_split hal
      refine ⟨(R.st i).acts.toList ++ l1, ⟨l2, by rw [el, e]; simp⟩, ?_,
        Or.inr ⟨i, by omega, List.prefix_append _ _, ⟨l2, by rw [el, e]; simp⟩, newOk_get nl l1 a l2 e⟩⟩
      intro hm
      rcases List.mem_append.mp hm with h | h
      · exact hin h
      · exact hn h

/-- A stake report the rules were told came in a `weigh` event before. -/
theorem Run.rep_src (R : Run) {i : Nat} {rep : Report} (h : rep ∈ (R.sn i).reports) :
    ∃ j < i, ∃ x notar skip total, R.ev j = .weigh x notar skip total ∧ rep = ⟨x, notar.toList, skip, total⟩ := by
  induction i with
  | zero => simp [Run.sn, Run.pre, seenOf, Seen.none] at h
  | succ i ih =>
    rw [Run.sn_succ] at h
    cases hev : R.ev i with
    | weigh x notar skip total =>
      rw [hev] at h
      simp only [Seen.add, List.mem_cons] at h
      rcases h with h | h
      · exact ⟨i, by omega, x, notar, skip, total, hev, h⟩
      · obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, by omega, r⟩
    | block => rw [hev] at h; obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, by omega, r⟩
    | certificate => rw [hev] at h; obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, by omega, r⟩
    | stall => rw [hev] at h; obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, by omega, r⟩
    | tick => rw [hev] at h; obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, by omega, r⟩

/-- `Voter` skips only slots after the block it started from. -/
theorem Run.skip_above (hids : R.Ids) (h1 : 1 ≤ R.r0.slot.toNat) {i : Nat} {a : Act}
    (ha : a ∈ (R.st i).acts.toList) (hk : a.kind = 3) : R.r0.slot.toNat < a.slot.toNat := by
  obtain ⟨evs, e⟩ := Voter.Model.voter_runs_model ⟨4, 0, 0⟩ rfl R.r0 R.T R.now (R.pre i) h1
    (fun x hx => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; exact hids k)
  have hab := Alpenglow.above_grow (Alpenglow.grow_run (⟨4, 0, 0⟩ : Alpenglow.Params) _ evs)
    (Voter.Safety.above_initAt R.r0.slot)
  have hm : Alpenglow.Vote.skip a.slot.toNat ∈
      (Alpenglow.run ⟨4, 0, 0⟩ (Voter.Model.initAt R.r0.slot) evs).sent := by
    rw [e]
    exact List.mem_filterMap.mpr ⟨a, ha, by simp [Voter.Model.conv, hk]⟩
  exact hab.2 _ hm rfl

/-- No skip at `start`: it has no deadline passed and no report. -/
theorem skip_start {r0 : Block} {pre : List Act} {a : Act} (h : VoteOk r0 Seen.none ⟨none, [], [], 0⟩ pre a)
    (hk : a.kind = 3) : False := by
  obtain ⟨_, hw⟩ := h.skip hk
  rcases hw with ⟨now, hc, _⟩ | ⟨s, _, ⟨b, _, ⟨⟨rep, hrep, _⟩, _⟩⟩ | ⟨⟨rep, hrep, _⟩, _⟩⟩
  · cases hc
  · simp [Seen.none] at hrep
  · simp [Seen.none] at hrep

end

/-! ## The rules -/

section
variable {X : Net N ByteArray} {R : N → Run} {τ : N → Nat → Nat} {obs : N → Nat → N → Vote ByteArray → Prop}
  {leader : Nat → N} {sent : Nat → Nat → ByteArray → Prop} {blk : Nat → ByteArray}

/-- **A vote to notarize is for a block the node holds** (`THonest.held`). -/
theorem voter_held {n : N} (hids : (R n).Ids) (hτ : Mono (τ n)) (hv : X.votes n = votesOf (R n) (τ n)) :
    ∀ k h u, (Vote.notar k h, u) ∈ X.votes n → ∃ t, t ≤ u ∧ (tliveOf X R τ obs leader sent blk).block n k t h := by
  intro k h u hm
  rw [hv] at hm
  obtain ⟨i, a, ha, ho, hiu⟩ := hm
  obtain ⟨k1, ks, kid⟩ := ofAct_notar ho
  obtain ⟨i', hi', _, _, _, hok⟩ := (R n).act_ok hids ha
  obtain ⟨_, p, hp, _⟩ := hok.notar k1
  obtain ⟨j, now, hj, hev⟩ := (R n).held_event i' hp
  exact ⟨τ n (j + 1), Nat.le_trans (hτ _ _ (by omega)) hiu, j, ⟨a.slot, a.id⟩, p, now, hev, kid, ks, Nat.le_refl _⟩

/-- **A notar-fallback vote follows the node's own vote in the slot, not for that block** (`THonest.nf`). -/
theorem voter_nf {n : N} (hids : (R n).Ids) (hv : X.votes n = votesOf (R n) (τ n)) :
    ∀ k h u, (Vote.notarFallback k h, u) ∈ X.votes n →
      ∃ x u', (x, u') ∈ X.votes n ∧ u' ≤ u ∧ x.initial = true ∧ x.slot = k ∧ x ≠ .notar k h := by
  intro k h u hm
  have hm' := hm
  rw [hv] at hm'
  obtain ⟨i, a, ha, ho, hiu⟩ := hm'
  obtain ⟨k4, ks, kid⟩ := ofAct_nf ho
  obtain ⟨_, _, pre, hpre, _, hok⟩ := (R n).act_ok hids ha
  obtain ⟨_, ⟨_, ⟨w, hw, hws, hwk⟩, hnot⟩, _⟩ := hok.nf k4
  have hwa := hpre w hw
  have hsl : w.slot.toNat = k := by rw [show w.slot = a.slot from hws]; exact ks
  rcases hwk with k1 | k3
  · refine ⟨.notar w.slot.toNat w.id, τ n i, vote_of hv hwa (ofAct_one k1), hiu, rfl, hsl, ?_⟩
    intro e
    simp only [Vote.notar.injEq] at e
    apply hnot
    obtain ⟨wk, ws, wid⟩ := w
    simp only at k1 hws e
    have : (⟨wk, ws, wid⟩ : Act) = ⟨1, a.slot, a.id⟩ := by rw [k1, hws, e.2, ← kid]
    rw [← this]; exact hw
  · refine ⟨.skip w.slot.toNat, τ n i, vote_of hv hwa ?_, hiu, rfl, hsl, by simp⟩
    simp [Paper.ofAct, k3]

/-- **A vote to notarize past a window's first slot follows the node's own vote for the parent, in the slot
before, no later** (`THonest.chain`: Lemma 30's step, with time). -/
theorem voter_chain {n : N} (hids : (R n).Ids) (hv : X.votes n = votesOf (R n) (τ n)) (hblk : Blocks X (R n))
    (hfirst : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1)) :
    ∀ k h u, (Vote.notar k h, u) ∈ X.votes n → X.first k = false →
      ∃ u', u' ≤ u ∧ (Vote.notar (k - 1) (X.parent h), u') ∈ X.votes n := by
  intro k h u hm hf
  have hm' := hm
  rw [hv] at hm'
  obtain ⟨i, a, ha, ho, hiu⟩ := hm'
  obtain ⟨k1, ks, kid⟩ := ofAct_notar ho
  obtain ⟨_, _, pre, hpre, _, hok⟩ := (R n).act_ok hids ha
  obtain ⟨_, p, hp, hcase⟩ := hok.notar k1
  have hno : ¬ opens a.slot := by
    rw [opens_iff]
    intro ho'
    have := hfirst k
    rw [hf, ← ks] at this
    simp [ho'] at this
  rcases hcase with ⟨ho', _⟩ | ⟨_, hps, hpv⟩
  · exact (hno ho').elim
  obtain ⟨j, now, _, hev⟩ := (R n).held_event _ hp
  have hpar : X.parent a.id = p.id := (hblk j _ _ _ hev).2.1
  have e1 : a.slot.toNat = (p.slot.toNat + 1) % 2 ^ 64 := by rw [← hps, UInt64.toNat_add]; rfl
  have e2 : a.slot.toNat = p.slot.toNat + 1 := by
    rcases Nat.lt_or_ge (p.slot.toNat + 1) (2 ^ 64) with hlt | hge
    · rw [e1, Nat.mod_eq_of_lt hlt]
    · exfalso
      apply hno
      rw [opens_iff]
      left
      have hp' := UInt64.toNat_lt p.slot
      have : p.slot.toNat + 1 = 2 ^ 64 := by omega
      rw [e1, this]
  have hvp := vote_of hv (hpre _ hpv) (ofAct_one (a := ⟨1, p.slot, p.id⟩) rfl)
  refine ⟨τ n i, hiu, ?_⟩
  rw [← kid, hpar, ← ks, e2]
  simpa using hvp

/-- **A vote to notarize in a window's first slot is cast with the window found ready** (`THonest.enter`):
`tryNotarize`'s guard (`NotarOk`) asks there for a parent ready by Definition 15, or for a block final at or
before the slot with the slots from it certified skipped (`ByFinal`), in what the rules were told by then. -/
theorem voter_enter (hF : (liveOf X R τ obs).Fair) {n : N} (hids : (R n).Ids) (hτ : Mono (τ n))
    (hs : Slots X (R n)) (hv : X.votes n = votesOf (R n) (τ n))
    (hg : X.slotOf X.genesis = (R n).r0.slot.toNat) (hg0 : X.genesis = (R n).r0.id)
    (hfirst : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1)) :
    ∀ k h u, (Vote.notar k h, u) ∈ X.votes n → X.first k = true →
      (∃ p, (liveOf X R τ obs).ReadyH n u k p) ∨
        ∃ b, (liveOf X R τ obs).FinH n u b ∧ X.slotOf b ≤ k ∧
          ∀ i, X.slotOf b ≤ i → i < k → (liveOf X R τ obs).held n u (.skip i) := by
  intro k h u hm hf
  rw [hv] at hm
  obtain ⟨i, a, ha, ho, hiu⟩ := hm
  obtain ⟨k1, ks, _⟩ := ofAct_notar ho
  obtain ⟨i', hi', _, _, _, hok⟩ := (R n).act_ok hids ha
  obtain ⟨_, p, _, hcase⟩ := hok.notar k1
  have hop : opens a.slot := by
    rw [opens_iff]
    have := hfirst k
    rw [hf, ← ks] at this
    exact of_decide_eq_true this.symm
  have hiu' : τ n i' ≤ u := Nat.le_trans (hτ _ _ hi') hiu
  rcases hcase with ⟨_, hr⟩ | ⟨hno, _⟩
  · rcases hr with ⟨hpc, hplt, hsk⟩ | ⟨b, hbf, _, hbl, hsk⟩
    · -- by Definition 15
      left
      have hpsl : X.slotOf p.id = p.slot.toNat := by
        rcases hpc with hc | e
        · rcases hc with hc | hc | hc
          · exact hs _ 8 _ _ hc (Or.inl rfl)
          · exact hs _ 9 _ _ hc (Or.inr (Or.inl rfl))
          · exact hs _ 10 _ _ hc (Or.inr (Or.inr rfl))
        · rw [e, ← hg0]; exact hg
      refine ⟨p.id, ?_, ?_, ?_⟩
      · rcases hpc with hc | e
        · right
          rw [hpsl]
          rcases hc with hc | hc | hc
          · exact Or.inr (Or.inr ⟨i', hiu', p.slot, hc, rfl⟩)
          · exact Or.inl ⟨i', hiu', p.slot, hc, rfl⟩
          · exact Or.inr (Or.inl ⟨i', hiu', p.slot, hc, rfl⟩)
        · left; rw [e]; exact hg0.symm
      · rw [hpsl, ← ks]; exact UInt64.lt_iff_toNat_lt.mp hplt
      · intro x h1 h2
        rw [hpsl] at h1
        rw [← ks] at h2
        have ex : (UInt64.ofNat x).toNat = x := toNat_ofNat_lt (by have := a.slot.toNat_lt; omega)
        obtain ⟨id, h11⟩ := hsk (UInt64.ofNat x) (UInt64.lt_iff_toNat_lt.mpr (by rw [ex]; exact h1))
          (UInt64.lt_iff_toNat_lt.mpr (by rw [ex]; exact h2))
        exact ⟨i', hiu', UInt64.ofNat x, id, h11, ex⟩
    · -- by a final block held here
      right
      obtain ⟨hfb, eb⟩ := fin_of (τ := τ) (obs := obs) hs hbf
      refine ⟨b.id, Live.FinH.mono hF hfb hiu', by rw [eb, ← ks]; exact UInt64.le_iff_toNat_le.mp hbl,
        fun x h1 h2 => ?_⟩
      rw [eb] at h1
      rw [← ks] at h2
      have ex : (UInt64.ofNat x).toNat = x := toNat_ofNat_lt (by have := a.slot.toNat_lt; omega)
      obtain ⟨id, h11⟩ := hsk (UInt64.ofNat x) (UInt64.le_iff_toNat_le.mpr (by rw [ex]; exact h1))
        (UInt64.lt_iff_toNat_lt.mpr (by rw [ex]; exact h2))
      exact ⟨i', hiu', UInt64.ofNat x, id, h11, ex⟩
  · exact (hno hop).elim

/-- **A deadline is set only for a window found ready** (`THonest.arm`): at its first slot by Definition 15,
at the slot of a block final at the node, or just after the block the node started from. -/
theorem voter_arm (hA : X.A1) (hC : X.Correct) (hF : (liveOf X R τ obs).Fair) {n : N} (hn : n ∈ X.nodes)
    (cn : X.correct n = true) (hids : (R n).Ids) (hs : Slots X (R n))
    (hg : X.slotOf X.genesis = (R n).r0.slot.toNat) (hg0 : X.genesis = (R n).r0.id)
    (hfirst : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1)) (h3 : 3 ≤ (R n).r0.slot.toNat) :
    ∀ k0 k r, (tliveOf X R τ obs leader sent blk).armed n k0 k r → X.wstart k0 = X.wstart k ∧ k0 ≤ k ∧
      ((k0 = X.wstart k ∧ ∃ p, (liveOf X R τ obs).ReadyH n r k0 p) ∨
        (∃ h, X.slotOf h = k0 ∧ (liveOf X R τ obs).FinH n r h) ∨ k0 = X.slotOf X.genesis + 1) := by
  intro k0 k r ⟨i, tm, htm, hk0, hk, hgt, hir⟩
  obtain ⟨⟨p, hp⟩, hfr, hle, ho⟩ := (Run.inv hids i).timers tm htm
  have hk4 : 4 ≤ tm.slot.toNat := by have := UInt64.lt_iff_toNat_lt.mp hgt; omega
  have hr4 : 4 ≤ tm.ready.toNat := by
    have e1 := Dl.first_toNat tm.slot
    have e2 := Dl.first_toNat tm.ready
    have e3 := congrArg UInt64.toNat hfr
    omega
  have hw : X.wstart k0 = X.wstart k := by
    rw [← hk0, ← hk, wstart_toNat hfirst hr4, wstart_toNat hfirst hk4, hfr]
  refine ⟨hw, by rw [← hk0, ← hk]; exact UInt64.le_iff_toNat_le.mp hle, ?_⟩
  rcases ho with h0 | ⟨b, p', hbf, _, hbs⟩ | he
  · -- at the window's first slot
    have hfw0 : Voter.first tm.ready = tm.ready := first_of_mod h0
    have hkw : k0 = X.wstart k := by rw [← hk0, ← hk, wstart_toNat hfirst hk4, hfr, hfw0]
    rcases hp with ⟨hpc, hplt, hsk⟩ | ⟨b, hbf, _, hbl, hsk⟩
    · -- by Definition 15
      left
      have hpsl : X.slotOf p.id = p.slot.toNat := by
        rcases hpc with hc | e
        · rcases hc with hc | hc | hc
          · exact hs _ 8 _ _ hc (Or.inl rfl)
          · exact hs _ 9 _ _ hc (Or.inr (Or.inl rfl))
          · exact hs _ 10 _ _ hc (Or.inr (Or.inr rfl))
        · rw [e, ← hg0]; exact hg
      refine ⟨hkw, p.id, ?_, ?_, ?_⟩
      · rcases hpc with hc | e
        · right
          rw [hpsl]
          rcases hc with hc | hc | hc
          · exact Or.inr (Or.inr ⟨i, hir, p.slot, hc, rfl⟩)
          · exact Or.inl ⟨i, hir, p.slot, hc, rfl⟩
          · exact Or.inr (Or.inl ⟨i, hir, p.slot, hc, rfl⟩)
        · left; rw [e]; exact hg0.symm
      · rw [hpsl, ← hk0]; exact UInt64.lt_iff_toNat_lt.mp hplt
      · intro x h1 h2
        rw [hpsl] at h1
        rw [← hk0] at h2
        have ex : (UInt64.ofNat x).toNat = x := toNat_ofNat_lt (by have := tm.ready.toNat_lt; omega)
        obtain ⟨id, h11⟩ := hsk (UInt64.ofNat x) (UInt64.lt_iff_toNat_lt.mpr (by rw [ex]; exact h1))
          (UInt64.lt_iff_toNat_lt.mpr (by rw [ex]; exact h2))
        exact ⟨i, hir, UInt64.ofNat x, id, h11, ex⟩
    · -- by a final block held here
      rcases UInt64.lt_or_eq_of_le hbl with hlt | heq
      · -- before the window's first slot, its own slot certified skipped: no network shows that
        exfalso
        obtain ⟨hf, eb⟩ := fin_of (τ := τ) (obs := obs) hs hbf
        have hfz := Live.FinH.sure hF hn cn hf
        obtain ⟨id, h11⟩ := hsk b.slot (UInt64.le_refl _) hlt
        have hsk' : (liveOf X R τ obs).held n (τ n i) (.skip (X.slotOf b.id)) :=
          ⟨i, Nat.le_refl _, b.slot, id, h11, eb.symm⟩
        exact Net.fin_skip hA hC hfz (hF.sure n hn cn _ _ hsk')
      · right; left
        obtain ⟨hf, eb⟩ := fin_of (τ := τ) (obs := obs) hs hbf
        exact ⟨b.id, by rw [eb, heq, hk0], Live.FinH.mono hF hf hir⟩
  · -- at the slot of a block final here
    right; left
    obtain ⟨hf, eb⟩ := fin_of (τ := τ) (obs := obs) hs hbf
    exact ⟨b.id, by rw [eb, hbs, hk0], Live.FinH.mono hF hf hir⟩
  · -- just after the block the node started from
    right; right
    have := UInt64.lt_iff_toNat_lt.mp hgt
    have := tm.slot.toNat_lt
    rw [← hk0, he, hg, UInt64.toNat_add]
    simp only [UInt64.toNat_one]
    rw [Nat.mod_eq_of_lt (by omega)]

/-- **A root at or past a slot, read in the timed model** (`RootPast`): the root is the start block's, or a
block final here whose slot was voted in. -/
theorem root_past {n : N} (hids : (R n).Ids) (hs : Slots X (R n)) (hv : X.votes n = votesOf (R n) (τ n))
    (hg : X.slotOf X.genesis = (R n).r0.slot.toNat) {i : Nat} {x : UInt64} (hle : x ≤ ((R n).st i).root)
    {t : Nat} (ht : τ n i ≤ t) : (tliveOf X R τ obs leader sent blk).RootPast n t x.toNat := by
  have hxle := UInt64.le_iff_toNat_le.mp hle
  rcases root_voted hids i with e | ⟨v, hv1, hvs, hvk⟩
  · left; rw [hg, ← e]; exact hxle
  · rcases (Run.inv hids i).root with e | e
    · left
      have : ((R n).st i).root = (R n).r0.slot := congrArg Block.slot e
      rw [hg, ← this]; exact hxle
    · right
      obtain ⟨hf, eb⟩ := fin_of (τ := τ) (obs := obs) hs e
      have ho : ∃ w, Paper.ofAct v = some w ∧ w.initial = true := by
        rcases hvk with k1 | k3
        · exact ⟨_, ofAct_one k1, rfl⟩
        · exact ⟨.skip v.slot.toNat, by simp [Paper.ofAct, k3], rfl⟩
      obtain ⟨w, hw, hwi⟩ := ho
      refine ⟨((R n).st i).rootId, τ n i, ht, by rw [eb]; exact hxle, hf, w, τ n i, vote_of hv hv1 hw, ht, hwi, ?_⟩
      rw [(Paper.ofAct_eq hw).1, hvs, eb]

/-- **`tryFinal` at once** (`THonest.final`): holding a notarization certificate for the block it voted for,
with no skip or fallback vote of its own in the slot, a node has voted to finalize the slot, or its root has
passed the slot. -/
theorem voter_tryFinal {n : N} (hids : (R n).Ids) (hs : Slots X (R n))
    (hv : X.votes n = votesOf (R n) (τ n)) (hg : X.slotOf X.genesis = (R n).r0.slot.toNat) :
    ∀ k h t, (tliveOf X R τ obs leader sent blk).held n t (.notar k h) →
      (∃ u, u ≤ t ∧ (Vote.notar k h, u) ∈ X.votes n) →
      (∀ x u, (x, u) ∈ X.votes n → u ≤ t → x.slot = k → x.bad = false) →
      (∃ u, (Vote.final k, u) ∈ X.votes n) ∨ (tliveOf X R τ obs leader sent blk).RootPast n t k := by
  intro k h t ⟨i1, hi1, x, hc, hx⟩ ⟨u, hu, hm⟩ hbad
  have hm' := hm
  rw [hv] at hm'
  obtain ⟨i2, a, ha, ho, hi2⟩ := hm'
  obtain ⟨k1, ks, kid⟩ := ofAct_notar ho
  have hax : a = ⟨1, x, h⟩ := by
    obtain ⟨ak, as, aid⟩ := a
    simp only at k1 ks kid
    have : as = x := UInt64.toNat_inj.mp (ks.trans hx.symm)
    rw [k1, this, kid]
  subst hax
  have htm : τ n (max i1 i2) ≤ t := by
    rcases Nat.le_total i1 i2 with e | e
    · rw [Nat.max_eq_right e]; omega
    · rw [Nat.max_eq_left e]; exact hi1
  have hc' := Run.certs_mono (R n) (Nat.le_max_left i1 i2) _ hc
  have ha' := (Run.stp hids (Nat.le_max_right i1 i2)).2.2.2.1 _ ha
  rcases final_fire hids hc' ha' with hle | ⟨v, hv1, hvs, hvk⟩ | h2
  · right; rw [← hx]; exact root_past hids hs hv hg hle htm
  · exfalso
    have ho' : ∃ w, Paper.ofAct v = some w := by
      unfold Paper.ofAct; rcases hvk with k | k | k <;> simp [k]
    obtain ⟨w, hw⟩ := ho'
    obtain ⟨e1, _, e3, _⟩ := Paper.ofAct_eq hw
    have := hbad w _ (vote_of hv hv1 hw) htm (by rw [e1, hvs, hx])
    rw [e3.mpr hvk] at this; cases this
  · left; exact ⟨τ n (max i1 i2), by rw [← hx]; exact vote_of hv h2 (by simp [Paper.ofAct])⟩

/-! ## `tryNotar` at once -/

theorem Run.held_mono (R : Run) {i j : Nat} (h : i ≤ j) : ∀ c ∈ (R.sn i).held, c ∈ (R.sn j).held := by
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

theorem Run.holds_mono (R : Run) {i j : Nat} (h : i ≤ j) (c : Cert ByteArray) (hc : holds (R.sn i) c) :
    holds (R.sn j) c := by
  cases c with
  | notar s h' => obtain ⟨x, hm, e⟩ := hc; exact ⟨x, R.certs_mono h _ hm, e⟩
  | nf s h' => obtain ⟨x, hm, e⟩ := hc; exact ⟨x, R.certs_mono h _ hm, e⟩
  | fast s h' => obtain ⟨x, hm, e⟩ := hc; exact ⟨x, R.certs_mono h _ hm, e⟩
  | final s => obtain ⟨x, id, hm, e⟩ := hc; exact ⟨x, id, R.certs_mono h _ hm, e⟩
  | skip s => obtain ⟨x, id, hm, e⟩ := hc; exact ⟨x, id, R.certs_mono h _ hm, e⟩

/-- Finitely many facts, each true from some boundary by `t` on: all true at one boundary by `t`. -/
theorem common_index {τ : Nat → Nat} (P : Nat → Nat → Prop) (hP : ∀ y i i', i ≤ i' → P y i → P y i') {t a : Nat} :
    ∀ c i0, τ i0 ≤ t → (∀ y, a ≤ y → y < c → ∃ i, τ i ≤ t ∧ P y i) →
      ∃ I, i0 ≤ I ∧ τ I ≤ t ∧ ∀ y, a ≤ y → y < c → P y I := by
  intro c
  induction c with
  | zero => intro i0 h0 _; exact ⟨i0, Nat.le_refl _, h0, fun y _ hy => absurd hy (Nat.not_lt_zero _)⟩
  | succ c ih =>
    intro i0 h0 hall
    obtain ⟨I, hI, hIt, hIP⟩ := ih i0 h0 (fun y ha hy => hall y ha (by omega))
    by_cases hac : a ≤ c
    · obtain ⟨i, hit, hiP⟩ := hall c hac (Nat.lt_succ_self _)
      refine ⟨max I i, Nat.le_trans hI (Nat.le_max_left _ _), ?_, fun y ha hy => ?_⟩
      · rcases Nat.le_total I i with h' | h'
        · rw [Nat.max_eq_right h']; exact hit
        · rw [Nat.max_eq_left h']; exact hIt
      · rcases Nat.lt_or_ge y c with hy' | hy'
        · exact hP y I _ (Nat.le_max_left _ _) (hIP y ha hy')
        · have : y = c := by omega
          subst this; exact hP y i _ (Nat.le_max_right _ _) hiP
    · exact ⟨I, hI, hIt, fun y ha hy => hIP y ha (by omega)⟩

/-- A certificate a correct node's Pool holds that a block may be built on: behind it, the network's. -/
theorem nfh_cert {X : Net N ByteArray} {V : Live X} (hF : V.Fair) {v : N} (hv : v ∈ X.nodes)
    (cv : X.correct v = true) {t s : Nat} {h : ByteArray} (hn : V.NfH v t s h) : X.nfCert t s h := by
  rcases hn with hn | hn | hn
  · exact Net.notar_nf (hF.sure v hv cv t _ hn)
  · exact hF.sure v hv cv t _ hn
  · exact Net.notar_nf (Net.fin_notar (Or.inl (hF.sure v hv cv t _ hn)))

/-- **`tryNotar` at once** (`THonest.notar`): a node that holds a block whose parent is ready (a window's first
slot, by Definition 15) or that it voted for in the slot before (a later slot) has voted in the block's slot by
then, or its root has passed the slot.

`Voter` holds the block, with its parent, in the slot's record (`Comp5.held`), and the record's block was given
with this very parent (`Blocks`). A ready parent is among the slot's `ready` (`CloC`): it is the root's block, or
certified after the root; a parent at or below the root that is not the root's block would be a certified block
beside a final one, or before a final one in a slot certified skipped, which the network rules out. A parent
voted for is the record's vote in its slot (`Marks`; at the root's slot, the node's only vote to notarize
there). Then `NotI` (`Run.notI`) has the slot voted in. -/
theorem voter_notar (hA : X.A1) (hC : X.Correct) (hF : (liveOf X R τ obs).Fair)
    (hfirst : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1)) {n : N} (hn : n ∈ X.nodes) (cn : X.correct n = true)
    (e : Env X R τ obs n) :
    ∀ k t h, (tliveOf X R τ obs leader sent blk).block n k t h →
      ((X.first k = true ∧ (liveOf X R τ obs).ReadyH n t k (X.parent h)) ∨
        (X.first k = false ∧ ∃ u, u ≤ t ∧ (Vote.notar (k - 1) (X.parent h), u) ∈ X.votes n)) →
      (∃ x u, (x, u) ∈ X.votes n ∧ u ≤ t ∧ x.initial = true ∧ x.slot = k) ∨
        (tliveOf X R τ obs leader sent blk).RootPast n t k := by
  intro k t h ⟨j, b, p, now, hev, hbid, hbk, hjt⟩ hcase
  have hids := e.ids
  have h3 := e.three
  have hbl := b.slot.toNat_lt
  -- a boundary by `t`, after the block came, at which the parent the block was given with passes `Elig`
  suffices H : ∃ I, j + 1 ≤ I ∧ τ n I ≤ t ∧ (((R n).st I).root < b.slot →
      ∀ q : Block, q.id = X.parent h → X.slotOf q.id = q.slot.toNat → Elig ((R n).st I) b.slot q) by
    obtain ⟨I, hjI, hIt, hel⟩ := H
    by_cases hle : b.slot ≤ ((R n).st I).root
    · right; rw [← hbk]; exact root_past hids e.slots e.votes e.gslot hle hIt
    have hlt : ((R n).st I).root < b.slot := UInt64.not_le.mp hle
    have hmem : (⟨b, p⟩ : Held) ∈ ((R n).sn I).held :=
      (R n).held_mono hjI _ (by rw [Run.sn_succ, hev]; simp [Seen.add])
    obtain ⟨hh, hq, hb'⟩ := (Dl.holds_iff _ _).mp ((Run.post hids I).1.held _ hmem hlt)
    have hq' := ((Run.inv hids I).about b.slot).held _ hq
    obtain ⟨j', now', _, hev'⟩ := (R n).held_event I (b := hh.block) (p := hh.parent) hq'
    obtain ⟨_, hpar, hqs⟩ := e.blocks j' _ _ _ hev'
    have h1 : (1 : UInt64) ≤ (R n).r0.slot := UInt64.le_iff_toNat_le.mpr (by simp; omega)
    have hany := Run.notI hids h1 I b.slot hlt hh hq (by rw [hb'])
      (by rw [hb']; exact ((Run.inv hids I).ids _ hmem).1)
      (hel hlt hh.parent (by rw [← hpar, hb', hbid]) hqs)
    obtain ⟨a, ha, hsl, hkd⟩ := any_voted (Run.inv hids I) hany
    have ho : ∃ x, Paper.ofAct a = some x := by
      unfold Paper.ofAct; rcases hkd with k' | k' <;> simp [k']
    obtain ⟨x, hx⟩ := ho
    obtain ⟨e1, e2, _⟩ := Paper.ofAct_eq hx
    exact Or.inl ⟨x, τ n I, vote_of e.votes ha hx, hIt, e2.mpr hkd, by rw [e1, hsl, hbk]⟩
  rcases hcase with ⟨hf, hR⟩ | ⟨hf, u, hu, hm⟩
  · -- a window's first slot: the parent ready
    have hop : opens b.slot := by
      rw [opens_iff, hbk]; have := hfirst k; rw [hf] at this; simpa using this
    obtain ⟨hpg, hpk, hsk⟩ := hR
    have hp3 : 3 ≤ X.slotOf (X.parent h) := by
      rcases hpg with hg | hnf
      · rw [hg, e.gslot]; exact h3
      · have := Live.nf_above hA hC hF hn cn hnf; rw [e.gslot] at this; omega
    -- the parent's certificate, at some boundary by `t`
    obtain ⟨i0, hi0, hi0t, hc0⟩ : ∃ i0, j + 1 ≤ i0 ∧ τ n i0 ≤ t ∧ (X.parent h = X.genesis ∨
        ∃ c x, (c = 8 ∨ c = 9 ∨ c = 10) ∧ (c, x, X.parent h) ∈ ((R n).sn i0).certs ∧
          x.toNat = X.slotOf (X.parent h)) := by
      rcases hpg with hg | hnf
      · exact ⟨j + 1, Nat.le_refl _, hjt, Or.inl hg⟩
      · have : ∃ i, τ n i ≤ t ∧ ∃ c x, (c = 8 ∨ c = 9 ∨ c = 10) ∧ (c, x, X.parent h) ∈ ((R n).sn i).certs ∧
            x.toNat = X.slotOf (X.parent h) := by
          rcases hnf with ⟨i, hi, x, hm, ex⟩ | ⟨i, hi, x, hm, ex⟩ | ⟨i, hi, x, hm, ex⟩
          · exact ⟨i, hi, 9, x, Or.inr (Or.inl rfl), hm, ex⟩
          · exact ⟨i, hi, 10, x, Or.inr (Or.inr rfl), hm, ex⟩
          · exact ⟨i, hi, 8, x, Or.inl rfl, hm, ex⟩
        obtain ⟨i, hi, rest⟩ := this
        refine ⟨max (j + 1) i, Nat.le_max_left _ _, ?_, Or.inr ?_⟩
        · rcases Nat.le_total (j + 1) i with h' | h'
          · rw [Nat.max_eq_right h']; exact hi
          · rw [Nat.max_eq_left h']; exact hjt
        · obtain ⟨c, x, hc, hm, ex⟩ := rest
          exact ⟨c, x, hc, (R n).certs_mono (Nat.le_max_right _ _) _ hm, ex⟩
    -- the skips between, all at one boundary
    obtain ⟨I, hI, hIt, hIs⟩ := common_index (τ := τ n) (fun y i => holds ((R n).sn i) (.skip y))
      (fun y i i' hii' hy => (R n).holds_mono hii' _ hy) (a := X.slotOf (X.parent h) + 1) k i0 hi0t
      (fun y hy1 hy2 => by
        obtain ⟨i, hi, hy⟩ := hsk y (by omega) hy2
        exact ⟨i, hi, hy⟩)
    refine ⟨I, Nat.le_trans hi0 hI, hIt, fun hlt q hqid hqs => ⟨fun _ => ?_, fun hno => absurd hop hno⟩⟩
    have hqsl : q.slot.toNat = X.slotOf (X.parent h) := by rw [← hqs, hqid]
    have hrI := Run.inv hids I
    -- the chain of skipped slots from the parent to the block's slot
    have hch : Dl.Chain ((R n).sn I) q b.slot := by
      refine ⟨UInt64.lt_iff_toNat_lt.mpr (by omega), fun y hy1 hy2 => ?_, by omega⟩
      have hy1' := UInt64.lt_iff_toNat_lt.mp hy1
      have hy2' := UInt64.lt_iff_toNat_lt.mp hy2
      obtain ⟨x, id, hm, ex⟩ := hIs y.toNat (by omega) (by omega)
      have : x = y := UInt64.toNat_inj.mp ex
      exact ⟨id, this ▸ hm⟩
    -- the parent: the root's block, or certified after the root
    have hsrc : Dl.Src ((R n).sn I) ((R n).st I) q := by
      have hrg := UInt64.le_iff_toNat_le.mp (Run.r0_le hids I)
      by_cases hrq : ((R n).st I).root < q.slot
      · right
        refine ⟨?_, hrq⟩
        have hrq' := UInt64.lt_iff_toNat_lt.mp hrq
        rcases hc0 with hg | ⟨c, x, hc, hm, ex⟩
        · exfalso; rw [hg, e.gslot] at hqsl; omega
        · have hm' := (R n).certs_mono hI _ hm
          have hx : x = q.slot := UInt64.toNat_inj.mp (by rw [ex, hqsl])
          rw [hx, ← hqid] at hm'
          rcases hc with rfl | rfl | rfl
          · exact Or.inl hm'
          · exact Or.inr (Or.inl hm')
          · exact Or.inr (Or.inr hm')
      · left
        have hqr := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hrq)
        have hlt' := UInt64.lt_iff_toNat_lt.mp hlt
        rcases hrI.root with h0 | hfin
        · have er : ((R n).st I).root = (R n).r0.slot := congrArg Block.slot h0
          have ei : ((R n).st I).rootId = (R n).r0.id := congrArg Block.id h0
          rcases hpg with hg | hnf
          · rw [er, ei]
            have hqs' : q.slot = (R n).r0.slot :=
              UInt64.toNat_inj.mp (by rw [hqsl, hg, e.gslot])
            exact block_eq hqs' (by rw [hqid, hg, e.genesis])
          · exfalso
            have := Live.nf_above hA hC hF hn cn hnf
            rw [e.gslot, ← hqsl] at this
            rw [er] at hqr; omega
        · obtain ⟨hfh, eslot⟩ := fin_of (τ := τ) (obs := obs) e.slots hfin
          have hfz := Live.FinH.sure hF hn cn hfh
          by_cases hqe : q.slot = ((R n).st I).root
          · rcases hpg with hg | hnf
            · exfalso
              have := Live.fin_above hA hC hF hn cn hfh
              rw [eslot, ← hqe, hqsl, hg] at this; omega
            · have hnc := nfh_cert hF hn cn hnf
              rw [← hqsl, hqe, ← eslot] at hnc
              have := Net.fin_nf hA hC hfz hnc
              exact block_eq hqe (by rw [hqid, this])
          · exfalso
            have hqr' : q.slot.toNat < ((R n).st I).root.toNat := by
              have : q.slot.toNat ≠ ((R n).st I).root.toNat := fun e' => hqe (UInt64.toNat_inj.mp e')
              omega
            have hsk' := hsk ((R n).st I).root.toNat (by omega) (by omega)
            simp only at eslot
            rw [← eslot] at hsk'
            exact Net.fin_skip hA hC hfz (hF.sure n hn cn _ _ hsk')
    exact (Run.post hids I).2.1 q hsrc b.slot hlt hch
  · -- a later slot: the parent voted for in the slot before
    have hno : ¬ opens b.slot := by
      rw [opens_iff, hbk]; have := hfirst k; rw [hf] at this; simpa using this
    have hm' := hm
    rw [e.votes] at hm'
    obtain ⟨i2, a, ha, ho, hi2⟩ := hm'
    obtain ⟨k1, ks, kid⟩ := ofAct_notar ho
    obtain ⟨i', _, _, _, _, hok⟩ := (R n).act_ok hids ha
    obtain ⟨_, p0, hp0, _⟩ := hok.notar k1
    obtain ⟨j0, now0, _, hev0⟩ := (R n).held_event i' hp0
    have hsa : X.slotOf a.id = a.slot.toNat := (e.blocks j0 _ _ _ hev0).1
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exfalso; apply hno; rw [opens_iff, hbk, h0]; simp
      · exact h0
    have hab := (hC n hn cn).above _ _ _ hm
    rw [e.gslot] at hab
    refine ⟨max (j + 1) i2, Nat.le_max_left _ _, ?_, fun hlt q hqid hqs => ⟨fun ho' => absurd ho' hno, fun _ => ?_⟩⟩
    · rcases Nat.le_total (j + 1) i2 with h' | h'
      · rw [Nat.max_eq_right h']; exact Nat.le_trans hi2 hu
      · rw [Nat.max_eq_left h']; exact hjt
    have hqa : q.slot = a.slot := UInt64.toNat_inj.mp (by rw [← hqs, ← hsa, hqid, kid])
    have hqk : q.slot.toNat = k - 1 := by rw [hqa, ks]
    have e3 : q.slot + 1 = b.slot := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add]; simp only [UInt64.toNat_one]
      rw [hqk, hbk, Nat.mod_eq_of_lt (by omega)]; omega
    refine ⟨e3, ?_⟩
    have ha' := (Run.acts_prefix hids (Nat.le_max_right (j + 1) i2)).subset ha
    by_cases hrq : ((R n).st (max (j + 1) i2)).root < q.slot
    · have := ((Run.inv hids _).marks a ha' (by rw [← hqa]; exact hrq)).voted k1
      rw [hqa, this.1, hqid, kid]
    · have hre : ((R n).st (max (j + 1) i2)).root = q.slot :=
        UInt64.le_antisymm (le_of_succ_eq e3 hlt) (UInt64.not_lt.mp hrq)
      have hr := (Run.inv hids (max (j + 1) i2)).about q.slot
      have hany : (((R n).st (max (j + 1) i2)).about q.slot).any = true := by
        rcases (Run.finI (R n) (max (j + 1) i2)).2 with h0 | h0
        · exfalso; rw [h0] at hre
          have := congrArg UInt64.toNat hre; omega
        · rw [← hre]; exact h0
      unfold Slot.any at hany
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hany
      rcases hany with hv | hs
      · have hva := vote_of e.votes (hr.voted hv) (ofAct_one (a := ⟨1, _, _⟩) rfl)
        simp only [about_slot] at hva
        rw [hqk] at hva
        rw [Net.notar_notar (hC n hn cn) hva hm, hqid]
      · exfalso
        have hvs := vote_of (x := .skip (((R n).st (max (j + 1) i2)).about q.slot).slot.toNat) e.votes
          (hr.skipped hs) (by simp [Paper.ofAct])
        rw [about_slot, hqk] at hvs
        exact Net.notar_skip (hC n hn cn) hm hvs

/-! ## The skip rule -/

/-- The clock, for deadlines (`THonest.skip`'s timeout case): a deadline that a tick finds passed was among
the timers at a boundary `i` up to the tick at least `Δt + (k - k0 + 1) · Δb` (the model's fire time) before
the boundary after the tick. Half of it is `Voter`'s code: a deadline of slot `k`, its window found ready at
`k0`, is set for `now + delay + (k - k0 + 1) · slotTime` with `delay ≥ 400` ms (`deadline_exact`). The other
half is the environment's: the `now` an event tells is the model's time, `400 ≥ Δt` and `slotTime ≥ Δb`. -/
def Fires (R : Run) (τ : Nat → Nat) (Δt Δb : Nat) : Prop :=
  ∀ j now, R.ev j = .tick now → ∀ tm ∈ (R.st j).timers.toList, tm.at_ ≤ now →
    ∃ i, i ≤ j ∧ tm ∈ (R.st i).timers.toList ∧ τ i + Δt + (tm.slot.toNat - tm.ready.toNat + 1) * Δb ≤ τ (j + 1)

/-- **`Fires` from the clock alone.** `Voter`'s code sets every deadline at the time an event tells (or at the
run's start), for no earlier than that time plus `400 + (k - k0 + 1) · slotTime`, and never moves it
(`timer_origin`). So `Fires` holds of any clock as `Time` says: events tell the model's time, and the model's
`Δt ≤ 400` ms and `Δb ≤` the slot time. -/
theorem fires_of_time {R : Run} {τ : Nat → Nat} {Δt Δb : Nat} (h : Time R τ Δt Δb) : Fires R τ Δt Δb := by
  intro j now hev tm htm hat
  obtain ⟨_, k⟩ := timer_origin R h.fit j
  obtain ⟨i, hij, hmi, ho⟩ := k tm htm
  refine ⟨i, hij, hmi, ?_⟩
  have hj : τ (j + 1) = now.toNat := h.told j now (by rw [hev]; rfl)
  have hat' := UInt64.le_iff_toNat_le.mp hat
  have hm : (tm.slot.toNat - tm.ready.toNat + 1) * Δb ≤ (tm.slot.toNat - tm.ready.toNat + 1) * R.T.toNat :=
    Nat.mul_le_mul_left _ h.db
  have hdt := h.dt
  rcases ho with ⟨rfl, hl⟩ | ⟨i', nw, rfl, hc, hl⟩
  · rw [h.start, hj]; unfold Late at hl
    generalize (tm.slot.toNat - tm.ready.toNat + 1) * Δb = A at hm ⊢
    generalize (tm.slot.toNat - tm.ready.toNat + 1) * R.T.toNat = B at hm hl
    omega
  · rw [h.told i' nw hc, hj]; unfold Late at hl
    generalize (tm.slot.toNat - tm.ready.toNat + 1) * Δb = A at hm ⊢
    generalize (tm.slot.toNat - tm.ready.toNat + 1) * R.T.toNat = B at hm hl
    omega

/-- The vote service's reports are true of the Pool (the converse of `RepSkip` and `RepNotar`): once a
report for a slot is weighed, the Pool shows the stake it reports, to skip the slot (`SafeToSkip`) or for a
block (`SafeToNotar`). -/
def RepTrue (X : Net N ByteArray) (R : N → Run) (τ : N → Nat → Nat) (obs : N → Nat → N → Vote ByteArray → Prop)
    (n : N) : Prop :=
  ∀ j x notar skip total, (R n).ev j = .weigh x notar skip total →
    (skipStake ⟨x, notar.toList, skip, total⟩ → ∀ h0, (liveOf X R τ obs).Seen n (τ n (j + 1)) 2
      (fun v => v = .skip x.toNat ∨ ∃ h, h ≠ h0 ∧ v = .notar x.toNat h)) ∧
    (∀ h, notarStake ⟨x, notar.toList, skip, total⟩ h →
      (liveOf X R τ obs).Seen n (τ n (j + 1)) 2 (· = .notar x.toNat h) ∨
        ((liveOf X R τ obs).Seen n (τ n (j + 1)) 3 (fun v => v = .notar x.toNat h ∨ v = .skip x.toNat) ∧
          (liveOf X R τ obs).Seen n (τ n (j + 1)) 1 (· = .notar x.toNat h)))

/-- **What the vote service's reports are**, in place of `RepTrue`: each stake report the node's rules are
given is `Pool.weights` of the slot (as `RunVote`'s `Side.weighed` makes it), of a Pool that counts as
`VoteService.Counts` says, with a total no less than the network's stake; and a vote the Pool counts of a
node is one the node had in its Pool by the boundary after the report. -/
def PoolRep (X : Net N ByteArray) (R : N → Run) (τ : N → Nat → Nat) (obs : N → Nat → N → Vote ByteArray → Prop)
    (n : N) : Prop :=
  ∀ j x notar skip total, (R n).ev j = .weigh x notar skip total →
    ∃ (p : VoteService.Pool) (cnt : N → UInt8 → ByteArray → Prop), p.weights x = (notar, skip) ∧
      VoteService.Counts X p x cnt ∧ X.total ≤ total.toNat ∧
      ∀ m ∈ X.nodes, (∀ b, cnt m 1 b → obs n (τ n (j + 1)) m (.notar x.toNat b)) ∧
        (∀ b, cnt m 3 b → obs n (τ n (j + 1)) m (.skip x.toNat))

/-- **`RepTrue` of the vote service's `Pool.weights`**: its reports are true of the votes the Pool counts
(`VoteService.weights_skip`, `VoteService.weights_notar`). -/
theorem rep_true {X : Net N ByteArray} {R : N → Run} {τ : N → Nat → Nat} {obs : N → Nat → N → Vote ByteArray → Prop}
    {n : N} (h : PoolRep X R τ obs n) : RepTrue X R τ obs n := by
  intro j x notar skip total hev
  obtain ⟨p, cnt, hw, hc, htot, ho⟩ := h j x notar skip total hev
  have e1 : notar = (p.weights x).1 := by rw [hw]
  have e2 : skip = (p.weights x).2 := by rw [hw]
  subst e1 e2
  unfold Live.Seen
  refine ⟨fun hs h0 => ?_, fun h hn => ?_⟩
  · obtain ⟨S, hS, hm⟩ := VoteService.weights_skip hc htot hs h0
    refine ⟨S, hS, fun m hm' hsm => ?_⟩
    rcases hm m hm' hsm with ⟨b, cb⟩ | ⟨b, hb, cb⟩
    · exact ⟨_, (ho m hm').2 b cb, Or.inl rfl⟩
    · exact ⟨_, (ho m hm').1 b cb, Or.inr ⟨b, hb, rfl⟩⟩
  · rcases VoteService.weights_notar hc htot h hn with ⟨S, hS, hm⟩ | ⟨⟨S, hS, hm⟩, ⟨S', hS', hm'⟩⟩
    · exact Or.inl ⟨S, hS, fun m hm1 hs => ⟨_, (ho m hm1).1 h (hm m hm1 hs), rfl⟩⟩
    · refine Or.inr ⟨⟨S, hS, fun m hm1 hs => ?_⟩, ⟨S', hS', fun m hm1 hs => ⟨_, (ho m hm1).1 h (hm' m hm1 hs), rfl⟩⟩⟩
      rcases hm m hm1 hs with c | ⟨b, c⟩
      · exact ⟨_, (ho m hm1).1 h c, Or.inl rfl⟩
      · exact ⟨_, (ho m hm1).2 b c, Or.inr rfl⟩

/-- What the timed rules ask of a node's surroundings, besides `Env`. -/
structure TEnv (X : Net N ByteArray) (R : N → Run) (τ : N → Nat → Nat)
    (obs : N → Nat → N → Vote ByteArray → Prop) (n : N) (Δt Δb : Nat) : Prop where
  /-- The clock (`Time`): from it and `Voter`'s code, `Fires` (`fires_of_time`). -/
  time : Time (R n) (τ n) Δt Δb
  /-- The vote service's reports (`PoolRep`): from them, `RepTrue` (`rep_true`). -/
  pool : PoolRep X R τ obs n

/-- A reason, by `u`, to skip slot `k`'s window (`THonest.skip`). -/
def SkipWhy {X : Net N ByteArray} (V : TLive X) (Δt Δb : Nat) (n : N) (u k : Nat) : Prop :=
  ∃ k', X.wstart k' = X.wstart k ∧
    ((∃ T, V.TO Δt Δb n k' T ∧ T ≤ u ∧ ¬ Live.VotedBy (X := X) n k' T) ∨ V.SkipEv n u k' ∨ ∃ h, V.NotarEv n u k' h)

theorem SkipWhy.mono {X : Net N ByteArray} {V : TLive X} (hF : V.toLive.Fair) {Δt Δb : Nat} {n : N} {u u' k : Nat}
    (hu : u ≤ u') (h : SkipWhy V Δt Δb n u k) : SkipWhy V Δt Δb n u' k := by
  obtain ⟨k', hw, h⟩ := h
  refine ⟨k', hw, ?_⟩
  rcases h with ⟨T, hT, hTu, hn⟩ | hs | ⟨h, ⟨h', u'', hne, hm, hle⟩, hst⟩
  · exact Or.inl ⟨T, hT, Nat.le_trans hTu hu, hn⟩
  · exact Or.inr (Or.inl fun h0 => Live.Seen.mono hF (hs h0) hu)
  · refine Or.inr (Or.inr ⟨h, ⟨h', u'', hne, hm, Nat.le_trans hle hu⟩, ?_⟩)
    rcases hst with h2 | ⟨h3, h1⟩
    · exact Or.inl (Live.Seen.mono hF h2 hu)
    · exact Or.inr ⟨Live.Seen.mono hF h3 hu, Live.Seen.mono hF h1 hu⟩

theorem four_of_first {a s : UInt64} (ha : 4 ≤ a.toNat) (hs : first s = first a) : 4 ≤ s.toNat := by
  have e := congrArg UInt64.toNat hs
  rw [Dl.first_toNat, Dl.first_toNat] at e
  have := Nat.mod_lt a.toNat (show 4 > 0 by decide)
  omega

/-- A skip first cast in event `j`, after the acts `pre`, had a reason by the boundary after the event. A
skip whose reason is `SafeToNotar` after a skip in that slot takes the earlier skip's reason (by induction
on how many acts came before). -/
theorem skip_why {n : N} (hF : (liveOf X R τ obs).Fair) (hfirst : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1))
    (e : Env X R τ obs n) {Δt Δb : Nat} (te : TEnv X R τ obs n Δt Δb) :
    ∀ m i a pre j, pre.length = m → a.kind = 3 → pre ++ [a] <+: ((R n).st i).acts.toList → a ∉ pre → j < i →
      ((R n).st j).acts.toList <+: pre → pre ++ [a] <+: ((R n).st (j + 1)).acts.toList →
      VoteOk (R n).r0 ((R n).sn (j + 1)) (((R n).ev j).ctx ((R n).st j)) pre a →
      SkipWhy (tliveOf X R τ obs leader sent blk) Δt Δb n (τ n (j + 1)) a.slot.toNat := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro i a pre j hm hk hpi hn hj hpj hpj1 hok
  obtain ⟨_, hwhy⟩ := hok.skip hk
  have hai : a ∈ ((R n).st i).acts.toList := hpi.subset (by simp)
  have ha4 : 4 ≤ a.slot.toNat := by
    have := Run.skip_above e.ids (by have := e.three; omega) hai hk
    have := e.three; omega
  rcases hwhy with ⟨now, hc, tm, _, hfs, hdue, hnv, htm, hr0⟩ | ⟨s, hs, ⟨b, hbs, hsn⟩ | hss⟩
  · -- a deadline passed
    have hev : (R n).ev j = .tick now := by
      cases hej : (R n).ev j with
      | tick now' => rw [hej] at hc; simp [Event.ctx] at hc; rw [hc]
      | block => rw [hej] at hc; simp [Event.ctx] at hc
      | certificate => rw [hej] at hc; simp [Event.ctx] at hc
      | weigh => rw [hej] at hc; simp [Event.ctx] at hc
      | stall => rw [hej] at hc; simp [Event.ctx] at hc
    have htm' : tm ∈ ((R n).st j).timers.toList := htm
    have hr0' : ((R n).st j).root < tm.slot := hr0
    have hnv' : ¬ Voted tm.slot ((R n).st j).acts.toList := hnv
    obtain ⟨i', _, htmi, hT⟩ := fires_of_time te.time j now hev tm htm' hdue
    have hg : (R n).r0.slot < tm.slot := UInt64.lt_of_le_of_lt (Run.r0_le e.ids j) hr0'
    have h4 : 4 ≤ tm.slot.toNat := by have := UInt64.lt_iff_toNat_lt.mp hg; have := e.three; omega
    refine ⟨tm.slot.toNat, by rw [wstart_toNat hfirst h4, wstart_toNat hfirst ha4, hfs],
      Or.inl ⟨_, ⟨tm.ready.toNat, τ n i', ⟨i', tm, htmi, rfl, rfl, hg, Nat.le_refl _⟩, rfl⟩, hT, ?_⟩⟩
    rintro ⟨x, u, hx, hu, hxi, hxs⟩
    rw [e.votes] at hx
    obtain ⟨i2, a2, ha2, ho2, hi2⟩ := hx
    have hi2j : i2 ≤ j := by
      refine Nat.le_of_not_lt (fun hlt => ?_)
      have := e.mono (j + 1) i2 (by omega); omega
    have ha2' := (Run.acts_prefix e.ids hi2j).subset ha2
    obtain ⟨e1, e2, _⟩ := Paper.ofAct_eq ho2
    exact hnv' ⟨a2, ha2', UInt64.toNat_inj.mp (e1.symm.trans hxs), e2.mp hxi⟩
  · -- `SafeToNotar` of block `b`
    obtain ⟨⟨rep, hrep, hrs, hns⟩, ⟨v, hvp, hvs, hvk⟩, hnot⟩ := hsn
    have h4s : 4 ≤ s.toNat := four_of_first ha4 hs
    have hw : X.wstart s.toNat = X.wstart a.slot.toNat := by
      rw [wstart_toNat hfirst h4s, wstart_toNat hfirst ha4, hs]
    rcases hvk with hv1 | hv3
    · -- its vote in the slot was for another block
      obtain ⟨j', hj', x, notar, skip, total, hev', rfl⟩ := Run.rep_src (R n) hrep
      have hxs : x = s := hrs.trans hbs
      refine ⟨s.toNat, hw, Or.inr (Or.inr ⟨b.id, ⟨v.id, τ n (j + 1), ?_, ?_, Nat.le_refl _⟩, ?_⟩)⟩
      · intro ei
        apply hnot
        have : v = ⟨1, b.slot, b.id⟩ := by
          obtain ⟨vk, vs, vi⟩ := v
          simp only at hv1 hvs ei
          rw [hv1, hvs, ei]
        rw [← this]; exact hvp
      · have hv' : v ∈ ((R n).st (j + 1)).acts.toList := hpj1.subset (List.mem_append_left _ hvp)
        have := vote_of e.votes hv' (ofAct_one hv1)
        rw [hvs, hbs] at this; exact this
      · have hr := (rep_true te.pool j' x notar skip total hev').2 b.id hns
        have hle : τ n (j' + 1) ≤ τ n (j + 1) := e.mono _ _ (by omega)
        rw [hxs] at hr
        rcases hr with h2 | ⟨h3, h1⟩
        · exact Or.inl (Live.Seen.mono hF h2 hle)
        · exact Or.inr ⟨Live.Seen.mono hF h3 hle, Live.Seen.mono hF h1 hle⟩
    · -- its vote in the slot was a skip: that skip's reason
      have hvi : v ∈ ((R n).st i).acts.toList :=
        hpi.subset (List.mem_append_left _ hvp)
      obtain ⟨pv, hpv, hnv', hsrc⟩ := Run.act_src e.ids hvi
      rcases hsrc with h0 | ⟨jv, hjv, hv1', hv2', hok'⟩
      · exact absurd (skip_start h0 hv3) id
      have hpre : pre <+: ((R n).st i).acts.toList := (List.prefix_append pre [a]).trans hpi
      have hpvi : pv <+: ((R n).st i).acts.toList := (List.prefix_append pv [v]).trans hpv
      have hlen : pv.length < pre.length := by
        refine Nat.lt_of_not_le (fun hle => ?_)
        exact hnv' ((List.prefix_of_prefix_length_le hpre hpvi hle).subset hvp)
      have hjvj : jv ≤ j := by
        refine Nat.le_of_not_lt (fun hlt => ?_)
        have h1 : v ∈ ((R n).st (j + 1)).acts.toList := hpj1.subset (List.mem_append_left _ hvp)
        exact hnv' (hv1'.subset ((Run.acts_prefix e.ids (by omega : j + 1 ≤ jv)).subset h1))
      have hr := ih pv.length (hm ▸ hlen) i v pv jv rfl hv3 hpv hnv' hjv hv1' hv2' hok'
      obtain ⟨k', hk', hr⟩ := SkipWhy.mono hF (e.mono _ _ (by omega : jv + 1 ≤ j + 1)) hr
      refine ⟨k', ?_, hr⟩
      rw [hk', hvs, hbs]; exact hw
  · -- `SafeToSkip`
    obtain ⟨⟨rep, hrep, hrs, hst⟩, _⟩ := hss
    obtain ⟨j', hj', x, notar, skip, total, hev', rfl⟩ := Run.rep_src (R n) hrep
    have hxs : x = s := hrs
    have h4s : 4 ≤ s.toNat := four_of_first ha4 hs
    refine ⟨s.toNat, by rw [wstart_toNat hfirst h4s, wstart_toNat hfirst ha4, hs], Or.inr (Or.inl fun h0 => ?_)⟩
    have hr := (rep_true te.pool j' x notar skip total hev').1 hst h0
    rw [hxs] at hr
    exact Live.Seen.mono hF hr (e.mono _ _ (by omega))

/-- **A skip has a reason** (`THonest.skip`): a deadline of the window passed before the node voted in its
slot, or `SafeToSkip` or `SafeToNotar` of a slot of the window, by the time of the skip. -/
theorem voter_skip {n : N} (hF : (liveOf X R τ obs).Fair) (hfirst : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1))
    (e : Env X R τ obs n) {Δt Δb : Nat} (te : TEnv X R τ obs n Δt Δb) :
    ∀ k u, (Vote.skip k, u) ∈ X.votes n → SkipWhy (tliveOf X R τ obs leader sent blk) Δt Δb n u k := by
  intro k u hm
  have hm' := hm
  rw [e.votes] at hm'
  obtain ⟨i, a, ha, ho, hiu⟩ := hm'
  rcases ofAct_cases ho with ⟨_, e'⟩ | ⟨_, e'⟩ | ⟨k3, e'⟩ | ⟨_, e'⟩ | ⟨_, e'⟩ <;> cases e'
  obtain ⟨pre, hp, hn, hsrc⟩ := Run.act_src e.ids ha
  rcases hsrc with h0 | ⟨j, hj, h1, h2, hok⟩
  · exact absurd (skip_start h0 k3) id
  · exact SkipWhy.mono hF (Nat.le_trans (e.mono _ _ (by omega)) hiu)
      (skip_why hF hfirst e te pre.length i a pre j rfl k3 hp hn hj h1 h2 hok)

/-- **The rules of `THonest` that `Voter`'s code keeps**, for a correct node in surroundings as `Env` says:
where its deadlines come from (`arm`), and its votes to notarize (`held`) and notar-fallback votes (`nf`). -/
theorem voter_timed (hA : X.A1) (hC : X.Correct) (hF : (liveOf X R τ obs).Fair)
    (hfirst : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1)) {n : N} (hn : n ∈ X.nodes) (cn : X.correct n = true)
    (e : Env X R τ obs n) :
    let V := tliveOf X R τ obs leader sent blk
    (∀ k0 k r, V.armed n k0 k r → X.wstart k0 = X.wstart k ∧ k0 ≤ k ∧
      ((k0 = X.wstart k ∧ ∃ p, V.toLive.ReadyH n r k0 p) ∨ (∃ h, X.slotOf h = k0 ∧ V.toLive.FinH n r h) ∨
        k0 = X.slotOf X.genesis + 1)) ∧
    (∀ k h u, (Vote.notar k h, u) ∈ X.votes n → ∃ t, t ≤ u ∧ V.block n k t h) ∧
    (∀ k h u, (Vote.notarFallback k h, u) ∈ X.votes n →
      ∃ x u', (x, u') ∈ X.votes n ∧ u' ≤ u ∧ x.initial = true ∧ x.slot = k ∧ x ≠ .notar k h) :=
  ⟨voter_arm hA hC hF hn cn e.ids e.slots e.gslot e.genesis hfirst e.three,
    voter_held e.ids e.mono e.votes, voter_nf e.ids e.votes⟩

/-- **`Voter` keeps `THonest`**: a correct node running `Voter`, in surroundings as `Env` and `TEnv` say, keeps
every rule of `THonest` but two, the block producer's, taken here as given: `one` and `produce`. -/
theorem voter_thonest (hA : X.A1) (hC : X.Correct) (hF : (liveOf X R τ obs).Fair)
    (hfirst : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1)) {n : N} (hn : n ∈ X.nodes) (cn : X.correct n = true)
    (e : Env X R τ obs n) {Δt Δb : Nat} (te : TEnv X R τ obs n Δt Δb)
    (hone : ∀ k u h, leader k = n → sent k u h → h = blk k)
    (hprod : ∀ s r, X.first s = true → leader s = n → (tliveOf X R τ obs leader sent blk).FirstAt n r s →
      (liveOf X R τ obs).ReadyH n r s (X.parent (blk s)) ∧
      ∀ k, X.wstart k = s → X.slotOf (blk k) = k ∧ (s < k → X.parent (blk k) = blk (k - 1)) ∧
        (∃ u, u ≤ r + (k - s + 1) * Δb ∧ sent k u (blk k)) ∧ ∀ u, sent k u (blk k) → r + (k - s) * Δb ≤ u) :
    (tliveOf X R τ obs leader sent blk).THonest Δt Δb n where
  arm := voter_arm hA hC hF hn cn e.ids e.slots e.gslot e.genesis hfirst e.three
  notar := voter_notar hA hC hF hfirst hn cn e
  chain := voter_chain e.ids e.votes e.blocks hfirst
  held := voter_held e.ids e.mono e.votes
  enter := voter_enter hF e.ids e.mono e.slots e.votes e.gslot e.genesis hfirst
  skip := voter_skip hF hfirst e te
  nf := voter_nf e.ids e.votes
  final := voter_tryFinal e.ids e.slots e.votes e.gslot
  one := hone
  produce := hprod

/-- **Theorem 2 for a network of `Voter`s.** Every correct node runs `Voter` (in surroundings as `Env` and
`TEnv` say), and as a leader makes and sends its blocks as `THonest` says; the rest
is `theorem2`'s. Then every block the window's leader makes is final at every correct node: the node holds
final it or a block descending from it. -/
theorem voter_theorem2 (hA : X.A1) (hC : X.Correct) (hF : (liveOf X R τ obs).Fair)
    (hfirst : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1)) {Δ GST Δt Δb : Nat}
    (hT : (tliveOf X R τ obs leader sent blk).TFair Δ GST)
    (hE : ∀ n ∈ X.nodes, X.correct n = true → Env X R τ obs n)
    (hTE : ∀ n ∈ X.nodes, X.correct n = true → TEnv X R τ obs n Δt Δb)
    (hone : ∀ n ∈ X.nodes, X.correct n = true → ∀ k u h, leader k = n → sent k u h → h = blk k)
    (hprod : ∀ n ∈ X.nodes, X.correct n = true → ∀ s r, X.first s = true → leader s = n →
      (tliveOf X R τ obs leader sent blk).FirstAt n r s →
      (liveOf X R τ obs).ReadyH n r s (X.parent (blk s)) ∧
      ∀ k, X.wstart k = s → X.slotOf (blk k) = k ∧ (s < k → X.parent (blk k) = blk (k - 1)) ∧
        (∃ u, u ≤ r + (k - s + 1) * Δb ∧ sent k u (blk k)) ∧ ∀ u, sent k u (blk k) → r + (k - s) * Δb ≤ u)
    (hΔ : 2 * Δ < Δt) {s : Nat} (hs : X.first s = true) (hgen : X.slotOf X.genesis < s)
    (hℓ : leader s ∈ X.nodes) (cℓ : X.correct (leader s) = true)
    (hlead : ∀ k, X.wstart k = s → leader k = leader s)
    (hgst : ∀ v ∈ X.nodes, X.correct v = true → ∀ k0 k r, X.wstart k = s →
      (tliveOf X R τ obs leader sent blk).armed v k0 k r → GST ≤ r)
    (hrotor : ∀ k, X.wstart k = s → (tliveOf X R τ obs leader sent blk).Rotor Δ GST k)
    (hsB : s ≤ 18446744073709551615) :
    ∀ k, X.wstart k = s → ∀ w ∈ X.nodes, X.correct w = true →
      ∃ t b, (liveOf X R τ obs).FinH w t b ∧ X.Desc (blk k) b :=
  TLive.theorem2_live hA hC hF hT
    (fun v hv cv => voter_thonest hA hC hF hfirst hv cv (hE v hv cv) (hTE v hv cv)
      (hone v hv cv) (hprod v hv cv)) hΔ (voter_lcorrect hA hC hF hfirst hE) hs hgen hsB hℓ cℓ hlead hgst hrotor

end

end Voter.Stream
