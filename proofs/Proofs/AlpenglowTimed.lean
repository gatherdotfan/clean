import Proofs.AlpenglowProgress
import Proofs.VoterEvents

/-!
# A correct leader's blocks are finalized after GST: Theorem 2

`Proofs.AlpenglowProgress` proves that every correct node keeps going, with no claim that any block is
finalized. Here is the white paper's Theorem 2 (Section 3.2): let `ℓ` be a correct leader of a window
that starts at slot `s`; suppose no correct node set the timeouts of the window's slots before GST, and
Rotor succeeds for every slot of the window. Then every block `ℓ` makes in the window is finalized by
every correct node (`theorem2`): each correct node holds final the block, or a block descending from it
(Definition 14 counts a final block's ancestors final).

**Time.** Times are numbers (ms, say). `GST` is the global stabilization time and `Δ` the bound on
delivery after it. Before GST nothing is bounded.

**What a node sees** (`TLive`): `Live`'s Pools and timeouts, and also
* `block v k t h`: node `v` holds block `h` of slot `k` from time `t` (Blokstor's `Block` event);
* `leader k`, the leader of slot `k`, and `sent k u h`: slot `k`'s leader sent block `h` at time `u`;
* `blk k`: the block slot `k`'s leader makes (only what a correct leader does with it is assumed).

**What the network does after GST** (`TFair`):
* what a node holds it keeps holding;
* a certificate a correct node holds at `u` is held by every correct node by `max u GST + Δ`;
* a correct node holds a block of a correct leader's slot only if the leader sent it, at or before that
  time (blocks are signed).
And the theorem's own hypothesis, as the paper's: Rotor succeeds for each slot of the window (`Rotor`): a
block the leader sent at `u` reaches every correct node by `max u GST + Δ`.

**What a correct node does** (`THonest`), by Algorithms 1 to 3, with `Δtimeout` and `Δblock`:
* it sets the timeout of slot `k` (`armed v k0 k r`) for the slots of a window from a slot `k0` on, and
  the timeout then fires `Δtimeout + (k - k0 + 1) · Δblock` later (`TO`). It does so when it finds a parent
  ready for the window's first slot (`k0` that slot: Algorithm 1 line 15, Definition 17), or from the slot
  of a block it holds final (a window it never found ready), or from the slot after genesis (`arm`). The
  paper allows only the first; `Voter` and Agave's votor do all three (Agave: `initial_parent_ready` for
  the slot after the root, and `add_missing_parent_ready` for a final block's slot when no `ParentReady`
  of its window was seen), so the rule here allows them, and `theorem2` holds under it;
* `tryNotar` (Algorithm 2): holding a block with its parent ready (in a window's first slot) or its
  parent voted for in the slot before (later slots), it has voted in the slot by then, unless its root has
  passed the slot (`RootPast`: `Voter` and Agave's votor ignore blocks and certificates at or below the root);
* a vote to notarize a block past its window's first slot comes no earlier than its vote for the parent in
  the slot before (`chain`: Lemma 30's step, with time);
* it votes to notarize only a block it holds;
* it votes to skip a slot only in `trySkipWindow` (Algorithm 1): when a timeout of a slot of the window
  fires before it voted in that slot, or on `SafeToSkip` or `SafeToNotar` of a slot of the window
  (Definition 16). `SafeToNotar` is issued only after the node voted in the slot, not to notarize the
  block. Here that vote is one to notarize another block (by the event): when it is a skip instead, that
  skip of the window had a reason of its own, by then, and the rule asks for that one;
* a vote to notarize in a window's first slot is cast with a parent ready for it, or with a block final at
  or before the slot, the slots from it certified skipped (`enter`: `tryNotar`'s guard, with `Voter`'s and
  Agave's final-block departure);
* a notar-fallback vote follows a vote in the slot that was not for the block (`SafeToNotar`);
* `tryFinal` (Algorithm 2): holding a notarization certificate for a block it voted for, with no skip or
  fallback vote of its own in the slot, it votes to finalize the slot, unless its root has passed the slot;
* as a leader, it makes one block per slot, and from the first time it finds a parent ready for its
  window's first slot it sends block `k` of the window by `Δblock · (k - s + 1)` later, and not before
  `Δblock · (k - s)` later, the first built on that parent and each later one on the one before
  (Algorithm 3, its blocks paced by the slot time).
The layer-1 rules (`Fair`, and `X.Correct` for what votes rest on) are used as they are.

**The proof** (the paper's own). Let `r` be the first time the leader finds a parent `p` ready for `s`,
and `a = max r GST`. Each correct node finds `p` ready by `a + Δ` (the certificates are forwarded) and
holds block `k` by `a + (k - s + 1) · Δblock + Δ` (Rotor), so it votes to notarize it by then, unless it
skipped. It set its timeouts at a time `r'` at or after GST, and the leader then found a parent ready by
`r' + Δ`, so `r ≤ r' + Δ`. Timeouts set from the slot `s + i` of a final block come later still: the
block was sent at `r + i · Δblock` or after (the leader's pacing), and held by a correct node before it was
final. Timeouts set from the slot after genesis are those of the first window (`s` is past genesis, so
that is the found-ready case). So with `2 Δ < Δtimeout` every timeout of the window fires after the node's
vote. Take the first time a correct node skips a slot of the window: a timeout can't be why (the node
voted before it fired), nor `SafeToSkip` or `SafeToNotar` (the stake behind them needs a correct node
that skipped earlier, or a vote of its own for a block the leader didn't send). So no correct node skips the window;
each votes to notarize each block, and the fast-finalization certificates form (the correct nodes hold more
than four fifths of the stake).

**The root.** A node whose root passes a slot of the window owes no vote there. Its root is a block `b` final
at it, whose slot it voted in. If `b` is in the window, the node's vote in `b`'s slot (to notarize, before any
skip) goes down its votes to the slot (`chain`), so it voted there after all. If `b` is past the window, and
held final before any correct node skipped a slot of the window, then the window's blocks are ancestors of `b`
(`window_desc`: Lemmas 32 and 33 with the window's slots for the finalized block's, as no skip certificate
and no other certified block can come there before that skip), and every correct node holds `b` final
`Δ` later. So the theorem's conclusion is the block final, or a block descending from it final, at each correct
node. It can't be the block itself final, as a run shows: correct nodes `F` with 55% of the stake, correct
nodes `L` with 30%, byzantine nodes with 15%, slot times short beside `Δ`, all after GST. `F` gets the window's
blocks at once and votes for them; with the byzantine nodes' votes they are notarized (70%), but not fast
(80%), and only `F` votes to finalize them (55%, short of 60%). The next window's leader builds on the
notarized last block; its first block reaches `L`, with the certificates, before the window's blocks (each
within `Δ`), every node votes for it and it is fast-finalized. `L` takes it as its root and drops the
window's blocks when they come, at or below its root, as `Voter` and Agave do. No correct node ever holds a
window's block final by its own certificates, while each is the ancestor of a final block.

**The window is entered.** `theorem2` takes as given that some correct node finds a parent ready for the
window (`hreach`; the paper takes it from its Lemma 42). `theorem2_live` derives it (`entered`) when the
correct nodes also keep the layer-1 rules (`LCorrect`) up to a horizon at or past the window. Every correct
node gets to the window or past it (`Live.keeps_going`), by a timeout or a final block; a node can pass a
window by a final block of it with no `ParentReady` for its first slot, so that alone is not enough. But
either way there is a correct vote from the window on, and each such vote goes back, earlier in time, to a
correct node that found a parent ready for the window (`entered_of_vote`): a vote to notarize goes down to
its window's first slot, where it had a parent ready (`enter`); a parent ready for a later window is
certified from the window on, or the window's first slot is certified skipped, and either certificate has
an earlier correct vote behind it; a skip has a timeout set for a window found ready, `SafeToSkip` or
`SafeToNotar` behind it; and so on. `theorem2` keeps `hreach`, since without `LCorrect` nothing says a
correct node acts at all. `Proofs.VoterTimed` derives `arm`, `chain`, `held`, `enter`, `nf`,
`final` and (under its `TEnv`: the clock, and the vote service's reports) `skip` from `Voter`'s code; `Voter`'s deadlines are the timeouts here with
`Δtimeout = 400 ms` and `Δblock` its slot time (`Voter.Events.deadline_exact`), while no stall is noted.
-/

set_option linter.unusedSectionVars false

namespace Alpenglow.Safety

open Alpenglow

variable {N H : Type}

/-- Of the numbers with `P`, if there is one, a least. -/
theorem least (P : Nat → Prop) : ∀ n, P n → ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  have : ∀ n m, m ≤ n → P m → ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
    intro n
    induction n with
    | zero => intro m hm pm; exact ⟨m, pm, fun _ _ => by omega⟩
    | succ n ih =>
      intro m hm pm
      by_cases e : ∃ k, k ≤ n ∧ P k
      · obtain ⟨k, hk, pk⟩ := e
        exact ih k hk pk
      · exact ⟨m, pm, fun k pk => Nat.le_of_not_lt (fun hlt => e ⟨k, by omega, pk⟩)⟩
  exact fun n pn => this n n (Nat.le_refl _) pn

/-- What a node sees, with time: `Live`, and the blocks. -/
structure TLive (X : Net N H) extends Live X where
  /-- `v` holds block `h` of slot `k` from time `t`. -/
  block : N → Nat → Nat → H → Prop
  /-- The leader of each slot. -/
  leader : Nat → N
  /-- The leader of slot `k` sent block `h` at time `u`. -/
  sent : Nat → Nat → H → Prop
  /-- The block a slot's leader makes. -/
  blk : Nat → H
  /-- At time `r`, `v` set the timeout of slot `k`, its window found ready from slot `k0` on. -/
  armed : N → Nat → Nat → Nat → Prop

namespace TLive

variable {X : Net N H} (V : TLive X)

/-- `v` first finds a parent ready for slot `s` at time `r`. -/
def FirstAt (v : N) (r s : Nat) : Prop :=
  (∃ p, V.toLive.ReadyH v r s p) ∧ ∀ t p, V.toLive.ReadyH v t s p → r ≤ t

/-- Some correct node finds a parent ready for slot `s` (`theorem2`'s `hreach`). -/
def Entered (s : Nat) : Prop := ∃ v ∈ X.nodes, X.correct v = true ∧ ∃ t p, V.toLive.ReadyH v t s p

/-- `v`'s timeout of slot `k` fires at `T`: set at `r` for the slots from `k0` on, it fires
`Δtimeout + (k - k0 + 1) · Δblock` later (Algorithm 1, line 15, with `k0` the window's first slot). -/
def TO (Δt Δb : Nat) (v : N) (k T : Nat) : Prop :=
  ∃ k0 r, V.armed v k0 k r ∧ T = r + Δt + (k - k0 + 1) * Δb

/-- `SafeToSkip(k)` in `v`'s Pool at `u` (Definition 16), for every block. -/
def SkipEv (v : N) (u k : Nat) : Prop :=
  ∀ h0, V.toLive.Seen v u 2 (fun x => x = .skip k ∨ ∃ h, h ≠ h0 ∧ x = .notar k h)

/-- `SafeToNotar(k, h)` at `u` (Definition 16): `v` voted by `u` to notarize another block of slot `k`, and
its Pool shows the stake for `h`. (Definition 16 also allows a skip as the vote in the slot; a skip of the
window has a reason of its own, which `THonest.skip` asks for instead.) -/
def NotarEv (v : N) (u k : Nat) (h : H) : Prop :=
  (∃ h' u', h' ≠ h ∧ (Vote.notar k h', u') ∈ X.votes v ∧ u' ≤ u) ∧
    (V.toLive.Seen v u 2 (· = .notar k h) ∨
      (V.toLive.Seen v u 3 (fun x => x = .notar k h ∨ x = .skip k) ∧ V.toLive.Seen v u 1 (· = .notar k h)))

/-- By time `t`, `v` has moved past slot `k`: `k` is at or below the genesis block's slot, or `v` holds final, by
`t`, a block of slot `k` or later whose slot it voted in by `t`. A correct node takes such a block as its
root, and from then on ignores what comes for slots at or below it (Agave's votor does the same: blocks
and certificates at or below the root are dropped), so `tryNotar` and `tryFinal` are not owed there. -/
def RootPast (v : N) (t k : Nat) : Prop :=
  k ≤ X.slotOf X.genesis ∨ ∃ b t', t' ≤ t ∧ k ≤ X.slotOf b ∧ V.toLive.FinH v t' b ∧
    ∃ x u, (x, u) ∈ X.votes v ∧ u ≤ t ∧ x.initial = true ∧ x.slot = X.slotOf b

/-- Rotor succeeds for slot `k`: a block its leader sent at `u` reaches every correct node by
`max u GST + Δ`. -/
def Rotor (Δ GST k : Nat) : Prop :=
  ∀ u h, V.sent k u h → ∀ v ∈ X.nodes, X.correct v = true → V.block v k (max u GST + Δ) h

/-- What the network does, with time (see the module doc). -/
structure TFair (Δ GST : Nat) : Prop where
  bmono : ∀ v k t t' h, V.block v k t h → t ≤ t' → V.block v k t' h
  forward : ∀ v ∈ X.nodes, X.correct v = true → ∀ u (c : Cert H), V.held v u c →
    ∀ w ∈ X.nodes, X.correct w = true → V.held w (max u GST + Δ) c
  signed : ∀ v ∈ X.nodes, X.correct v = true → ∀ k t h, V.block v k t h → X.correct (V.leader k) = true →
    ∃ u, u ≤ t ∧ V.sent k u h

/-- What a correct node does, with time (see the module doc). -/
structure THonest (Δt Δb : Nat) (v : N) : Prop where
  arm : ∀ k0 k r, V.armed v k0 k r → X.wstart k0 = X.wstart k ∧ k0 ≤ k ∧
    ((k0 = X.wstart k ∧ ∃ p, V.toLive.ReadyH v r k0 p) ∨ (∃ h, X.slotOf h = k0 ∧ V.toLive.FinH v r h) ∨
      k0 = X.slotOf X.genesis + 1)
  notar : ∀ k t h, V.block v k t h →
    ((X.first k = true ∧ V.toLive.ReadyH v t k (X.parent h)) ∨
      (X.first k = false ∧ ∃ u, u ≤ t ∧ (Vote.notar (k - 1) (X.parent h), u) ∈ X.votes v)) →
    (∃ x u, (x, u) ∈ X.votes v ∧ u ≤ t ∧ x.initial = true ∧ x.slot = k) ∨ V.RootPast v t k
  chain : ∀ k h u, (Vote.notar k h, u) ∈ X.votes v → X.first k = false →
    ∃ u', u' ≤ u ∧ (Vote.notar (k - 1) (X.parent h), u') ∈ X.votes v
  held : ∀ k h u, (Vote.notar k h, u) ∈ X.votes v → ∃ t, t ≤ u ∧ V.block v k t h
  enter : ∀ k h u, (Vote.notar k h, u) ∈ X.votes v → X.first k = true →
    (∃ p, V.toLive.ReadyH v u k p) ∨
      ∃ b, V.toLive.FinH v u b ∧ X.slotOf b ≤ k ∧ ∀ i, X.slotOf b ≤ i → i < k → V.toLive.held v u (.skip i)
  skip : ∀ k u, (Vote.skip k, u) ∈ X.votes v → ∃ k', X.wstart k' = X.wstart k ∧
    ((∃ T, V.TO Δt Δb v k' T ∧ T ≤ u ∧ ¬ Live.VotedBy (X := X) v k' T) ∨ V.SkipEv v u k' ∨ ∃ h, V.NotarEv v u k' h)
  nf : ∀ k h u, (Vote.notarFallback k h, u) ∈ X.votes v →
    ∃ x u', (x, u') ∈ X.votes v ∧ u' ≤ u ∧ x.initial = true ∧ x.slot = k ∧ x ≠ .notar k h
  final : ∀ k h t, V.held v t (.notar k h) → (∃ u, u ≤ t ∧ (Vote.notar k h, u) ∈ X.votes v) →
    (∀ x u, (x, u) ∈ X.votes v → u ≤ t → x.slot = k → x.bad = false) →
    (∃ u, (Vote.final k, u) ∈ X.votes v) ∨ V.RootPast v t k
  one : ∀ k u h, V.leader k = v → V.sent k u h → h = V.blk k
  produce : ∀ s r, X.first s = true → V.leader s = v → V.FirstAt v r s →
    V.toLive.ReadyH v r s (X.parent (V.blk s)) ∧
    ∀ k, X.wstart k = s → X.slotOf (V.blk k) = k ∧ (s < k → X.parent (V.blk k) = V.blk (k - 1)) ∧
      (∃ u, u ≤ r + (k - s + 1) * Δb ∧ V.sent k u (V.blk k)) ∧ ∀ u, V.sent k u (V.blk k) → r + (k - s) * Δb ≤ u

variable {V} {Δ GST Δt Δb : Nat}

/-! ## Pools, with time -/

theorem ready_mono (hF : V.toLive.Fair) {v : N} {t t' w : Nat} {p : H} (hr : V.toLive.ReadyH v t w p) (ht : t ≤ t') :
    V.toLive.ReadyH v t' w p := by
  obtain ⟨hg, hl, hs⟩ := hr
  exact ⟨hg.imp id (fun h => h.mono hF ht), hl, fun i e1 e2 => hF.hmono _ _ _ _ (hs i e1 e2) ht⟩

/-- A parent a correct node finds ready at `t`, every correct node finds ready by `max t GST + Δ`. -/
theorem ready_fwd (hT : V.TFair Δ GST) {u v : N} (hu : u ∈ X.nodes) (cu : X.correct u = true)
    (hv : v ∈ X.nodes) (cv : X.correct v = true) {t w : Nat} {p : H} (hr : V.toLive.ReadyH u t w p) :
    V.toLive.ReadyH v (max t GST + Δ) w p := by
  obtain ⟨hg, hl, hs⟩ := hr
  refine ⟨hg.imp id (fun hn => ?_), hl, fun i e1 e2 => hT.forward u hu cu t _ (hs i e1 e2) v hv cv⟩
  rcases hn with hn | hn | hn
  · exact Or.inl (hT.forward u hu cu t _ hn v hv cv)
  · exact Or.inr (Or.inl (hT.forward u hu cu t _ hn v hv cv))
  · exact Or.inr (Or.inr (hT.forward u hu cu t _ hn v hv cv))

/-- What a correct node's Pool counts was cast before. -/
theorem seen_backed (hF : V.toLive.Fair) {v : N} {u q : Nat} {ok : Vote H → Prop} (h : V.toLive.Seen v u q ok) :
    X.Backed u q ok := by
  obtain ⟨S, hq, hS⟩ := h
  refine ⟨S, hq, fun n hn hs c => ?_⟩
  obtain ⟨x, ho, hok⟩ := hS n hn hs
  obtain ⟨x', u', hx, hu, e⟩ := hF.sound _ _ _ _ ho hn c
  subst e
  exact ⟨x', u', hx, hu, hok⟩

theorem backed_le {u q q' : Nat} {ok : Vote H → Prop} (hq : q' ≤ q) (h : X.Backed u q ok) : X.Backed u q' ok := by
  obtain ⟨S, h1, h2⟩ := h
  exact ⟨S, Nat.le_trans (Nat.mul_le_mul_right _ hq) h1, h2⟩

/-! ## Ancestry in the window, before any skip -/

/-- Lemma 30, with time: down a node's votes to notarize, from slot `k` to `k - d` in `k`'s window, each no
later than the one before, along the parent links. -/
theorem walk_down {v : N}
    (hch : ∀ k h u, (Vote.notar k h, u) ∈ X.votes v → X.first k = false →
      ∃ u', u' ≤ u ∧ (Vote.notar (k - 1) (X.parent h), u') ∈ X.votes v) :
    ∀ d k (h : H) u, (Vote.notar k h, u) ∈ X.votes v → X.wstart k + d ≤ k →
      ∃ h' u', u' ≤ u ∧ (Vote.notar (k - d) h', u') ∈ X.votes v ∧ X.Desc h' h ∧ (d = 0 → h' = h ∧ u' = u) := by
  intro d
  induction d with
  | zero => intro k h u hx _; exact ⟨h, u, Nat.le_refl _, by simpa using hx, .refl, fun _ => ⟨rfl, rfl⟩⟩
  | succ d ih =>
    intro k h u hx hk
    have hf : X.first k = false := by
      cases e : X.first k
      · rfl
      · have := Net.wstart_first (X := X) e; omega
    obtain ⟨u1, hu1, hx1⟩ := hch k h u hx hf
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hw : X.wstart (k' + 1) = X.wstart k' := Net.wstart_succ hf
    simp only [Nat.add_sub_cancel] at hx1
    obtain ⟨h', u', hu', hx', hd, _⟩ := ih k' (X.parent h) u1 hx1 (by omega)
    refine ⟨h', u', by omega, ?_, .up hd, fun e => by omega⟩
    rwa [show k' + 1 - (d + 1) = k' - d by omega]

/-- **The window's blocks are ancestors, before any skip.** Say correct nodes vote to notarize, in the window
starting at `s`, only the leader's blocks `blk k`, each built on the one before, and none skips a slot of the
window before `M`. Then every block certified (notarization or notar-fallback) by `M`, in a slot at or past
a slot `i` of the window, descends from `blk i`. As Lemmas 32 and 33 (`Net.descends`), with the window's
slots for the finalized block's: no skip certificate, no other block certified. Those hold here only before
`M`, so the walk down a correct node's votes keeps their times (`THonest.chain`). -/
theorem window_desc (hA : X.A1) (hC : X.Correct)
    (hch : ∀ n ∈ X.nodes, X.correct n = true → ∀ k h u, (Vote.notar k h, u) ∈ X.votes n → X.first k = false →
      ∃ u', u' ≤ u ∧ (Vote.notar (k - 1) (X.parent h), u') ∈ X.votes n)
    {s M i : Nat} {blk : Nat → H} (hgen : X.slotOf X.genesis < s)
    (only : ∀ n ∈ X.nodes, X.correct n = true → ∀ k h u, X.wstart k = s → (Vote.notar k h, u) ∈ X.votes n →
      h = blk k)
    (hblk : ∀ k, X.wstart k = s → X.slotOf (blk k) = k ∧ (s < k → X.parent (blk k) = blk (k - 1)))
    (hM : ∀ n ∈ X.nodes, X.correct n = true → ∀ k u, X.wstart k = s → (Vote.skip k, u) ∈ X.votes n → M ≤ u)
    (hi : X.wstart i = s) :
    ∀ m sl (h : H) t, sl < m → X.nfCert t sl h → t ≤ M → i ≤ sl → X.Desc (blk i) h := by
  have hsi : s ≤ i := hi ▸ Net.wstart_le i
  -- no skip certificate for a slot of the window by `M`
  have noCert : ∀ k t, X.wstart k = s → t ≤ M → ¬ X.skipCert t k := by
    intro k t hk ht hc
    obtain ⟨n, hn, cn, x, u, hx, hu, hok⟩ := X.someone hA hc (by decide)
    rcases hok with rfl | rfl
    · have := hM n hn cn k u hk hx; omega
    · obtain ⟨n', hn', cn', y, u', hy, hu', hok'⟩ :=
        X.someone hA ((hC n hn cn).sfStake k u hx (blk k)) (by decide)
      rcases hok' with rfl | ⟨h, hne, rfl⟩
      · have := hM n' hn' cn' k u' hk hy; omega
      · exact hne (only n' hn' cn' k h u' hk hy)
  -- the leader's blocks of the window are on one chain
  have up : ∀ d k, X.wstart k = s → i + d = k → X.Desc (blk i) (blk k) := by
    intro d
    induction d with
    | zero => intro k _ e; rw [← e, Nat.add_zero]; exact .refl
    | succ d ih =>
      intro k hk e
      have hk1 : X.wstart (k - 1) = s := by
        have := Net.wstart_between (X := X) (s := k) (w := k - 1) (by rw [hk]; omega) (by omega)
        rw [this, hk]
      have hp := (hblk k hk).2 (by omega)
      exact .up (by rw [hp]; exact ih (k - 1) hk1 (by omega))
  intro m
  induction m with
  | zero => intro _ _ _ h; omega
  | succ m ihs =>
    intro sl h t hsm hcert htM hle
    -- a correct node voted for `h` before `t`
    have voter : ∃ n ∈ X.nodes, X.correct n = true ∧ ∃ u, u < t ∧ (Vote.notar sl h, u) ∈ X.votes n := by
      obtain ⟨n, hn, c, x, u, hx, hu, hx'⟩ := X.someone hA hcert (by decide)
      rcases hx' with rfl | rfl
      · exact ⟨n, hn, c, u, hu, hx⟩
      · rcases (hC n hn c).nfStake sl h u hx with hb | ⟨_, hb⟩
        · obtain ⟨n', hn', cn', y, w, hy, hw, rfl⟩ := X.someone hA hb (by decide)
          exact ⟨n', hn', cn', w, by omega, hy⟩
        · obtain ⟨n', hn', cn', y, w, hy, hw, rfl⟩ := X.someone hA hb (by decide)
          exact ⟨n', hn', cn', w, by omega, hy⟩
    by_cases hw : X.wstart sl = s
    · -- in the window: the leader's block
      obtain ⟨n, hn, cn, u, _, hx⟩ := voter
      rw [only n hn cn sl h u hw hx]
      exact up (sl - i) sl hw (by omega)
    -- past the window: its first slot is past `i`
    have hws : X.wstart sl ≤ sl := Net.wstart_le sl
    have hpos : i < X.wstart sl := by
      refine Nat.lt_of_not_le (fun hc => hw ?_)
      have := Net.wstart_between (X := X) (s := sl) (w := i) hc hle
      rw [← this, hi]
    have hf : X.first (X.wstart sl) = true := Net.wstart_isFirst sl (by omega)
    -- by the time of a correct node's vote for `h`
    have inner : ∀ T u (v : N), u < T → u < t → v ∈ X.nodes → X.correct v = true →
        (Vote.notar sl h, u) ∈ X.votes v → X.Desc (blk i) h := by
      intro T
      induction T with
      | zero => intro _ _ h; omega
      | succ T iht =>
        intro u v hu hut hv cv hvote
        obtain ⟨h', u', hu', hvote', hd, hsame⟩ :=
          walk_down (hch v hv cv) (sl - X.wstart sl) sl h u hvote (by omega)
        rw [show sl - (sl - X.wstart sl) = X.wstart sl by omega] at hvote'
        rcases (hC v hv cv).ready _ _ _ hvote' hf with ⟨hg, hpl, hsk⟩ | ⟨b, hfb, hpb, hbs, hsk⟩
        · -- Definition 15: the parent certified, the slots between skipped, none of them the window's
          refine Net.Desc.trans (.up ?_) hd
          rcases Nat.lt_or_ge (X.slotOf (X.parent h')) i with hp | hp
          · exact (noCert i u' hi (by omega) (hsk i hp (by omega))).elim
          · rcases hg with hg | hg
            · rw [hg] at hp; omega
            · exact ihs _ _ _ (by omega) hg (by omega) hp
        · -- the departure: a block `b` final before, with the parent, in the first slot of `sl`'s window
          rcases Nat.eq_or_lt_of_le hbs with e | e
          · rcases Nat.eq_or_lt_of_le hws with e' | e'
            · -- `h` itself was final: go to a correct node's earlier vote for it
              obtain ⟨rfl, rfl⟩ := hsame (by omega)
              have hfb' : X.Finalized u' sl b := by rw [e, e'] at hfb; exact hfb
              have hb := Net.fin_nf hA hC hfb' hcert
              obtain ⟨m', hm', cm, w, hw', hvm⟩ := Net.fin_early hA hC hfb'
              rw [← hb] at hvm
              exact iht w m' (by omega) (by omega) hm' cm hvm
            · refine Net.Desc.trans (.up ?_) hd
              rw [← hpb]
              have hd' := ihs _ b u' (by omega) (Net.notar_nf (Net.fin_notar hfb)) (by omega) (by omega)
              exact hd'.parent (fun x => by have := (hblk i hi).1; rw [x] at this; omega)
          · exact (Net.fin_skip hA hC hfb (hsk _ (Nat.le_refl _) e)).elim
    obtain ⟨v, hv, cv, u, hu, hvote⟩ := voter
    exact inner (u + 1) u v (by omega) hu hv cv hvote

/-! ## Some correct node finds a parent ready for the window

`theorem2` asks that some correct node find a parent ready for `s` (`Entered`). It follows from the
layer-1 rules (`LCorrect`, up to a horizon at or past `s`) and `THonest` (`entered`). Every correct node
gets to `s` or past it (`Live.keeps_going`), by a timeout, which it votes in, or by a final block, whose
certificates have correct votes behind them; either way there is a correct node's vote in a slot from `s`
on. Each such vote goes back, earlier in time, to a correct node that found a parent ready for `s`
(`entered_of_vote`, by induction on the vote's time):
* a vote to notarize goes down the node's votes to its window's first slot (`chain`), where it was cast
  with a parent ready (`enter`): ready for `s`, or for a later window, whose parent is certified (its
  certificate has correct votes behind it, from `s` on and earlier) or before `s`, so that `s` is
  certified skipped (correct votes again); or with a block final at or before the slot and the slots
  from it certified skipped, which makes the final block ready for `s`, or has votes as before;
* a vote to skip has a reason (`skip`): a timeout of its window, set for a window found ready (as above),
  at a final block of it (its certificates), or after genesis (so `s` is the slot after genesis, ready
  from genesis); `SafeToSkip`, whose count has a correct vote behind it, cast before; or `SafeToNotar`,
  after a vote of the node's own to notarize;
* a notar-fallback vote follows a vote of the node's own in the slot (`nf`); a skip-fallback vote and a
  finalization vote have correct votes behind them, or the node's own vote to notarize (`X.Correct`). -/

/-- Down a correct node's votes to notarize, from slot `k` to its window's first slot, each no later. -/
theorem notar_wstart {v : N} (hv : V.THonest Δt Δb v) :
    ∀ k h u, (Vote.notar k h, u) ∈ X.votes v → ∃ h' u', u' ≤ u ∧ (Vote.notar (X.wstart k) h', u') ∈ X.votes v
  | 0, h, u, hm => ⟨h, u, Nat.le_refl _, hm⟩
  | k + 1, h, u, hm => by
    cases hf : X.first (k + 1)
    · obtain ⟨u', hu', hm'⟩ := hv.chain (k + 1) h u hm hf
      rw [Nat.add_sub_cancel] at hm'
      obtain ⟨h', u'', h1, h2⟩ := notar_wstart hv k _ u' hm'
      rw [Net.wstart_succ hf]
      exact ⟨h', u'', Nat.le_trans h1 hu', h2⟩
    · rw [Net.wstart_first hf]; exact ⟨h, u, Nat.le_refl _, hm⟩

/-- A certificate a correct node's Pool holds at `t`, of votes in slots from `s` on, has behind it a
correct node's vote from `s` on, cast before `t`. -/
theorem held_vote (hA : X.A1) (hF : V.toLive.Fair) {v : N} (hv : v ∈ X.nodes) (cv : X.correct v = true)
    {t s : Nat} {c : Cert H} (hc : V.toLive.held v t c) (hsl : ∀ x, c.ok x → s ≤ x.slot) :
    ∃ n ∈ X.nodes, X.correct n = true ∧ ∃ x u, (x, u) ∈ X.votes n ∧ u < t ∧ s ≤ x.slot := by
  obtain ⟨n, hn, cn, x, u, hx, hu, hok⟩ := X.someone hA (hF.sure v hv cv t c hc) (by cases c <;> simp [Cert.q])
  exact ⟨n, hn, cn, x, u, hx, hu, hsl x hok⟩

/-- So does a certificate that a block of slot `k`, from `s` on, may be built on. -/
theorem nf_vote (hA : X.A1) (hF : V.toLive.Fair) {v : N} (hv : v ∈ X.nodes) (cv : X.correct v = true)
    {t s k : Nat} {h : H} (hn : V.toLive.NfH v t k h) (hk : s ≤ k) :
    ∃ n ∈ X.nodes, X.correct n = true ∧ ∃ x u, (x, u) ∈ X.votes n ∧ u < t ∧ s ≤ x.slot := by
  rcases hn with hn | hn | hn
  · exact held_vote hA hF hv cv hn (fun x (e : x = .notar k h) => by subst e; exact hk)
  · exact held_vote hA hF hv cv hn
      (fun x (e : x = .notar k h ∨ x = .notarFallback k h) => by rcases e with e | e <;> subst e <;> exact hk)
  · exact held_vote hA hF hv cv hn (fun x (e : x = .notar k h) => by subst e; exact hk)

/-- **Every correct vote from `s` on goes back to a correct node that found a parent ready for `s`.** -/
theorem entered_of_vote (hA : X.A1) (hC : X.Correct) (hF : V.toLive.Fair)
    (hH : ∀ v ∈ X.nodes, X.correct v = true → V.THonest Δt Δb v) {s : Nat} (hs : X.first s = true)
    (hgen : X.slotOf X.genesis < s) :
    ∀ u n, n ∈ X.nodes → X.correct n = true → ∀ x, (x, u) ∈ X.votes n → s ≤ x.slot → V.Entered s := by
  suffices key : ∀ m u, u < m → ∀ n, n ∈ X.nodes → X.correct n = true → ∀ x, (x, u) ∈ X.votes n →
      s ≤ x.slot → V.Entered s from fun u => key (u + 1) u (Nat.lt_succ_self u)
  intro m
  induction m with
  | zero => intro u hu; exact absurd hu (Nat.not_lt_zero _)
  | succ m ih =>
  intro u hu
  -- what a correct node's Pool holds at `t ≤ u` goes back to votes before `u`
  have back : ∀ t, t ≤ u → (∃ n ∈ X.nodes, X.correct n = true ∧ ∃ x u', (x, u') ∈ X.votes n ∧ u' < t ∧
      s ≤ x.slot) → V.Entered s := by
    intro t ht ⟨n, hn, cn, x, u', hx, hu', hsl⟩
    exact ih u' (by omega) n hn cn x hx hsl
  have skipped : ∀ t, t ≤ u → ∀ v, v ∈ X.nodes → X.correct v = true → V.toLive.held v t (.skip s) →
      V.Entered s := fun t ht v hv cv hc => back t ht (held_vote hA hF hv cv hc
        (fun x (e : x = .skip s ∨ x = .skipFallback s) => by
          rcases e with e | e <;> subst e <;> exact Nat.le_refl _))
  -- a parent ready, at `t ≤ u`, for a window from `s` on
  have ready : ∀ t, t ≤ u → ∀ v, v ∈ X.nodes → X.correct v = true → ∀ w p, s ≤ w →
      V.toLive.ReadyH v t w p → V.Entered s := by
    intro t ht v hv cv w p hw hr
    rcases Nat.eq_or_lt_of_le hw with e | e
    · subst e; exact ⟨v, hv, cv, t, p, hr⟩
    · obtain ⟨hg, _, hsk⟩ := hr
      by_cases hp : s ≤ X.slotOf p
      · rcases hg with hg | hg
        · subst hg; exact absurd hp (by omega)
        · exact back t ht (nf_vote hA hF hv cv hg hp)
      · exact skipped t ht v hv cv (hsk s (by omega) e)
  -- a block final at or before a window's first slot `w`, the slots from it to `w` certified skipped
  have byfin : ∀ t, t ≤ u → ∀ v, v ∈ X.nodes → X.correct v = true → ∀ w b, s ≤ w → V.toLive.FinH v t b →
      X.slotOf b ≤ w → (∀ i, X.slotOf b ≤ i → i < w → V.toLive.held v t (.skip i)) → V.Entered s := by
    intro t ht v hv cv w b hw hb hbw hsk
    by_cases h1 : s ≤ X.slotOf b
    · exact back t ht (nf_vote hA hF hv cv hb.nf h1)
    · rcases Nat.eq_or_lt_of_le hw with e | e
      · subst e
        exact ⟨v, hv, cv, t, b, Or.inr hb.nf, by omega, fun i _ e2 => hsk i (by omega) e2⟩
      · exact skipped t ht v hv cv (hsk s (by omega) e)
  have hw : ∀ k, s ≤ k → s ≤ X.wstart k := fun k hk => by
    have := Net.wstart_mono (X := X) k hk; rwa [Net.wstart_first hs] at this
  -- a vote to notarize, at `u' ≤ u`
  have notar : ∀ n, n ∈ X.nodes → X.correct n = true → ∀ k h u', u' ≤ u → (Vote.notar k h, u') ∈ X.votes n →
      s ≤ k → V.Entered s := by
    intro n hn cn k h u' hu' hm hk
    obtain ⟨h', u'', hu'', hm'⟩ := notar_wstart (hH n hn cn) k h u' hm
    have hwf : X.first (X.wstart k) = true := Net.wstart_isFirst k (by have := hw k hk; omega)
    rcases (hH n hn cn).enter _ _ _ hm' hwf with ⟨p, hp⟩ | ⟨b, hb, hbw, hsk⟩
    · exact ready u'' (by omega) n hn cn _ p (hw k hk) hp
    · exact byfin u'' (by omega) n hn cn _ b (hw k hk) hb hbw hsk
  -- a vote to skip, at `u' ≤ u`
  have skip : ∀ n, n ∈ X.nodes → X.correct n = true → ∀ k u', u' ≤ u → (Vote.skip k, u') ∈ X.votes n →
      s ≤ k → V.Entered s := by
    intro n hn cn k u' hu' hm hk
    obtain ⟨k', hk', hwhy⟩ := (hH n hn cn).skip k u' hm
    have hk's : s ≤ X.wstart k' := by rw [hk']; exact hw k hk
    have hk's' : s ≤ k' := Nat.le_trans hk's (Net.wstart_le k')
    rcases hwhy with ⟨T, ⟨k0, r, harm, hT⟩, hTu, _⟩ | hev | ⟨_, ⟨h', u'', _, hm', hu''⟩, _⟩
    · obtain ⟨hw0, _, hwhy0⟩ := (hH n hn cn).arm k0 k' r harm
      have hr : r ≤ u := by
        generalize (k' - k0 + 1) * Δb = z at hT
        omega
      have hs0 : s ≤ k0 := by
        have := Net.wstart_le (X := X) k0
        omega
      rcases hwhy0 with ⟨_, p, hp⟩ | ⟨b, hb, hfb⟩ | e
      · exact ready r hr n hn cn k0 p hs0 hp
      · exact back r hr (nf_vote hA hF hn cn hfb.nf (by omega))
      · have : s = X.slotOf X.genesis + 1 := by omega
        exact ⟨n, hn, cn, 0, X.genesis, Or.inl rfl, by omega, fun i e1 e2 => absurd e2 (by omega)⟩
    · obtain ⟨n', hn', cn', x, u2, hx, hu2, hok⟩ := X.someone hA (seen_backed hF (hev X.genesis)) (by decide)
      exact ih u2 (by omega) n' hn' cn' x hx (by rcases hok with e | ⟨_, _, e⟩ <;> subst e <;> exact hk's')
    · exact notar n hn cn k' h' u'' (by omega) hm' hk's'
  intro n hn cn x hx hsx
  cases x with
  | notar k h => exact notar n hn cn k h u (Nat.le_refl _) hx hsx
  | skip k => exact skip n hn cn k u (Nat.le_refl _) hx hsx
  | notarFallback k h =>
    obtain ⟨y, u', hy, hu', hi, hsl, _⟩ := (hH n hn cn).nf k h u hx
    rcases Net.initial_cases hi hsl with ⟨h', e⟩ | e <;> subst e
    · exact notar n hn cn k h' u' hu' hy hsx
    · exact skip n hn cn k u' hu' hy hsx
  | skipFallback k =>
    obtain ⟨n', hn', cn', y, u2, hy, hu2, hok⟩ := X.someone hA ((hC n hn cn).sfStake k u hx X.genesis) (by decide)
    exact ih u2 (by omega) n' hn' cn' y hy (by rcases hok with e | ⟨_, _, e⟩ <;> subst e <;> exact hsx)
  | final k =>
    obtain ⟨h, u', hu', hm, _⟩ := (hC n hn cn).final k u hx
    exact notar n hn cn k h u' hu' hm hsx

/-- **Some correct node finds a parent ready for the window** (`theorem2`'s `hreach`), when the correct
nodes keep to the layer-1 rules up to a horizon at or past it (the paper's Lemma 42, as it uses it). -/
theorem entered (hA : X.A1) (hC : X.Correct) (hF : V.toLive.Fair) {B : Nat} (hL : V.toLive.LCorrect B)
    (hH : ∀ v ∈ X.nodes, X.correct v = true → V.THonest Δt Δb v) {s : Nat} (hs : X.first s = true)
    (hgen : X.slotOf X.genesis < s) (hsB : s ≤ B) : V.Entered s := by
  have h0 : 0 < X.st X.correct := by have := Net.st_correct hA; omega
  obtain ⟨v, hv, cv⟩ := X.sum_pos _ h0
  have back := entered_of_vote hA hC hF hH hs hgen
  have fin : ∀ t b, s ≤ X.slotOf b → V.toLive.FinH v t b → V.Entered s := fun t b hb hfb => by
    obtain ⟨n, hn, cn, x, u, hx, _, hsl⟩ := nf_vote hA hF hv cv hfb.nf hb
    exact back u n hn cn x hx hsl
  rcases Live.keeps_going hA hC hF hL s hsB v hv cv with ⟨k, t, hk, ht⟩ | ⟨b, t, hb, hfb⟩
  · rcases (hL v hv cv).tvote k t ht with ⟨x, u, hx, _, hsl⟩ | ⟨b, t', hb, hfb⟩
    · exact back u v hv cv x hx (by omega)
    · exact fin t' b (by omega) hfb
  · exact fin t b hb hfb

/-! ## Theorem 2 -/

/-- **Theorem 2.** Let the leader of the window starting at `s` (past genesis) be correct; suppose no
correct node set the window's timeouts before GST, Rotor succeeds for every slot of the window, and some correct node finds
a parent ready for `s`. With `2 Δ < Δtimeout`, every block the leader makes in the window is final at every
correct node: the node holds final it or a block descending from it (Definition 14 counts a final block's
ancestors final). -/
theorem theorem2 (hA : X.A1) (hC : X.Correct) (hF : V.toLive.Fair) (hT : V.TFair Δ GST)
    (hH : ∀ v ∈ X.nodes, X.correct v = true → V.THonest Δt Δb v) (hΔ : 2 * Δ < Δt)
    {s : Nat} (hs : X.first s = true) (hgen : X.slotOf X.genesis < s)
    (hℓ : V.leader s ∈ X.nodes) (cℓ : X.correct (V.leader s) = true)
    (hlead : ∀ k, X.wstart k = s → V.leader k = V.leader s)
    (hgst : ∀ v ∈ X.nodes, X.correct v = true → ∀ k0 k r, X.wstart k = s → V.armed v k0 k r → GST ≤ r)
    (hrotor : ∀ k, X.wstart k = s → V.Rotor Δ GST k)
    (hreach : ∃ v ∈ X.nodes, X.correct v = true ∧ ∃ t p, V.toLive.ReadyH v t s p) :
    ∀ k, X.wstart k = s → ∀ w ∈ X.nodes, X.correct w = true →
      ∃ t b, V.toLive.FinH w t b ∧ X.Desc (V.blk k) b := by
  classical
  -- the first time the leader finds a parent ready for `s`
  obtain ⟨v0, hv0, cv0, t0, p0, hp0⟩ := hreach
  obtain ⟨rl, ⟨pl, hpl⟩, hmin⟩ := least (fun r => ∃ p, V.toLive.ReadyH (V.leader s) r s p) _
    ⟨p0, ready_fwd hT hv0 cv0 hℓ cℓ hp0⟩
  have hfirst : V.FirstAt (V.leader s) rl s := ⟨⟨pl, hpl⟩, fun t p hp => hmin t ⟨p, hp⟩⟩
  obtain ⟨hpar, hprod⟩ := (hH _ hℓ cℓ).produce s rl hs rfl hfirst
  have win_le : ∀ k, X.wstart k = s → s ≤ k := fun k hk => hk ▸ Net.wstart_le k
  -- the time by which each correct node holds block `s + j`, and votes for it (if it skipped nothing)
  have Bmono : ∀ j j', j ≤ j' → max (rl + (j + 1) * Δb) GST ≤ max (rl + (j' + 1) * Δb) GST := by
    intro j j' h
    have : (j + 1) * Δb ≤ (j' + 1) * Δb := Nat.mul_le_mul_right _ (by omega)
    exact Nat.max_le.mpr ⟨Nat.le_trans (by omega) (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  -- a correct node votes to notarize, in the window, only the leader's block
  have only : ∀ n ∈ X.nodes, X.correct n = true → ∀ k h u, X.wstart k = s → (Vote.notar k h, u) ∈ X.votes n →
      h = V.blk k := by
    intro n hn cn k h u hk hx
    obtain ⟨t, _, hb⟩ := (hH n hn cn).held k h u hx
    have cl : X.correct (V.leader k) = true := by rw [hlead k hk]; exact cℓ
    obtain ⟨u', _, hs'⟩ := hT.signed n hn cn k t h hb cl
    exact (hH _ hℓ cℓ).one k u' h (hlead k hk) hs'
  -- every block reaches every correct node in time
  have arrive : ∀ j, X.wstart (s + j) = s → ∀ v ∈ X.nodes, X.correct v = true →
      V.block v (s + j) (max (rl + (j + 1) * Δb) GST + Δ) (V.blk (s + j)) := by
    intro j hk v hv cv
    obtain ⟨_, _, ⟨u, hu, hsent⟩, _⟩ := hprod _ hk
    rw [show s + j - s + 1 = j + 1 by omega] at hu
    refine hT.bmono v _ _ _ _ (hrotor _ hk u _ hsent v hv cv) ?_
    have h3 : max u GST ≤ max (rl + (j + 1) * Δb) GST :=
      Nat.max_le.mpr ⟨Nat.le_trans hu (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
    omega
  -- every correct node finds the leader's parent ready in time
  have ready : ∀ v ∈ X.nodes, X.correct v = true → V.toLive.ReadyH v (max rl GST + Δ) s (X.parent (V.blk s)) :=
    fun v hv cv => ready_fwd hT hℓ cℓ hv cv hpar
  -- and every timeout of the window fires after that: whether the window was found ready at its first
  -- slot, at a final block of it, or just after genesis
  have late : ∀ v ∈ X.nodes, X.correct v = true → ∀ j T, X.wstart (s + j) = s → V.TO Δt Δb v (s + j) T →
      max (rl + (j + 1) * Δb) GST + Δ < T := by
    intro v hv cv j T hk ⟨k0, r, hr, hT'⟩
    have hg := hgst v hv cv k0 _ r hk hr
    obtain ⟨hw0, hle, hwhy⟩ := (hH v hv cv).arm _ _ _ hr
    rw [hk] at hw0
    have hs0 : s ≤ k0 := hw0 ▸ Net.wstart_le k0
    have first : k0 = s → (∃ p, V.toLive.ReadyH v r s p) → max (rl + (j + 1) * Δb) GST + Δ < T := by
      intro e ⟨p, hp⟩
      have h4 := hmin (max r GST + Δ) ⟨p, ready_fwd hT hv cv hℓ cℓ hp⟩
      rw [e, show s + j - s + 1 = j + 1 by omega] at hT'
      subst hT'
      generalize (j + 1) * Δb = c
      have h5 : max r GST = r := Nat.max_eq_left hg
      have h6 : max (rl + c) GST ≤ r + Δ + c := Nat.max_le.mpr ⟨by omega, by omega⟩
      omega
    rcases hwhy with ⟨e, hp⟩ | ⟨h, hsl, hfin⟩ | e
    · rw [hk] at e
      exact first e (by rw [e] at hp; exact hp)
    · -- a final block `h` of slot `k0 = s + i`: a correct node voted for it before `r`, so it is the
      -- leader's, sent by `r` and not before `rl + i Δb`
      obtain ⟨i, rfl⟩ : ∃ i, k0 = s + i := ⟨k0 - s, by omega⟩
      have hb : X.Backed r 3 (· = Vote.notar (s + i) h) := by
        rcases hfin with hf | ⟨_, hn⟩
        · rw [hsl] at hf
          have := hF.sure v hv cv r _ hf
          exact backed_le (q := 4) (by decide) this
        · rw [hsl] at hn
          exact hF.sure v hv cv r _ hn
      obtain ⟨n', hn', cn', x, u', hx, hu', rfl⟩ := X.someone hA hb (by decide)
      obtain ⟨t1, ht1, hb1⟩ := (hH n' hn' cn').held _ _ _ hx
      have cl : X.correct (V.leader (s + i)) = true := by rw [hlead _ hw0]; exact cℓ
      obtain ⟨u1, hu1, hs1⟩ := hT.signed n' hn' cn' _ t1 h hb1 cl
      have e := (hH _ hℓ cℓ).one _ u1 h (hlead _ hw0) hs1
      subst e
      obtain ⟨_, _, _, hpace⟩ := hprod _ hw0
      have hp1 := hpace u1 hs1
      rw [show s + i - s = i by omega] at hp1
      rw [show s + j - (s + i) + 1 = j - i + 1 by omega] at hT'
      subst hT'
      have e3 : (j + 1) * Δb = i * Δb + (j - i + 1) * Δb := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [e3]
      generalize (j - i + 1) * Δb = c
      generalize i * Δb = d at hp1
      have h6 : max (rl + (d + c)) GST ≤ r + c := Nat.max_le.mpr ⟨by omega, by omega⟩
      omega
    · -- just after genesis: the window's first slot, the genesis block ready for it at once
      have e2 : k0 = s := by omega
      refine first e2 ⟨X.genesis, Or.inl rfl, by omega, fun i h1 h2 => absurd h2 (by omega)⟩
  -- a vote in a slot of the window, if no skip comes before `M`, is for the leader's block
  have settle : ∀ M, (∀ n ∈ X.nodes, X.correct n = true → ∀ k u, X.wstart k = s → (Vote.skip k, u) ∈ X.votes n → M ≤ u) →
      ∀ k t v, v ∈ X.nodes → X.correct v = true → X.wstart k = s → t < M →
      (∃ x u, (x, u) ∈ X.votes v ∧ u ≤ t ∧ x.initial = true ∧ x.slot = k) →
      ∃ u, u ≤ t ∧ (Vote.notar k (V.blk k), u) ∈ X.votes v := by
    intro M hM k t v hv cv hk ht ⟨x, u, hx, hu, hi, hsl⟩
    rcases Net.initial_cases hi hsl with ⟨h, rfl⟩ | rfl
    · have := only v hv cv k h u hk hx
      subst this
      exact ⟨u, hu, hx⟩
    · have := hM v hv cv k u hk hx
      omega
  intro k hk w hw cw
  obtain ⟨j, rfl⟩ : ∃ j, k = s + j := ⟨k - s, by have := win_le k hk; omega⟩
  -- first, a correct node may hold final, before any correct node skips a slot of the window, a block past
  -- the window: the window's blocks are its ancestors, and every correct node holds it final in turn
  by_cases hfar : ∃ v ∈ X.nodes, X.correct v = true ∧ ∃ t' b, V.toLive.FinH v t' b ∧
      (∀ k, X.wstart k = s → k < X.slotOf b) ∧
      ∀ n ∈ X.nodes, X.correct n = true → ∀ k u, X.wstart k = s → (Vote.skip k, u) ∈ X.votes n → t' ≤ u
  · obtain ⟨v, hv, cv, t', b, hfin, hpast, hsk⟩ := hfar
    have hfb : X.Finalized t' (X.slotOf b) b := by
      rcases hfin with h1 | ⟨h1, h2⟩
      · exact Or.inl (hF.sure v hv cv t' _ h1)
      · exact Or.inr ⟨hF.sure v hv cv t' _ h1, hF.sure v hv cv t' _ h2⟩
    have hd := window_desc hA hC (fun n hn cn => (hH n hn cn).chain) hgen only
      (fun k hk => ⟨(hprod k hk).1, (hprod k hk).2.1⟩) hsk hk (X.slotOf b + 1) _ b t' (by omega)
      (Net.notar_nf (Net.fin_notar hfb)) (Nat.le_refl _) (Nat.le_of_lt (hpast _ hk))
    have fwd : ∀ c, V.toLive.held v t' c → V.toLive.held w (max t' GST + Δ) c :=
      fun c h => hT.forward v hv cv t' c h w hw cw
    refine ⟨max t' GST + Δ, b, ?_, hd⟩
    rcases hfin with h1 | ⟨h1, h2⟩
    · exact Or.inl (fwd _ h1)
    · exact Or.inr ⟨fwd _ h1, fwd _ h2⟩
  -- else `tryNotar` at once, in the window, before `M`: a node whose root passed the slot did so at a block of
  -- the window whose slot it voted in, so (by the votes down to it) it voted in the slot
  have notar : ∀ M, (∀ n ∈ X.nodes, X.correct n = true → ∀ k u, X.wstart k = s → (Vote.skip k, u) ∈ X.votes n → M ≤ u) →
      ∀ v ∈ X.nodes, X.correct v = true → ∀ k t h, X.wstart k = s → t < M → V.block v k t h →
      ((X.first k = true ∧ V.toLive.ReadyH v t k (X.parent h)) ∨
        (X.first k = false ∧ ∃ u, u ≤ t ∧ (Vote.notar (k - 1) (X.parent h), u) ∈ X.votes v)) →
      ∃ x u, (x, u) ∈ X.votes v ∧ u ≤ t ∧ x.initial = true ∧ x.slot = k := by
    intro M hM v hv cv k t h hk htM hb hc
    rcases (hH v hv cv).notar k t h hb hc with h1 | hr
    · exact h1
    rcases hr with hr | ⟨b, t', ht', hkb, hfin, x, u, hx, hu, hi, hsl⟩
    · exact absurd hr (by have := win_le k hk; omega)
    have hsk : s ≤ k := win_le k hk
    by_cases hwb : X.wstart (X.slotOf b) = s
    · rcases Net.initial_cases hi hsl with ⟨h2, rfl⟩ | rfl
      · have hd : X.wstart (X.slotOf b) + (X.slotOf b - k) ≤ X.slotOf b := by rw [hwb]; omega
        obtain ⟨h', u', hu', hx', _, _⟩ := walk_down (hH v hv cv).chain (X.slotOf b - k) (X.slotOf b) h2 u hx hd
        rw [show X.slotOf b - (X.slotOf b - k) = k by omega] at hx'
        exact ⟨_, u', hx', by omega, rfl, rfl⟩
      · have := hM v hv cv _ u hwb hx; omega
    · exfalso
      refine hfar ⟨v, hv, cv, t', b, hfin, fun k' hk' => Nat.lt_of_not_le (fun hc => hwb ?_),
        fun n hn cn k' u' hk' hx' => ?_⟩
      · have h1 : X.wstart k' ≤ X.slotOf b := by omega
        have := Net.wstart_between (X := X) (s := k') (w := X.slotOf b) h1 hc
        rw [this, hk']
      · have := hM n hn cn k' u' hk' hx'; omega
  -- so, if no skip comes before `M`, each correct node votes for each block by its time
  have votes_by : ∀ M, (∀ n ∈ X.nodes, X.correct n = true → ∀ k u, X.wstart k = s → (Vote.skip k, u) ∈ X.votes n → M ≤ u) →
      ∀ j, X.wstart (s + j) = s → max (rl + (j + 1) * Δb) GST + Δ < M → ∀ v ∈ X.nodes, X.correct v = true →
      ∃ u, u ≤ max (rl + (j + 1) * Δb) GST + Δ ∧ (Vote.notar (s + j) (V.blk (s + j)), u) ∈ X.votes v := by
    intro M hM j
    induction j with
    | zero =>
      intro hw ht v hv cv
      have hr : V.toLive.ReadyH v (max (rl + (0 + 1) * Δb) GST + Δ) (s + 0) (X.parent (V.blk (s + 0))) := by
        refine ready_mono hF (ready v hv cv) ?_
        have : max rl GST ≤ max (rl + (0 + 1) * Δb) GST :=
          Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
        omega
      exact settle M hM _ _ v hv cv hw ht (notar M hM v hv cv _ _ _ hw ht (arrive 0 hw v hv cv) (Or.inl ⟨hs, hr⟩))
    | succ j ih =>
      intro hw ht v hv cv
      have hk1 : X.wstart (s + j) = s := by
        have := Net.wstart_between (X := X) (s := s + (j + 1)) (w := s + j) (by rw [hw]; omega) (by omega)
        rw [this, hw]
      have hB := Bmono j (j + 1) (by omega)
      obtain ⟨u0, hu0, hx0⟩ := ih hk1 (by omega) v hv cv
      have hf : X.first (s + (j + 1)) = false := by
        cases ef : X.first (s + (j + 1))
        · rfl
        · have := Net.wstart_first ef
          rw [hw] at this
          omega
      obtain ⟨_, hpar', _⟩ := hprod _ hw
      have hp : X.parent (V.blk (s + (j + 1))) = V.blk (s + j) := by
        have := hpar' (by omega)
        rwa [show s + (j + 1) - 1 = s + j by omega] at this
      refine settle M hM _ _ v hv cv hw ht (notar M hM v hv cv _ _ _ hw ht (arrive (j + 1) hw v hv cv)
        (Or.inr ⟨hf, u0, by omega, ?_⟩))
      rw [hp, show s + (j + 1) - 1 = s + j by omega]
      exact hx0
  -- no correct node skips a slot of the window: take the first time one does
  have noSkip : ∀ n ∈ X.nodes, X.correct n = true → ∀ k u, X.wstart k = s → (Vote.skip k, u) ∉ X.votes n := by
    intro n hn cn k u hk hx
    obtain ⟨u0, ⟨v, hv, cv, k, hk, hx⟩, hmin0⟩ := least
      (fun u => ∃ v ∈ X.nodes, X.correct v = true ∧ ∃ k, X.wstart k = s ∧ (Vote.skip k, u) ∈ X.votes v) u
      ⟨n, hn, cn, k, hk, hx⟩
    have hM : ∀ n ∈ X.nodes, X.correct n = true → ∀ k u, X.wstart k = s → (Vote.skip k, u) ∈ X.votes n → u0 ≤ u :=
      fun n hn cn k u hk hx => hmin0 u ⟨n, hn, cn, k, hk, hx⟩
    obtain ⟨k', hk', hwhy⟩ := (hH v hv cv).skip k u0 hx
    rw [hk] at hk'
    obtain ⟨j, rfl⟩ : ∃ j, k' = s + j := ⟨k' - s, by have := win_le k' hk'; omega⟩
    rcases hwhy with ⟨T, hTO, hTu, hnv⟩ | hse | ⟨h, ⟨h', u', hne, hx', _⟩, hst⟩
    · -- a timeout: the node voted in the slot before it fired
      have hl := late v hv cv j T hk' hTO
      obtain ⟨u1, hu1, hx1⟩ := votes_by u0 hM j hk' (by omega) v hv cv
      exact hnv ⟨_, u1, hx1, by omega, rfl, rfl⟩
    · -- `SafeToSkip`: a correct node skipped earlier, or voted for a block the leader did not send
      obtain ⟨n', hn', cn', x, u', hx', hu', hok⟩ := X.someone hA (seen_backed hF (hse (V.blk (s + j)))) (by decide)
      rcases hok with rfl | ⟨h, hne, rfl⟩
      · have := hM n' hn' cn' _ u' hk' hx'
        omega
      · exact hne (only n' hn' cn' _ h u' hk' hx')
    · -- `SafeToNotar`: the stake makes `h` the leader's block, but the node voted for another block
      have hb1 : X.Backed u0 1 (· = Vote.notar (s + j) h) := by
        rcases hst with h2 | ⟨_, h1⟩
        · exact backed_le (by decide) (seen_backed hF h2)
        · exact seen_backed hF h1
      obtain ⟨n', hn', cn', y, u2, hy, _, rfl⟩ := X.someone hA hb1 (by decide)
      have e := only n' hn' cn' _ h u2 hk' hy
      subst e
      exact hne (only v hv cv _ h' u' hk' hx')
  -- so each correct node votes to notarize each block of the window
  have voted : ∀ j, X.wstart (s + j) = s → ∀ v ∈ X.nodes, X.correct v = true →
      ∃ u, (Vote.notar (s + j) (V.blk (s + j)), u) ∈ X.votes v := by
    intro j hk v hv cv
    obtain ⟨u, _, hx⟩ := votes_by (max (rl + (j + 1) * Δb) GST + Δ + 1)
      (fun n hn cn k u hk hx => absurd hx (noSkip n hn cn k u hk)) j hk (by omega) v hv cv
    exact ⟨u, hx⟩
  -- every correct node voted for the block, so the fast-finalization certificate forms at every correct node
  obtain ⟨t1, ht1⟩ := Live.all_held_any (c := .fast (s + j) (V.blk (s + j))) hA hF
    (fun n hn cn => by obtain ⟨u, hx⟩ := voted j hk n hn cn; exact ⟨_, u, hx, rfl⟩) w hw cw
  obtain ⟨hsl, _, _, _⟩ := hprod _ hk
  exact ⟨t1, V.blk (s + j), Or.inl (by rw [hsl]; exact ht1), .refl⟩

/-- **Theorem 2, the window found ready by some correct node as the rules make it.** `theorem2` with its
`hreach` derived (`entered`), when the correct nodes keep to the layer-1 rules (`LCorrect`) up to a horizon
`B` at or past `s`. `theorem2` itself keeps `hreach`: its other hypotheses say only how nodes react, not
that they act at all (with no correct node ever setting a timeout or voting, all of them hold and no block
is final), and `LCorrect` is what makes every correct node go on. -/
theorem theorem2_live (hA : X.A1) (hC : X.Correct) (hF : V.toLive.Fair) (hT : V.TFair Δ GST)
    (hH : ∀ v ∈ X.nodes, X.correct v = true → V.THonest Δt Δb v) (hΔ : 2 * Δ < Δt)
    {B : Nat} (hL : V.toLive.LCorrect B)
    {s : Nat} (hs : X.first s = true) (hgen : X.slotOf X.genesis < s) (hsB : s ≤ B)
    (hℓ : V.leader s ∈ X.nodes) (cℓ : X.correct (V.leader s) = true)
    (hlead : ∀ k, X.wstart k = s → V.leader k = V.leader s)
    (hgst : ∀ v ∈ X.nodes, X.correct v = true → ∀ k0 k r, X.wstart k = s → V.armed v k0 k r → GST ≤ r)
    (hrotor : ∀ k, X.wstart k = s → V.Rotor Δ GST k) :
    ∀ k, X.wstart k = s → ∀ w ∈ X.nodes, X.correct w = true →
      ∃ t b, V.toLive.FinH w t b ∧ X.Desc (V.blk k) b :=
  theorem2 hA hC hF hT hH hΔ hs hgen hℓ cℓ hlead hgst hrotor (entered hA hC hF hL hH hs hgen hsB)

end TLive

end Alpenglow.Safety

/-! ## The hypotheses hold together

A check that `theorem2` is not true for want of a network to apply to: one correct node, holding all the
stake, leads every slot; slots from 1 on are one window, built on the genesis block `0`. It sends block `k`
of slot `k` at time `2 k`, which it holds from then on; it votes to notarize it then and to finalize the
slot just after. Its Pool holds a vote from the time after it was cast, and a certificate once the votes
for it are there. It finds the genesis block ready for slot 1 at time 0 and sets the timeouts then.
GST is 0, Δ is 0, Δtimeout is 1 ms and Δblock 2 ms. Every hypothesis of `theorem2_live` holds of it, with
the horizon at slot 4 (the node sets the timeouts of slots 1 to 4), and each block of the window is final at
the node. -/

namespace Alpenglow.Safety.TWitness

open Alpenglow Alpenglow.Safety

/-- Block `k` is in slot `k`, built on `k - 1`; the genesis block is `0`; slot 1 opens the only window. -/
def net : Net Unit Nat where
  nodes := [()]
  stake := fun _ => 1
  correct := fun _ => true
  votes := fun _ => ⟨fun p => ∃ k, 1 ≤ k ∧ (p = (Vote.notar k k, 2 * k) ∨ p = (Vote.final k, 2 * k + 1))⟩
  slotOf := id
  parent := fun h => h - 1
  genesis := 0
  first := fun k => k == 1

theorem mem_votes {n : Unit} {x : Vote Nat} {u : Nat} :
    (x, u) ∈ net.votes n ↔ ∃ k, 1 ≤ k ∧ ((x = .notar k k ∧ u = 2 * k) ∨ (x = .final k ∧ u = 2 * k + 1)) := by
  show (∃ k, 1 ≤ k ∧ ((x, u) = (Vote.notar k k, 2 * k) ∨ (x, u) = (Vote.final k, 2 * k + 1))) ↔ _
  simp only [Prod.mk.injEq]

theorem st_all (S : Unit → Bool) : net.st S = if S () = true then 1 else 0 := by
  cases e : S () <;> simp [Net.st, Net.sum, net, e]

theorem total : net.total = 1 := by simp [Net.total, st_all]

theorem node : () ∈ net.nodes := List.mem_singleton.mpr rfl

theorem a1 : net.A1 := by
  show 5 * net.st _ < net.total
  rw [total, st_all]; simp [net]

theorem ws : ∀ k, 1 ≤ k → net.wstart k = 1
  | 0, h => absurd h (by omega)
  | 1, _ => rfl
  | k + 2, _ => by
    rw [Net.wstart_succ (by show (k + 2 == 1) = false; simp)]
    exact ws (k + 1) (by omega)

theorem ws_pos {k : Nat} (h : net.wstart k = 1) : 1 ≤ k := by
  have := Net.wstart_le (X := net) k; omega

theorem correct : net.Correct := by
  intro n _ _
  exact {
    one := by
      intro x t y u hx hy hix hiy hs
      obtain ⟨k, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := mem_votes.mp hx
      · obtain ⟨k', _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := mem_votes.mp hy
        · simp only [Vote.slot] at hs; subst hs; rfl
        · cases hiy
      · cases hix
    finalAlone := by
      intro s t y u _ hy _
      obtain ⟨k, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := mem_votes.mp hy <;> rfl
    above := by
      intro s h t hm
      obtain ⟨k, hk, ⟨e, _⟩ | ⟨e, _⟩⟩ := mem_votes.mp hm
      · simp only [Vote.notar.injEq] at e
        obtain ⟨e1, e2⟩ := e
        subst e2; subst e1
        show 0 < s; omega
      · cases e
    notarSlot := by
      intro s h t hm
      obtain ⟨k, _, ⟨e, _⟩ | ⟨e, _⟩⟩ := mem_votes.mp hm
      · simp only [Vote.notar.injEq] at e
        obtain ⟨e1, e2⟩ := e
        subst e2; subst e1
        rfl
      · cases e
    final := by
      intro s t hf
      obtain ⟨k, hk, ⟨e, _⟩ | ⟨e, rfl⟩⟩ := mem_votes.mp hf
      · cases e
      · simp only [Vote.final.injEq] at e
        subst e
        refine ⟨s, 2 * s, by omega, mem_votes.mpr ⟨s, hk, Or.inl ⟨rfl, rfl⟩⟩,
          fun _ => true, by rw [total, st_all]; simp, fun n _ _ _ => ?_⟩
        exact ⟨.notar s s, 2 * s, mem_votes.mpr ⟨s, hk, Or.inl ⟨rfl, rfl⟩⟩, by omega, rfl⟩
    chain := by
      intro s h t hm hf
      obtain ⟨k, hk, ⟨e, _⟩ | ⟨e, _⟩⟩ := mem_votes.mp hm
      · simp only [Vote.notar.injEq] at e
        obtain ⟨e1, e2⟩ := e
        subst e2; subst e1
        have : s ≠ 1 := fun e => by subst e; cases hf
        exact ⟨2 * (s - 1), mem_votes.mpr ⟨s - 1, by omega, Or.inl ⟨rfl, rfl⟩⟩⟩
      · cases e
    ready := by
      intro s h t hm hf
      obtain ⟨k, hk, ⟨e, _⟩ | ⟨e, _⟩⟩ := mem_votes.mp hm
      · simp only [Vote.notar.injEq] at e
        obtain ⟨e1, e2⟩ := e
        subst e2; subst e1
        have : s = 1 := by simpa [net] using hf
        subst this
        exact Or.inl ⟨Or.inl rfl, show 0 < 1 by decide, fun k h1 h2 => absurd h2 (by show ¬ k < 1; omega)⟩
      · cases e
    nfStake := by
      intro s h t hm
      obtain ⟨_, _, ⟨e, _⟩ | ⟨e, _⟩⟩ := mem_votes.mp hm <;> cases e
    nfParent := by
      intro s h t hm
      obtain ⟨_, _, ⟨e, _⟩ | ⟨e, _⟩⟩ := mem_votes.mp hm <;> cases e
    sfStake := by
      intro s t hm
      obtain ⟨_, _, ⟨e, _⟩ | ⟨e, _⟩⟩ := mem_votes.mp hm <;> cases e }

/-- The Pool holds a vote from the time after it was cast, and a certificate once its votes are there. The
node holds block `k` from `2 k`, which is when it sent it; it set the window's timeouts at 0. -/
def live : TLive net where
  obs := fun _ t n x => ∃ u, (x, u) ∈ net.votes n ∧ u < t
  held := fun _ t c => ∃ S : Unit → Bool, c.q * net.total ≤ 5 * net.st S ∧
    ∀ n ∈ net.nodes, S n = true → ∃ x, (∃ u, (x, u) ∈ net.votes n ∧ u < t) ∧ c.ok x
  timeout := fun _ k r => 1 ≤ k ∧ k ≤ 4 ∧ r = 0
  block := fun _ k t h => 1 ≤ k ∧ h = k ∧ 2 * k ≤ t
  leader := fun _ => ()
  sent := fun k u h => 1 ≤ k ∧ h = k ∧ u = 2 * k
  blk := id
  armed := fun _ k0 k r => 1 ≤ k ∧ k ≤ 4 ∧ k0 = 1 ∧ r = 0

theorem fair : live.toLive.Fair where
  mono := fun _ _ _ _ _ ⟨u, hm, hu⟩ h => ⟨u, hm, by omega⟩
  hmono := fun _ _ _ _ ⟨S, hq, hS⟩ h => ⟨S, hq, fun n hn hs => by
    obtain ⟨x, ⟨u, hm, hu⟩, hok⟩ := hS n hn hs
    exact ⟨x, ⟨u, hm, by omega⟩, hok⟩⟩
  sound := fun _ _ _ x ⟨u, hm, hu⟩ _ _ => ⟨x, u, hm, hu, rfl⟩
  deliver := fun _ _ _ _ _ _ _ u hm => ⟨u + 1, u, hm, by omega⟩
  form := fun _ _ _ _ _ h => h
  sure := fun _ _ _ _ _ ⟨S, hq, hS⟩ => ⟨S, hq, fun n hn hs _ => by
    obtain ⟨x, ⟨u, hm, hu⟩, hok⟩ := hS n hn hs
    exact ⟨x, u, hm, hu, hok⟩⟩
  forward := fun _ _ _ t _ h _ _ _ => ⟨t, h⟩

theorem tfair : live.TFair 0 0 where
  bmono := fun _ _ _ _ _ ⟨h1, h2, h3⟩ h => ⟨h1, h2, by omega⟩
  forward := fun _ _ _ u _ ⟨S, hq, hS⟩ _ _ _ => ⟨S, hq, fun n hn hs => by
    obtain ⟨x, ⟨u', hm, hu⟩, hok⟩ := hS n hn hs
    exact ⟨x, ⟨u', hm, Nat.lt_of_lt_of_le hu (Nat.le_add_right_of_le (Nat.le_max_left _ _))⟩, hok⟩⟩
  signed := fun _ _ _ k _ h ⟨h1, h2, h3⟩ _ => ⟨2 * k, h3, h1, h2, rfl⟩

theorem rotor (k : Nat) : live.Rotor 0 0 k := fun u _ ⟨h1, h2, h3⟩ _ _ _ =>
  ⟨h1, h2, by subst h3; exact Nat.le_add_right_of_le (Nat.le_max_left _ _)⟩

/-- The node finds the genesis block ready for slot 1 at every time. -/
theorem ready0 (t : Nat) : live.toLive.ReadyH () t 1 0 :=
  ⟨Or.inl rfl, show 0 < 1 by decide, fun i h1 h2 => absurd h2 (by show ¬ i < 1; have : 0 < i := h1; omega)⟩

theorem first0 : live.FirstAt () 0 1 := ⟨⟨0, ready0 0⟩, fun _ _ _ => Nat.zero_le _⟩

theorem honest : ∀ v ∈ net.nodes, net.correct v = true → live.THonest 1 2 v := by
  intro v _ _
  exact {
    arm := fun k0 k r ⟨hk, _, h0, hr⟩ => by
      subst h0; subst hr
      exact ⟨by rw [ws k hk]; rfl, hk, Or.inl ⟨(ws k hk).symm, 0, ready0 0⟩⟩
    notar := fun k t h ⟨hk, hh, ht⟩ _ => Or.inl ⟨.notar k k, 2 * k, mem_votes.mpr ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩, ht, rfl, rfl⟩
    chain := by
      intro k h u hm hf
      obtain ⟨k', hk', ⟨e, rfl⟩ | ⟨e, _⟩⟩ := mem_votes.mp hm
      · simp only [Vote.notar.injEq] at e
        obtain ⟨e1, e2⟩ := e
        subst e2; subst e1
        have : k ≠ 1 := by intro e; subst e; simp [net] at hf
        exact ⟨2 * (k - 1), by omega, mem_votes.mpr ⟨k - 1, by omega, Or.inl ⟨rfl, rfl⟩⟩⟩
      · cases e
    held := by
      intro k h u hm
      obtain ⟨k', hk', ⟨e, rfl⟩ | ⟨e, _⟩⟩ := mem_votes.mp hm
      · simp only [Vote.notar.injEq] at e
        obtain ⟨e1, e2⟩ := e
        subst e2; subst e1
        exact ⟨2 * k, Nat.le_refl _, hk', rfl, Nat.le_refl _⟩
      · cases e
    skip := by
      intro k u hm
      obtain ⟨_, _, ⟨e, _⟩ | ⟨e, _⟩⟩ := mem_votes.mp hm <;> cases e
    enter := fun k _ u _ hf => Or.inl ⟨0, by
      have : k = 1 := by simpa [net] using hf
      subst this; exact ready0 u⟩
    nf := by
      intro k h u hm
      obtain ⟨_, _, ⟨e, _⟩ | ⟨e, _⟩⟩ := mem_votes.mp hm <;> cases e
    final := by
      intro k h t _ ⟨u, _, hm⟩ _
      obtain ⟨k', hk', ⟨e, _⟩ | ⟨e, _⟩⟩ := mem_votes.mp hm
      · simp only [Vote.notar.injEq] at e
        obtain ⟨e1, e2⟩ := e
        subst e2; subst e1
        exact Or.inl ⟨2 * k + 1, mem_votes.mpr ⟨k, hk', Or.inr ⟨rfl, rfl⟩⟩⟩
      · cases e
    one := fun k u h _ ⟨_, hh, _⟩ => hh
    produce := by
      intro s r hs _ hf
      have e1 : s = 1 := by simpa [net] using hs
      subst e1
      have e2 : r = 0 := by have := hf.2 0 0 (ready0 0); omega
      subst e2
      refine ⟨ready0 0, fun k hk => ⟨rfl, fun _ => rfl, ⟨2 * k, ?_, ws_pos hk, rfl, rfl⟩, ?_⟩⟩
      · have := ws_pos hk
        show 2 * k ≤ 0 + (k - 1 + 1) * 2
        omega
      · intro u ⟨_, _, hu⟩
        subst hu
        show 0 + (k - 1) * 2 ≤ 2 * k
        omega }

/-- The node holds block `k` fast-finalized from just after its vote. -/
theorem fin_k {k : Nat} (hk : 1 ≤ k) : live.toLive.FinH () (2 * k + 1) k :=
  Or.inl ⟨fun _ => true, by rw [total, st_all]; simp [Cert.q],
    fun _ _ _ => ⟨.notar k k, ⟨2 * k, mem_votes.mpr ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩, by omega⟩, rfl⟩⟩

theorem covers {w : Nat} (hw : 1 ≤ w) : live.toLive.Covers () w :=
  fun k _ hk => Or.inr ⟨k, 2 * k + 1, Nat.le_refl _, fin_k (by omega)⟩

/-- The node keeps the layer-1 rules up to slot 4, the last whose timeout it sets. -/
theorem lcorrect : live.toLive.LCorrect 4 := by
  intro v _ _
  cases v
  exact {
    tvote := fun s _ ⟨hk, _, _⟩ => Or.inl ⟨.notar s s, 2 * s, mem_votes.mpr ⟨s, hk, Or.inl ⟨rfl, rfl⟩⟩, rfl, rfl⟩
    sfire := fun s _ hg _ _ => Or.inr (Or.inl ⟨2 * s + 1, mem_votes.mpr ⟨s, hg, Or.inr ⟨rfl, rfl⟩⟩⟩)
    nfire := fun s _ _ hg _ _ _ => Or.inr (Or.inl ⟨2 * s + 1, mem_votes.mpr ⟨s, hg, Or.inr ⟨rfl, rfl⟩⟩⟩)
    ready := fun _ _ _ hg _ _ _ => covers hg
    final := fun _ _ hg _ _ => Or.inl (covers hg)
    start := covers (Nat.le_add_left 1 _)
    readyOf := fun s _ ⟨hk, _, _⟩ =>
      ⟨1, 0, Nat.le_of_eq (ws s hk), hk, Or.inl ⟨(ws s hk).symm, rfl, 0, ready0 0⟩⟩
    bound := fun _ _ ⟨_, hk, _⟩ => hk }

/-- **`theorem2`'s hypotheses hold together**, of a network with a correct leader and a window. -/
theorem timed_hypotheses_hold :
    net.A1 ∧ net.Correct ∧ live.toLive.Fair ∧ live.TFair 0 0 ∧
    (∀ v ∈ net.nodes, net.correct v = true → live.THonest 1 2 v) ∧ 2 * 0 < 1 ∧ net.first 1 = true ∧
    net.slotOf net.genesis < 1 ∧ live.leader 1 ∈ net.nodes ∧ net.correct (live.leader 1) = true ∧
    (∀ k, net.wstart k = 1 → live.leader k = live.leader 1) ∧
    (∀ v ∈ net.nodes, net.correct v = true → ∀ k0 k r, net.wstart k = 1 → live.armed v k0 k r → 0 ≤ r) ∧
    (∀ k, net.wstart k = 1 → live.Rotor 0 0 k) ∧ live.toLive.LCorrect 4 ∧ 1 ≤ 4 :=
  ⟨a1, correct, fair, tfair, honest, by decide, rfl, by decide, node, rfl, fun _ _ => rfl,
    fun _ _ _ _ _ _ _ _ => Nat.zero_le _,
    fun k _ => rotor k, lcorrect, by decide⟩

/-- **And its conclusion is not empty there:** every block of the window is final at the node. -/
theorem timed_reaches (k : Nat) (hk : 1 ≤ k) : ∃ t b, live.toLive.FinH () t b ∧ net.Desc k b := by
  obtain ⟨hA, hC, hF, hT, hH, hΔ, hs, hgen, hℓ, cℓ, hlead, hgst, hrotor, hL, hsB⟩ := timed_hypotheses_hold
  exact TLive.theorem2_live hA hC hF hT hH hΔ hL hs hgen hsB hℓ cℓ hlead hgst hrotor k (ws k hk) () node rfl

end Alpenglow.Safety.TWitness

/-! ## `Voter`'s deadlines are the timeouts here

When `Voter` finds a window ready at its first slot, at `now`, and no stall is noted, its deadline of each
slot `k` of the window is `TO`'s time with Δtimeout = 400 ms and Δblock its slot time: `now + 400 +
(k - s + 1) · slotTime`. So `theorem2` holds of such deadlines when `2 Δ < 400 ms`. -/

namespace Voter.Events

open Voter Voter.Model

theorem deadline_TO (st : State) (slot now : UInt64) (m : MState) (p : Block) (hs : slot.toNat % 4 = 0)
    (hb : now.toNat + 3600000 + 4 * st.slotTime.toNat < 18446744073709551616)
    (hfirst : (m.slots slot.toNat).parentReady = []) (hcalm : ¬ (st.stalled = true ∧ st.standstill < slot)) :
    ∀ j : Nat, j ≤ 3 → ∃ t ∈ (arm st.timers slot (now + st.delay slot) st.slotTime).toList,
      t.slot.toNat = slot.toNat + j ∧
      t.at_.toNat = now.toNat + 400 + (slot.toNat + j - slot.toNat + 1) * st.slotTime.toNat := by
  intro j hj
  obtain ⟨_, hc, h⟩ := deadline_exact st slot now m p hs hb hfirst
  obtain ⟨t, ht, _, hsl, _, hat⟩ := h j hj
  refine ⟨t, ht, hsl, ?_⟩
  have e4 : (400 : UInt64).toNat = 400 := rfl
  rw [hat, hc hcalm, e4, show slot.toNat + j - slot.toNat + 1 = j + 1 by omega]
  omega

end Voter.Events
