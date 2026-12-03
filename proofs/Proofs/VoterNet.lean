import Proofs.VoterLive
import Proofs.VoterLiveFire
import Proofs.VoterSafety
import Proofs.AlpenglowProgress

/-!
# A network of nodes running `Voter`, in the liveness model's terms

`Proofs.AlpenglowProgress` proves that a network keeps going, for nodes that act on their Pool as
`LHonest` says. Here each correct node runs `Voter` on an endless run (`Proofs.VoterLive`), and the
model's `Live` is read off the runs:

- a node holds a certificate from the time it is told it;
- it sets the timeout of a slot above the start block, up to the `horizon`, when a deadline for that slot
  is among its timers;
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

/-- How far the theorem reaches: the last slot of the window before `2³²` slots past the start block.
`Voter`'s slots are 64-bit, and `spread` walks at most `2³²` slots, so the model's timeouts stop here. At
200 ms a slot that is 27 years. Windows open at multiples of 4, so every window that opens at or below
the horizon ends at or below it. -/
def horizon (R : Run) : Nat := (R.r0.slot.toNat + 2 ^ 32) - (R.r0.slot.toNat + 2 ^ 32) % 4 - 1

variable {N : Type}

/-- The model's `Live`, read off each node's run `R n` and times `τ n`; `obs` is the vote service's. -/
def liveOf (X : Net N ByteArray) (R : N → Run) (τ : N → Nat → Nat) (obs : N → Nat → N → Vote ByteArray → Prop) :
    Live X where
  obs := obs
  held n t c := ∃ i, τ n i ≤ t ∧ holds ((R n).sn i) c
  timeout n k t := ∃ i tm, τ n i ≤ t ∧ tm ∈ ((R n).st i).timers.toList ∧ tm.slot.toNat = k ∧ (R n).r0.slot < tm.slot ∧
    k ≤ horizon (R n)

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
  obtain ⟨i, tm, _, hm, hk, hg, _⟩ := ht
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

/-! ## The fallback rules -/

/-- Times only move forward along a run. -/
def Mono (τ : Nat → Nat) : Prop := ∀ i j, i ≤ j → τ i ≤ τ j

/-- Each block the rules are given is the block the network knows by its id, in its slot, on its parent. -/
def Blocks (X : Net N ByteArray) (R : Run) : Prop :=
  ∀ j b p n, R.ev j = .block b p n →
    X.slotOf b.id = b.slot.toNat ∧ X.parent b.id = p.id ∧ X.slotOf p.id = p.slot.toNat

section
variable {X : Net N ByteArray} {R : N → Run} {τ : N → Nat → Nat} {obs : N → Nat → N → Vote ByteArray → Prop}

/-- What the vote service reports of a slot, once its Pool holds stake enough to skip it: a report that
shows that stake, in Voter's terms (at most `2⁶⁰` of stake, the stakes adding up to the total). -/
def RepSkip (X : Net N ByteArray) (R : N → Run) (τ : N → Nat → Nat) (obs : N → Nat → N → Vote ByteArray → Prop)
    (n : N) : Prop :=
  ∀ s t, (R n).r0.slot.toNat < s → Live.VotedBy (X := X) n s t →
    (∀ h0, (liveOf X R τ obs).Seen n t 2 (fun x => x = .skip s ∨ ∃ h, h ≠ h0 ∧ x = .notar s h)) →
    ∃ j x notar skip total, t ≤ τ n j ∧ (R n).ev j = .weigh x notar skip total ∧ x.toNat = s ∧
      total.toNat < 1152921504606846976 ∧
      skip.toNat + (stakes ⟨x, notar.toList, skip, total⟩).sum ≤ total.toNat ∧ skipStake ⟨x, notar.toList, skip, total⟩

/-- The same for a block: once the Pool holds stake enough for its notar-fallback vote, a report shows it. -/
def RepNotar (X : Net N ByteArray) (R : N → Run) (τ : N → Nat → Nat) (obs : N → Nat → N → Vote ByteArray → Prop)
    (n : N) : Prop :=
  ∀ s h t, (R n).r0.slot.toNat < s → Live.VotedBy (X := X) n s t →
    ((liveOf X R τ obs).Seen n t 2 (· = .notar s h) ∨
      ((liveOf X R τ obs).Seen n t 3 (fun x => x = .notar s h ∨ x = .skip s) ∧
        (liveOf X R τ obs).Seen n t 1 (· = .notar s h))) →
    ∃ j x notar skip total, t ≤ τ n j ∧ (R n).ev j = .weigh x notar skip total ∧ x.toNat = s ∧
      total.toNat < 1152921504606846976 ∧ skip.toNat ≤ total.toNat ∧ h.size ≠ 0 ∧
      notarStake ⟨x, notar.toList, skip, total⟩ h

/-- A block correct nodes voted for reaches the rules, on some parent. -/
def Arrives (X : Net N ByteArray) (R : N → Run) (n : N) : Prop :=
  ∀ s h, (∃ m ∈ X.nodes, X.correct m = true ∧ ∃ u, (Vote.notar s h, u) ∈ X.votes m) →
    ∃ j x p k, (R n).ev j = .block ⟨x, h⟩ p k ∧ x.toNat = s

theorem seen_backed (hF : (liveOf X R τ obs).Fair) {v : N} {t q : Nat} {ok : Vote ByteArray → Prop}
    (h : (liveOf X R τ obs).Seen v t q ok) : X.Backed t q ok := by
  obtain ⟨S, hq, hS⟩ := h
  refine ⟨S, hq, fun n hn hs hc => ?_⟩
  obtain ⟨x, ho, hx⟩ := hS n hn hs
  obtain ⟨y, u, hy, hu, rfl⟩ := hF.sound _ _ _ _ ho hn hc
  exact ⟨y, u, hy, hu, hx⟩

/-- A vote cast before `t` is among the acts at any boundary from `t` on. -/
theorem voted_at {n : N} (hids : (R n).Ids) (hτ : Mono (τ n)) (hv : X.votes n = votesOf (R n) (τ n))
    {s t : Nat} (hvb : Live.VotedBy (X := X) n s t) {j : Nat} (hj : t ≤ τ n j) {x : UInt64} (hx : x.toNat = s) :
    Voted x ((R n).st j).acts.toList := by
  obtain ⟨y, u, hy, hu, hi, hs⟩ := hvb
  rw [hv] at hy
  obtain ⟨i, a, ha, ho, hiu⟩ := hy
  obtain ⟨e1, e2, _⟩ := Paper.ofAct_eq ho
  have hij : i ≤ j := Nat.le_of_not_lt (fun h => by have := hτ j i (Nat.le_of_lt h); omega)
  refine ⟨a, (Run.stp hids hij).2.2.2.1 a ha, ?_, e2.mp hi⟩
  apply UInt64.toNat_inj.mp; rw [hx, ← hs, e1]

theorem vote_of {n : N} (hv : X.votes n = votesOf (R n) (τ n)) {i : Nat} {a : Act}
    (ha : a ∈ ((R n).st i).acts.toList) {x : Vote ByteArray} (ho : Paper.ofAct a = some x) :
    (x, τ n i) ∈ X.votes n := by
  rw [hv]; exact ⟨i, a, ha, ho, Nat.le_refl _⟩

theorem gen_lt {n : N} (hg : X.slotOf X.genesis = (R n).r0.slot.toNat) {s : Nat} (h : X.slotOf X.genesis < s)
    {x : UInt64} (hx : x.toNat = s) : (R n).r0.slot < x := by
  rw [UInt64.lt_iff_toNat_lt]; omega

/-- **The skip-fallback rule, in the model's terms** (`LHonest.sfire`). -/
theorem voter_sfire {n : N} (hids : (R n).Ids) (hτ : Mono (τ n)) (hs : Slots X (R n))
    (hv : X.votes n = votesOf (R n) (τ n)) (hg : X.slotOf X.genesis = (R n).r0.slot.toNat)
    (hrep : RepSkip X R τ obs n) (s t : Nat) (hgs : X.slotOf X.genesis < s) (hvb : Live.VotedBy (X := X) n s t)
    (hall : ∀ h0, (liveOf X R τ obs).Seen n t 2 (fun x => x = .skip s ∨ ∃ h, h ≠ h0 ∧ x = .notar s h)) :
    (∃ u, (Vote.skip s, u) ∈ X.votes n ∨ (Vote.skipFallback s, u) ∈ X.votes n) ∨
      (∃ u, (Vote.final s, u) ∈ X.votes n) ∨ ∃ b t', s ≤ X.slotOf b ∧ (liveOf X R τ obs).FinH n t' b := by
  obtain ⟨j, x, notar, skip, total, hj, hev, hx, hT, hsum, hss⟩ := hrep s t (by omega) hvb hall
  rcases skip_fire hids hev (gen_lt hg hgs hx) (voted_at hids hτ hv hvb hj hx) hT hsum hss with
    (ha | ha | ha) | ⟨b, hb, hle⟩
  · exact Or.inl ⟨_, Or.inl (vote_of hv ha (by simp [Paper.ofAct, hx]))⟩
  · exact Or.inl ⟨_, Or.inr (vote_of hv ha (by simp [Paper.ofAct, hx]))⟩
  · exact Or.inr (Or.inl ⟨_, vote_of hv ha (by simp [Paper.ofAct, hx])⟩)
  · obtain ⟨hf, e⟩ := fin_of (τ := τ) (obs := obs) hs hb
    refine Or.inr (Or.inr ⟨b.id, _, ?_, hf⟩)
    rw [e, ← hx]; exact (UInt64.le_iff_toNat_le).mp hle

theorem fast_nf {t s : Nat} {h : ByteArray} (hb : X.Backed t 4 (· = Vote.notar s h)) : X.nfCert t s h := by
  obtain ⟨S, hq, hS⟩ := hb
  refine ⟨S, by omega, fun m hm hsm hc => ?_⟩
  obtain ⟨x, u, hx, hu, rfl⟩ := hS m hm hsm hc
  exact ⟨_, u, hx, hu, Or.inl rfl⟩

/-- What a correct node's Pool holds as a certificate for a block is backed as one. -/
theorem nfH_cert (hF : (liveOf X R τ obs).Fair) {v : N} (hv : v ∈ X.nodes) (cv : X.correct v = true)
    {t k : Nat} {b : ByteArray} (h : (liveOf X R τ obs).NfH v t k b) : X.nfCert t k b := by
  rcases h with h | h | h
  · exact Net.notar_nf (hF.sure v hv cv t _ h)
  · exact hF.sure v hv cv t _ h
  · exact fast_nf (hF.sure v hv cv t _ h)

theorem block_eq {a b : Block} (h1 : a.slot = b.slot) (h2 : a.id = b.id) : a = b := by
  cases a; cases b; simp_all

/-- **The notar-fallback rule, in the model's terms** (`LHonest.nfire`). -/
theorem voter_nfire (hA : X.A1) (hC : X.Correct) (hF : (liveOf X R τ obs).Fair) {n : N} (hn : n ∈ X.nodes)
    (cn : X.correct n = true) (hids : (R n).Ids) (hτ : Mono (τ n)) (hs : Slots X (R n))
    (hv : X.votes n = votesOf (R n) (τ n)) (hg : X.slotOf X.genesis = (R n).r0.slot.toNat)
    (hg0 : X.genesis = (R n).r0.id)
    (hfirst : ∀ s, X.first s = decide (s % 4 = 0 ∨ s = 1)) (hrep : RepNotar X R τ obs n)
    (hblk : Blocks X (R n)) (harr : Arrives X R n)
    (s : Nat) (h : ByteArray) (t : Nat) (hgs : X.slotOf X.genesis < s) (hvb : Live.VotedBy (X := X) n s t)
    (hst : (liveOf X R τ obs).Seen n t 2 (· = .notar s h) ∨
      ((liveOf X R τ obs).Seen n t 3 (fun x => x = .notar s h ∨ x = .skip s) ∧
        (liveOf X R τ obs).Seen n t 1 (· = .notar s h)))
    (hpar : X.first s = true ∨ (liveOf X R τ obs).NfH n t (X.slotOf (X.parent h)) (X.parent h)) :
    (∃ u, (Vote.notar s h, u) ∈ X.votes n ∨ (Vote.notarFallback s h, u) ∈ X.votes n) ∨
      (∃ u, (Vote.final s, u) ∈ X.votes n) ∨ ∃ b t', s ≤ X.slotOf b ∧ (liveOf X R τ obs).FinH n t' b := by
  obtain ⟨j, x, notar, skip, total, hj, hev, hx, hT, hsk, hh, hstake⟩ := hrep s h t (by omega) hvb hst
  have hvj := voted_at hids hτ hv hvb hj hx
  have hgx := gen_lt hg hgs hx
  -- the acts, read as votes
  have acts : ∀ M, ((⟨1, x, h⟩ : Act) ∈ ((R n).st M).acts.toList ∨ (⟨4, x, h⟩ : Act) ∈ ((R n).st M).acts.toList ∨
      (⟨2, x, ByteArray.empty⟩ : Act) ∈ ((R n).st M).acts.toList) →
      (∃ u, (Vote.notar s h, u) ∈ X.votes n ∨ (Vote.notarFallback s h, u) ∈ X.votes n) ∨
        (∃ u, (Vote.final s, u) ∈ X.votes n) := by
    intro M ha
    rcases ha with ha | ha | ha
    · exact Or.inl ⟨_, Or.inl (vote_of hv ha (by simp [Paper.ofAct, hx]))⟩
    · exact Or.inl ⟨_, Or.inr (vote_of hv ha (by simp [Paper.ofAct, hx]))⟩
    · exact Or.inr ⟨_, vote_of hv ha (by simp [Paper.ofAct, hx])⟩
  have fin : ∀ M (b : Block), isFinal ((R n).sn M) b → x ≤ b.slot →
      ∃ b t', s ≤ X.slotOf b ∧ (liveOf X R τ obs).FinH n t' b := by
    intro M b hb hle
    obtain ⟨hf, e⟩ := fin_of (τ := τ) (obs := obs) hs hb
    refine ⟨b.id, _, ?_, hf⟩
    rw [e, ← hx]; exact (UInt64.le_iff_toNat_le).mp hle
  by_cases hf : X.first s = true
  · -- the window's first slot
    have ho : opens x := by
      rw [hfirst] at hf
      have := of_decide_eq_true hf
      rcases this with e | e
      · left; apply UInt64.toNat_inj.mp; rw [UInt64.toNat_mod]; simp [hx, e]
      · right; apply UInt64.toNat_inj.mp; rw [hx, e]; rfl
    rcases notar_fire_first hids hev hgx ho hvj hT hsk hh hstake with ha | ⟨b, hb, hle⟩
    · rcases acts _ ha with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (fin _ b hb hle))
  · -- a later slot: the block, on its parent in the slot before, and the parent's certificate
    have hpn : (liveOf X R τ obs).NfH n t (X.slotOf (X.parent h)) (X.parent h) := by
      rcases hpar with e | e
      · exact absurd e hf
      · exact e
    have hfs : X.first s = false := by cases e : X.first s <;> simp_all
    -- a correct node voted for `h`
    have hb1 : X.Backed t 1 (· = Vote.notar s h) := by
      rcases hst with h2 | ⟨_, h1⟩
      · obtain ⟨S, hq, hS⟩ := seen_backed hF h2; exact ⟨S, by omega, hS⟩
      · exact seen_backed hF h1
    obtain ⟨m, hm, cm, y, u, hy, _, rfl⟩ := X.someone hA hb1 (Nat.le_refl _)
    have hsl := (hC m hm cm).notarSlot _ _ _ hy
    obtain ⟨u', hy'⟩ := (hC m hm cm).chain _ _ _ hy hfs
    have hpsl := (hC m hm cm).notarSlot _ _ _ hy'
    -- the block arrives
    obtain ⟨j2, x2, p, k2, hb2, hx2⟩ := harr s h ⟨m, hm, cm, u, hy⟩
    have ex2 : x2 = x := UInt64.toNat_inj.mp (by rw [hx2, hx])
    subst ex2
    obtain ⟨_, hpid, hpslot⟩ := hblk j2 _ _ _ hb2
    simp only at hpid
    have hps : p.slot + 1 = x2 := by
      apply UInt64.toNat_inj.mp
      have e1 : p.slot.toNat + 1 = x2.toNat := by rw [← hpslot, ← hpid, hpsl, hx2]; have := hgs; omega
      rw [UInt64.toNat_add]; simp only [UInt64.toNat_one]
      have hl := x2.toNat_lt; rw [Nat.mod_eq_of_lt (by omega)]; exact e1
    have hparq : ∀ i q k, (R n).ev i = .block ⟨x2, h⟩ q k → q = p := by
      intro i q k hq
      obtain ⟨_, hqid, hqslot⟩ := hblk i _ _ _ hq
      simp only at hqid
      have e1 : q.id = p.id := by rw [← hqid, hpid]
      exact block_eq (UInt64.toNat_inj.mp (by rw [← hqslot, ← hpslot, e1])) e1
    -- the parent's certificate
    obtain ⟨i3, hi3, hc3⟩ : ∃ i3, τ n i3 ≤ t ∧ ∃ k y, (k, y, p.id) ∈ ((R n).sn i3).certs ∧
        (k = 8 ∨ k = 9 ∨ k = 10) ∧ y.toNat = p.slot.toNat := by
      rcases hpn with ⟨i, hi, y, hc, hy⟩ | ⟨i, hi, y, hc, hy⟩ | ⟨i, hi, y, hc, hy⟩
      · exact ⟨i, hi, 9, y, by rw [← hpid]; exact hc, Or.inr (Or.inl rfl), by rw [hy, hpid, hpslot]⟩
      · exact ⟨i, hi, 10, y, by rw [← hpid]; exact hc, Or.inr (Or.inr rfl), by rw [hy, hpid, hpslot]⟩
      · exact ⟨i, hi, 8, y, by rw [← hpid]; exact hc, Or.inl rfl, by rw [hy, hpid, hpslot]⟩
    obtain ⟨k3, y3, hc3, hk3, hy3⟩ := hc3
    have ey : y3 = p.slot := UInt64.toNat_inj.mp hy3
    subst ey
    obtain ⟨j3, hj3, n3, hev3⟩ := cert_src (R n) hc3
    let M := j + j2 + j3 + 1
    rcases notar_fire_later hids hev hgx hvj hT hsk hh hstake hps hparq hb2 (M := M) (by omega) (by omega)
        (Or.inl ⟨j3, by omega, k3, n3, hev3, hk3⟩) with ha | ⟨b, hb, hle⟩ | ⟨q, hqs, hqp, hq⟩
    · rcases acts _ ha with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (fin _ b hb hle))
    · exfalso
      have hnc := nfH_cert hF hn cn hpn
      rcases hq with rfl | hq
      · -- the start block's slot holds no certified block but the start block
        have := Live.nf_above hA hC hF hn cn hpn
        rw [hpid, hpslot, ← hqs, ← hg] at this; omega
      · obtain ⟨hqf, eq⟩ := fin_of (τ := τ) (obs := obs) hs hq
        have hfin := Live.FinH.sure hF hn cn hqf
        rw [eq, hqs, ← hpslot] at hfin
        rw [hpid] at hnc
        have := Net.fin_nf hA hC hfin hnc
        exact hqp (block_eq hqs this.symm)
end

end Voter.Stream
