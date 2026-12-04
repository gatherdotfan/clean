import Proofs.VoterLiveFire
import Proofs.VoterLiveReady

/-!
# The final-vote rule on an endless run

`THonest.final` asks a correct node that holds a block notarized and voted for it, with no skip or fallback
vote in the slot, to vote to finalize the slot (`tryFinal`). `Voter` calls `tryFinal` at both moments that
can complete the condition: when it votes for a block (`tryNotarize`) and when a notarization certificate
comes (`certificate`, kind 9). Here that is proven of every function (`FK`): a slot after the root whose
record has a block notarized, the vote for it, and no skip or fallback vote, has its final vote noted
(`FinI`). With the record's notes read back as acts (`Back`), `final_fire` gives the rule in `Voter`'s own
terms: past the root, a slot with a notarization certificate and the vote for its block has the final vote,
or a skip or fallback vote, among the acts.

`FinI` also keeps that the root's slot was voted in (or is the start block's): `tryRoot` only moves the root
to a block whose slot was voted in (`best`). That reads the root as `RootPast` in the timed model.
-/

namespace Voter.Stream

open Voter

/-! ## The invariant -/

/-- A record's notarized blocks are of its slot; and the one voted for, with no skip or fallback vote in
the slot, has the final vote noted. -/
def FinL (r : Slot) : Prop :=
  ∀ b ∈ r.notarized.toList, b.slot = r.slot ∧ (r.voted = b.id → r.bad = false → r.over = true)

/-- `FinL`, but for block `b` (whose `tryFinal` is about to run). -/
def FinX (b : Block) (r : Slot) : Prop :=
  ∀ c ∈ r.notarized.toList, c.slot = r.slot ∧ (c ≠ b → r.voted = c.id → r.bad = false → r.over = true)

/-- Every slot after the root as `FinL` says; and the root's slot is the start block's or was voted in. -/
def FinI (r0 : UInt64) (st : State) : Prop :=
  (∀ x, st.root < x → FinL (st.about x)) ∧ (st.root = r0 ∨ (st.about st.root).any = true)

/-- From `a` to `b`, `FinI` is kept. -/
def FK (a b : State) : Prop := ∀ r0, FinI r0 a → FinI r0 b

theorem fk_refl (a : State) : FK a a := fun _ h => h

theorem fk_trans {a b c : State} (h1 : FK a b) (h2 : FK b c) : FK a c := fun r h => h2 r (h1 r h)

theorem fk_frame {a b : State} (hr : b.root = a.root) (hs : b.slots = a.slots) : FK a b := by
  intro r0 ⟨h1, h2⟩
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [about_of_slots hs]; exact h1 x (by rw [← hr]; exact hx)
  · rw [hr, about_of_slots hs]; exact h2

theorem fk_does (st : State) (k : UInt8) (s : UInt64) (id : ByteArray) : FK st (st.does k s id) :=
  fk_frame (does_root _ _ _ _) (does_slots _ _ _ _)

/-- A record put in place of `o` that keeps what `FinL` and the root's note read. -/
structure Keep (o r : Slot) : Prop where
  slot : r.slot = o.slot
  notarized : r.notarized = o.notarized
  voted : r.voted = o.voted
  over : o.over = true → r.over = true
  bad : o.bad = true → r.bad = true
  any : o.any = true → r.any = true

theorem keep_finL {o r : Slot} (k : Keep o r) (h : FinL o) : FinL r := by
  intro b hb
  rw [k.notarized] at hb
  obtain ⟨e, f⟩ := h b hb
  refine ⟨by rw [k.slot]; exact e, fun hv hbad => k.over (f (by rw [← k.voted]; exact hv) ?_)⟩
  cases e' : o.bad
  · rfl
  · have := k.bad e'; rw [this] at hbad; cases hbad

theorem fk_put (st : State) (r : Slot) (hl : st.root < r.slot → FinL (st.about r.slot) → FinL r)
    (ha : (st.about r.slot).any = true → r.any = true) : FK st (st.put r) := by
  intro r0 ⟨h1, h2⟩
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [put_root] at hx
    by_cases e : x = r.slot
    · subst e; rw [put_about_same]; exact hl hx (h1 _ hx)
    · rw [put_about_other _ _ _ e]; exact h1 x hx
  · rw [put_root]
    rcases h2 with h2 | h2
    · exact Or.inl h2
    · right
      by_cases e : st.root = r.slot
      · rw [e, put_about_same]; rw [e] at h2; exact ha h2
      · rw [put_about_other _ _ _ e]; exact h2

/-- A record of slot `x` put in that keeps what `FinI` reads. -/
theorem fk_upd (st : State) (x : UInt64) (r : Slot) (hx : r.slot = x) (k : Keep (st.about x) r) : FK st (st.put r) := by
  subst hx; exact fk_put st r (fun _ => keep_finL k) k.any

/-- The fields `Keep` reads unchanged. -/
theorem keep_same (o r : Slot) (hs : r.slot = o.slot) (hn : r.notarized = o.notarized) (hv : r.voted = o.voted)
    (ho : r.over = o.over) (hk : r.skipped = o.skipped) (hf : r.fallbacks = o.fallbacks)
    (hsf : r.skipFallback = o.skipFallback) : Keep o r :=
  ⟨hs, hn, hv, fun h => by rw [ho]; exact h, fun h => by unfold Slot.bad at h ⊢; rw [hk, hf, hsf]; exact h,
    fun h => by unfold Slot.any at h ⊢; rw [hv, hk]; exact h⟩

/-! ## `tryFinal` -/

/-- `tryFinal b` puts `FinI` back, when only `b`'s own case was missing. -/
theorem fk_tryFinal_fix (st : State) (b : Block) (r0 : UInt64)
    (h1 : ∀ x, st.root < x → x ≠ b.slot → FinL (st.about x)) (hb : st.root < b.slot → FinX b (st.about b.slot))
    (h2 : st.root = r0 ∨ (st.about st.root).any = true) : FinI r0 (st.tryFinal b) := by
  unfold State.tryFinal; dsimp only; split
  · rename_i hc
    refine ⟨fun x hx => ?_, h2⟩
    by_cases e : x = b.slot
    · subst e
      intro c hc'
      obtain ⟨hs, hf⟩ := hb hx c hc'
      refine ⟨hs, fun hv hbad => ?_⟩
      by_cases ecb : c = b
      · subst ecb
        have hm := (among_iff' _ _).mpr hc'
        have hv' : ((st.about c.slot).voted != c.id) = false := by simp [hv]
        rw [hm, hbad, hv'] at hc
        simpa using hc
      · exact hf ecb hv hbad
    · exact h1 x hx e
  · have hr : FinI r0 (st.put { st.about b.slot with over := true }) := by
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [put_root] at hx
        by_cases e : x = b.slot
        · subst e
          rw [put_about_at st { st.about b.slot with over := true } b.slot (about_slot _ _)]
          intro c hc'
          exact ⟨(hb hx c hc').1, fun _ _ => rfl⟩
        · rw [put_about_other st { st.about b.slot with over := true } x (by rw [about_slot]; exact e)]
          exact h1 x hx e
      · rw [put_root]
        rcases h2 with h2 | h2
        · exact Or.inl h2
        · right
          by_cases e : st.root = b.slot
          · rw [put_about_at st { st.about b.slot with over := true } st.root (by rw [about_slot]; exact e.symm)]
            rw [e] at h2; exact h2
          · rw [put_about_other st { st.about b.slot with over := true } st.root (by rw [about_slot]; exact e)]
            exact h2
    exact fk_does _ _ _ _ r0 hr

theorem fk_tryFinal (st : State) (b : Block) : FK st (st.tryFinal b) := fun r0 ⟨h1, h2⟩ =>
  fk_tryFinal_fix st b r0 (fun x hx _ => h1 x hx)
    (fun hx c hc => let ⟨a, f⟩ := h1 _ hx c hc; ⟨a, fun _ => f⟩) h2

/-- A record of `b`'s slot put in, then `tryFinal b`: `FinI` is kept if the record is as `FinL` says but
for `b`. -/
theorem fk_fix (st s : State) (b : Block) (r : Slot) (hs : s.root = st.root)
    (habout : ∀ x, s.about x = (st.put r).about x) (hr : r.slot = b.slot)
    (hx : st.root < b.slot → FinL (st.about b.slot) → FinX b r)
    (ha : (st.about b.slot).any = true → r.any = true) : FK st (s.tryFinal b) := by
  intro r0 ⟨h1, h2⟩
  apply fk_tryFinal_fix s b r0
  · intro x hx hne
    rw [hs] at hx; rw [habout, put_about_other _ _ _ (by rw [hr]; exact hne)]; exact h1 x hx
  · intro hx'
    rw [hs] at hx'; rw [habout, put_about_at _ _ _ hr]; exact hx hx' (h1 _ hx')
  · rw [hs, habout]
    rcases h2 with h2 | h2
    · exact Or.inl h2
    · right
      by_cases e : st.root = b.slot
      · rw [put_about_at _ _ _ (hr.trans e.symm)]; rw [e] at h2; exact ha h2
      · rw [put_about_other _ _ _ (by rw [hr]; exact e)]; exact h2

theorem block_eq {c b : Block} (hs : c.slot = b.slot) (hi : c.id = b.id) : c = b := by
  obtain ⟨cs, ci⟩ := c; obtain ⟨bs, bi⟩ := b
  simp only at hs hi; subst hs; subst hi; rfl

/-! ## Each function -/

theorem fk_skip (st : State) (x : UInt64) : FK st (st.skip x) := by
  unfold State.skip; dsimp only; split
  · exact fk_trans (fk_upd st x { st.about x with skipped := true } (about_slot _ _)
      ⟨rfl, rfl, rfl, fun h => h, fun _ => by simp [Slot.bad], fun _ => by simp [Slot.any]⟩) (fk_does _ _ _ _)
  · exact fk_refl _

theorem fk_skipWindow (st : State) (s : UInt64) : FK st (st.skipWindow s) := by
  unfold State.skipWindow
  exact fk_trans (fk_trans (fk_trans (fk_skip _ _) (fk_skip _ _)) (fk_skip _ _)) (fk_skip _ _)

theorem fk_wants (st : State) (b : Block) : FK st (st.wants b) := by
  unfold State.wants; split
  · exact fk_refl _
  · exact fk_does _ _ _ _

theorem fk_tryNotarize (st : State) (b p : Block) : FK st (st.tryNotarize b p).1 := by
  have core : (st.about b.slot).any = false →
      FK st (((st.put { st.about b.slot with voted := b.id }).does 1 b.slot b.id).tryFinal b) := by
    intro hna
    refine fk_fix st _ b { st.about b.slot with voted := b.id } (by rw [does_root, put_root])
      (fun x => does_about _ _ _ _ _) (about_slot _ _) (fun _ hl c hc => ?_) (fun h => by rw [hna] at h; cases h)
    obtain ⟨hs, _⟩ := hl c hc
    refine ⟨hs, fun hne hv _ => absurd (block_eq ?_ hv.symm) hne⟩
    rw [hs, about_slot]
  unfold State.tryNotarize
  simp only [Id.run]
  split
  · exact fk_refl _
  · rename_i hn
    have hna : (st.about b.slot).any = false := by simp at hn; simpa using hn.1
    split
    · split
      · exact fk_refl _
      · exact core hna
    · split
      · exact fk_refl _
      · exact core hna

theorem fk_tryWaiting (st0 : State) : FK st0 st0.tryWaiting := by
  unfold State.tryWaiting
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_value (fun s => FK st0 s) _ _ _ ?_ (fk_refl _)
  intro r s hs1
  show FK st0 (forIn (m := Id) r.held s _)
  rw [← Array.forIn_toList]
  refine forIn_value (fun s => FK st0 s) _ _ _ ?_ hs1
  intro h s hs2
  exact fk_trans hs2 (fk_tryNotarize _ _ _)

theorem fk_startTimers (st : State) (slot now : UInt64) : FK st (st.startTimers slot now) := by
  rw [startTimers_eq]; split
  · exact fk_refl _
  · exact fk_frame rfl rfl

theorem fk_parentReady (st : State) (slot : UInt64) (p : Block) (now : UInt64) : FK st (st.parentReady slot p now) := by
  unfold State.parentReady
  split
  · exact fk_refl _
  · dsimp only
    have h1 : FK st (if among (st.about slot).ready p then st
        else st.put { st.about slot with ready := (st.about slot).ready.push p }) := by
      split
      · exact fk_refl _
      · exact fk_upd _ slot _ (about_slot _ _) (keep_same _ _ rfl rfl rfl rfl rfl rfl rfl)
    have h3 := fk_trans (fk_trans h1 (fk_tryWaiting _)) (fk_startTimers _ slot now)
    generalize ((if among (st.about slot).ready p then st
      else st.put { st.about slot with ready := (st.about slot).ready.push p }).tryWaiting).startTimers slot now = s at h3 ⊢
    exact fk_trans h3 (fk_frame rfl rfl)

theorem fk_notarFallback (st : State) (b : Block) : FK st (st.notarFallback b) := by
  unfold State.notarFallback
  split
  · exact fk_refl _
  dsimp only
  refine fk_trans (fk_skipWindow st b.slot) ?_
  split
  · exact fk_refl _
  · exact fk_trans (fk_upd _ b.slot { (st.skipWindow b.slot).about b.slot with
        fallbacks := ((st.skipWindow b.slot).about b.slot).fallbacks.push b.id } (about_slot _ _)
      ⟨rfl, rfl, rfl, fun h => h, fun _ => by simp [Slot.bad], fun h => h⟩) (fk_does _ _ _ _)

theorem fk_skipFallbackVote (st : State) (s : UInt64) : FK st (st.skipFallbackVote s) := by
  unfold State.skipFallbackVote; dsimp only
  refine fk_trans (fk_skipWindow st s) ?_
  split
  · exact fk_refl _
  · exact fk_trans (fk_upd _ s { (st.skipWindow s).about s with skipFallback := true } (about_slot _ _)
      ⟨rfl, rfl, rfl, fun h => h, fun _ => by simp [Slot.bad], fun h => h⟩) (fk_does _ _ _ _)

theorem fk_trySafe (st0 : State) : FK st0 st0.trySafe := by
  unfold State.trySafe
  simp only [Id.run, bind_pure]
  rw [← Array.forIn_toList]
  refine forIn_value (fun s => FK st0 s) _ _ _ ?_ (fk_refl _)
  intro r s hs1
  show FK st0 (forIn (m := Id) r.safe s _)
  rw [← Array.forIn_toList]
  refine forIn_value (fun s => FK st0 s) _ _ _ ?_ hs1
  intro b s hs2
  split
  · exact fk_trans hs2 (fk_notarFallback _ _)
  split
  · rw [← Array.forIn_toList]
    have inner := forIn_value (fun p : State × Bool => FK st0 p.1) r.held.toList (s, false)
      (fun h p => if h.block.same b = true then
          if p.fst.certifiedParent h.parent = true then pure (ForInStep.yield (p.fst.notarFallback b, true))
          else pure (ForInStep.yield (p.fst, true))
        else pure (ForInStep.yield (p.fst, p.snd)))
      (by
        intro h p hp
        split
        · split
          · exact fk_trans hp (fk_notarFallback _ _)
          · exact hp
        · exact hp) hs2
    generalize forIn (m := Id) r.held.toList (s, false) _ = res at inner ⊢
    show FK st0 (if (!res.snd) = true then pure (ForInStep.yield (res.fst.wants b))
      else pure (ForInStep.yield res.fst) : Id _).value
    split
    · exact fk_trans inner (fk_wants _ _)
    · exact inner
  · exact hs2

/-- `best`'s slot was voted in. -/
theorem best_any (st : State) (h : st.root < st.best.slot) : (st.about st.best.slot).any = true := by
  have e : st.best = forIn (m := Id) st.final.toList ⟨st.root, ByteArray.empty⟩ (bestStep st) := by
    unfold State.best; simp only [Id.run]; rw [← Array.forIn_toList]; rfl
  have key := forIn_value (fun b : Block => b = ⟨st.root, ByteArray.empty⟩ ∨ (st.about b.slot).any = true)
    st.final.toList ⟨st.root, ByteArray.empty⟩ (bestStep st) (by
      intro a b hb
      unfold bestStep
      split
      · rename_i hc
        right
        simp only [Bool.and_eq_true] at hc
        exact hc.1.2
      · exact hb) (Or.inl rfl)
  rw [← e] at key
  rcases key with e' | e'
  · rw [e'] at h; exact absurd h (UInt64.lt_irrefl _)
  · exact e'

theorem fk_tryRoot (st : State) : FK st st.tryRoot := by
  by_cases hb : st.best.slot ≤ st.root
  · have : st.tryRoot = st := by unfold State.tryRoot; simp only [Id.run, hb, ite_true]; rfl
    rw [this]; exact fk_refl _
  · have hlt : st.root < st.best.slot := UInt64.not_le.mp hb
    have hany := best_any st hlt
    rw [tryRoot_eq st hb]
    refine fk_trans ?_ (fk_does _ _ _ _)
    generalize hS : forIn (m := Id) st.slots (Array.emptyWithCapacity st.slots.size) (keepStep st.best.slot) = S
    generalize forIn (m := Id) st.final (Array.emptyWithCapacity 4) (keepFinal st.best.slot) = F
    generalize forIn (m := Id) st.timers (Array.emptyWithCapacity st.timers.size) (keepTimer st.best.slot) = T
    have hS' : S.toList = st.slots.toList.filter (fun s => decide (s.slot ≥ st.best.slot)) := by
      rw [← hS, ← Array.forIn_toList, keep_slots]; simp
    have e : ∀ x, st.best.slot ≤ x →
        ({ st with root := st.best.slot, rootId := st.best.id, slots := S, final := F, timers := T } : State).about x
          = st.about x := by
      intro x hx'
      rw [about_eq, about_eq]; show (S.toList.find? _).getD _ = _; rw [hS', find_keep _ _ _ hx']
    intro r0 ⟨h1, _⟩
    refine ⟨fun x hx => ?_, Or.inr ?_⟩
    · have hx' : st.best.slot < x := hx
      rw [e x (UInt64.le_of_lt hx')]; exact h1 x (UInt64.lt_trans hlt hx')
    · show (State.about _ st.best.slot).any = true
      rw [e _ (UInt64.le_refl _)]; exact hany

theorem fk_armFinal (st0 : State) (b : Block) (now : UInt64) : FK st0 (st0.armFinal b now) := by
  unfold State.armFinal
  simp only [Id.run]
  split
  · rw [← Array.forIn_toList]
    refine forIn_value (fun s => FK st0 s) _ _ _ ?_ (fk_refl _)
    intro h s hs1
    split
    · exact fk_trans hs1 (fk_parentReady _ _ _ _)
    · exact hs1
  · exact fk_refl _

theorem fk_settle (st0 : State) (b : Block) (now : UInt64) : FK st0 (st0.settle b now) := by
  unfold State.settle
  dsimp only
  split
  · exact fk_trans (fk_tryRoot st0) (fk_armFinal _ _ _)
  · exact fk_tryRoot st0

theorem fk_finalized (st0 : State) (b : Block) (now : UInt64) : FK st0 (st0.finalized b now) := by
  unfold State.finalized
  dsimp only
  have h0 : FK st0 (if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0) := by
    split
    · exact fk_frame rfl rfl
    · exact fk_refl _
  generalize (if st0.stalled && b.slot > st0.standstill then { st0 with stalled := false } else st0) = st at h0 ⊢
  split
  · exact h0
  · split
    · exact fk_trans h0 (fk_settle _ _ _)
    · exact fk_trans h0 (fk_trans (fk_trans (@fk_frame st ({ st with final := st.final.push b } : State) rfl rfl)
        (fk_wants _ b)) (fk_settle _ _ _))

theorem fk_spread (st0 : State) (from_ : UInt64) (parents : Array Block) (now : UInt64) :
    FK st0 (st0.spread from_ parents now) := by
  rw [spread_flat]
  refine forIn_value (fun p : State × UInt64 => FK st0 p.1) _ (st0, from_) _ ?_ (fk_refl _)
  intro _ p hp
  dsimp only [spreadStep]
  rw [← Array.forIn_toList]
  have inner := forIn_value (fun s => FK st0 s) parents.toList p.1
    (fun q s => if (!among (s.about p.2).ready q) = true then
        pure (ForInStep.yield (if (p.2 % 4 == 0) = true then s.parentReady p.2 q now
          else s.put { s.about p.2 with ready := (s.about p.2).ready.push q }))
      else pure (ForInStep.yield s))
    (by
      intro q s hs1
      split
      · show FK st0 (if (p.2 % 4 == 0) = true then s.parentReady p.2 q now
          else s.put { s.about p.2 with ready := (s.about p.2).ready.push q })
        split
        · exact fk_trans hs1 (fk_parentReady _ _ _ _)
        · exact fk_trans hs1 (fk_upd _ p.2 _ (about_slot _ _) (keep_same _ _ rfl rfl rfl rfl rfl rfl rfl))
      · exact hs1) hp
  generalize forIn (m := Id) parents.toList p.1 _ = res at inner ⊢
  show FK st0 ((if (!(res.about p.2).skipCert) = true then pure (ForInStep.done (res, p.2))
    else pure (ForInStep.yield (res, p.2 + 1)) : Id _).value).1
  split
  · exact inner
  · exact inner

theorem fk_certifiedAbove (st : State) (b : Block) (now floor : UInt64) : FK st (st.certifiedAbove b now floor) := by
  unfold State.certifiedAbove
  dsimp only
  split
  · exact fk_refl _
  · have h0 : FK st (st.put { st.about b.slot with certified := (st.about b.slot).certified.push b }) :=
      fk_upd _ b.slot _ (about_slot _ _) (keep_same _ _ rfl rfl rfl rfl rfl rfl rfl)
    have h1 := fk_trans h0 (fk_spread _ (b.slot + 1) ((Array.emptyWithCapacity 1 : Array Block).push b) now)
    generalize (st.put { st.about b.slot with certified := (st.about b.slot).certified.push b }).spread (b.slot + 1)
      ((Array.emptyWithCapacity 1 : Array Block).push b) now = s at h1 ⊢
    split
    · exact fk_trans h1 (fk_trySafe _)
    · exact h1

theorem fk_certifiedBlock (st : State) (b : Block) (now : UInt64) : FK st (st.certifiedBlock b now) :=
  fk_certifiedAbove _ _ _ _

theorem fk_stall (st : State) (f : UInt64) : FK st (st.stall f) := by
  unfold State.stall; split
  · exact fk_refl _
  · exact fk_frame rfl rfl

theorem fk_certificate (st0 : State) (kind : UInt8) (slot : UInt64) (bid : ByteArray) (now : UInt64) :
    FK st0 (st0.certificate kind slot bid now) := by
  unfold State.certificate
  simp only [Id.run]
  split
  · exact fk_refl _
  · split
    · -- 10
      split
      · exact fk_trans (fk_wants st0 ⟨slot, bid⟩) (fk_certifiedBlock _ _ _)
      · exact fk_certifiedBlock _ _ _
    · split
      · -- 9
        split
        · exact fk_refl _
        · rename_i hn
          have h2 : FK st0 ((st0.put { st0.about slot with
              notarized := (st0.about slot).notarized.push ⟨slot, bid⟩ }).tryFinal ⟨slot, bid⟩) := by
            refine fk_fix st0 _ ⟨slot, bid⟩ _ (put_root _ _) (fun _ => rfl) (about_slot _ _) (fun _ hl c hc => ?_) (fun h => h)
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
            rcases hc with hc | rfl
            · obtain ⟨a, f⟩ := hl c hc
              exact ⟨a, fun _ => f⟩
            · exact ⟨(about_slot _ _).symm, fun hne => absurd rfl hne⟩
          have h4 := fk_trans (fk_trans h2 (fk_wants _ ⟨slot, bid⟩)) (fk_certifiedBlock _ ⟨slot, bid⟩ now)
          split
          · exact fk_trans h4 (fk_finalized _ _ _)
          · exact h4
      · split
        · -- 7
          split
          · exact fk_refl _
          · rw [← Array.forIn_toList]
            have h1 : FK st0 (st0.put { st0.about slot with finalCert := true }) :=
              fk_upd _ slot _ (about_slot _ _) (keep_same _ _ rfl rfl rfl rfl rfl rfl rfl)
            refine forIn_value (fun s => FK st0 s) _ _ _ ?_ h1
            intro x s hs1
            exact fk_trans hs1 (fk_finalized _ _ _)
        · split
          · -- 8
            exact fk_trans (fk_finalized st0 ⟨slot, bid⟩ now) (fk_certifiedAbove _ _ _ _)
          · split
            · have h1 : FK st0 (st0.put { st0.about slot with skipCert := true }) :=
                fk_upd _ slot _ (about_slot _ _) (keep_same _ _ rfl rfl rfl rfl rfl rfl rfl)
              exact fk_trans h1 (fk_spread _ _ _ _)
            · exact fk_refl _

theorem fk_withSafe (st : State) (slot : UInt64) (safe : Array Block) : FK st (st.withSafe slot safe) := by
  unfold State.withSafe; dsimp only; split
  · exact fk_trans (fk_upd _ slot { st.about slot with safe := safe } (about_slot _ _)
      (keep_same _ _ rfl rfl rfl rfl rfl rfl rfl)) (fk_trySafe _)
  · exact fk_refl _

theorem fk_weigh (st : State) (s : UInt64) (notar : Array (ByteArray × UInt64)) (skip total : UInt64) :
    FK st (st.weigh s notar skip total) := by
  unfold State.weigh; dsimp only; split
  · exact fk_refl _
  · split
    · exact fk_trans (fk_withSafe _ _ _) (fk_skipFallbackVote _ _)
    · exact fk_withSafe _ _ _

theorem fk_hold (st : State) (b p : Block) : FK st (st.hold b p) := by
  unfold State.hold; dsimp only; split
  · exact fk_refl _
  · exact fk_upd _ b.slot _ (about_slot _ _) (keep_same _ _ rfl rfl rfl rfl rfl rfl rfl)

theorem fk_notarizeHeld (st : State) (b p : Block) : FK st (st.notarizeHeld b p) := by
  unfold State.notarizeHeld; dsimp only; split
  · exact fk_trans (fk_tryNotarize st b p) (fk_tryWaiting _)
  · exact fk_tryNotarize _ _ _

theorem fk_safeAgain (st : State) : FK st st.safeAgain := by
  unfold State.safeAgain; split
  · exact fk_trySafe _
  · exact fk_refl _

theorem fk_block (st : State) (b p : Block) (now : UInt64) : FK st (st.block b p now) := by
  unfold State.block; split
  · exact fk_refl _
  · exact fk_trans (fk_trans (fk_trans (fk_hold st b p) (fk_notarizeHeld _ b p)) (fk_safeAgain _)) (fk_settle _ _ _)

theorem fk_tick (st : State) (now : UInt64) : FK st (st.tick now) := by
  rw [tick_eq]
  generalize forIn (m := Id) st.timers (Array.emptyWithCapacity st.timers.size) (laterStep now) = later
  have h0 : FK st { st with timers := later } := fk_frame rfl rfl
  refine forIn_value (fun s => FK st s) _ _ _ ?_ h0
  intro t s hs1
  show FK st (tickStep now t s).value
  unfold tickStep
  split
  · exact fk_trans hs1 (fk_skipWindow _ _)
  · exact hs1

theorem fk_apply (st : State) (e : Event) : FK st (e.apply st) := by
  cases e with
  | block b p now => exact fk_block _ _ _ _
  | certificate k s id now => exact fk_certificate _ _ _ _ _
  | weigh s notar skip total => exact fk_weigh _ _ _ _ _
  | stall f => exact fk_stall _ _
  | tick now => exact fk_tick _ _

/-! ## Along the run -/

theorem Run.finI (R : Run) (i : Nat) : FinI R.r0.slot (R.st i) := by
  induction i with
  | zero =>
    rw [Run.st_zero]
    refine fk_parentReady _ _ _ _ _ ⟨fun x _ => ?_, Or.inl rfl⟩
    rw [Run.base_about]; intro b hb; simp [blank] at hb
  | succ i ih => rw [Run.st_succ]; exact fk_apply _ _ _ ih

/-- **The final-vote rule** (`THonest.final`, in `Voter`'s terms). A slot past the root with a notarization
certificate seen and the vote for its block cast: the final vote is among the acts, or a skip or fallback
vote in the slot is. -/
theorem final_fire {R : Run} (hids : R.Ids) {i : Nat} {x : UInt64} {h : ByteArray}
    (hc : (9, x, h) ∈ (R.sn i).certs) (hv : (⟨1, x, h⟩ : Act) ∈ (R.st i).acts.toList) :
    x ≤ (R.st i).root ∨ (∃ v ∈ (R.st i).acts.toList, v.slot = x ∧ (v.kind = 3 ∨ v.kind = 4 ∨ v.kind = 5)) ∨
      (⟨2, x, ByteArray.empty⟩ : Act) ∈ (R.st i).acts.toList := by
  by_cases hle : x ≤ (R.st i).root
  · exact Or.inl hle
  have hlt : (R.st i).root < x := UInt64.not_le.mp hle
  right
  have hm := (Run.post hids i).1.notar x h hc hlt
  have hi := Run.inv hids i
  have hvt := ((hi.unmarked hlt hv rfl).voted rfl).1
  obtain ⟨_, f⟩ := (Run.finI R i).1 x hlt _ hm
  have hB := Run.back hids i x hlt
  cases hb : ((R.st i).about x).bad
  · exact Or.inr (hB.1 (f hvt hb))
  · left
    unfold Slot.bad at hb
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hb
    rcases hb with (hb | hb) | hb
    · have := (hi.about x).skipped hb
      rw [about_slot] at this
      exact ⟨_, this, rfl, Or.inl rfl⟩
    · have : ∃ id, has ((R.st i).about x).fallbacks id = true := by
        cases e : ((R.st i).about x).fallbacks.toList with
        | nil => rw [← Array.length_toList, e] at hb; exact absurd rfl hb
        | cons a _ => exact ⟨a, by rw [has_eq, e]; simp⟩
      obtain ⟨id, hid⟩ := this
      exact ⟨_, hB.2.1 id hid, rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨_, hB.2.2 hb, rfl, Or.inr (Or.inr rfl)⟩

/-- The root's slot is the start block's, or was voted in. -/
theorem root_voted {R : Run} (hids : R.Ids) (i : Nat) :
    (R.st i).root = R.r0.slot ∨ Voted (R.st i).root (R.st i).acts.toList := by
  rcases (Run.finI R i).2 with e | e
  · exact Or.inl e
  · exact Or.inr ((Run.inv hids i).voted_of _ e)

end Voter.Stream
