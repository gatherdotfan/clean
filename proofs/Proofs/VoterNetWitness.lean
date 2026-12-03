import Proofs.VoterNet

/-!
# A run on which the assumptions about a `Voter` network hold

The liveness theorem for `Voter` networks rests on assumptions about what the vote service and the clock
do. This file shows they can all hold together, on a run of `Voter` itself, so that the theorem is not
vacuous.

The run: one validator holding all the stake. The vote service answers in rounds. At the start of each
round it looks at the skips cast so far. For each one it gives the skip certificate and a report that the
whole stake voted to skip; then it gives a tick at the end of time, which passes every deadline. The
time is the round's number. Nothing else ever happens: no block arrives, so the validator only ever votes
to skip.
-/

namespace Voter.Stream.Witness

open Voter Alpenglow Alpenglow.Safety

/-- The end of time, on the validator's clock. -/
def top : UInt64 := 0xFFFFFFFFFFFFFFFF

theorem le_top (x : UInt64) : x ≤ top := by
  rw [UInt64.le_iff_toNat_le]; have := x.toNat_lt; simp [top]; omega

/-- A round: for each skip cast, its certificate and a report of the whole stake to skip; then a tick. -/
def given (st : State) : List Event :=
  (st.acts.toList.filter (fun a => a.kind == 3)).flatMap
    (fun a => [.certificate 11 a.slot ByteArray.empty top, .weigh a.slot #[] 1 1])

def plan (st : State) : List Event := given st ++ [.tick top]

/-- The validator's state, the events left in the round, and the round. -/
structure Mach where
  st : State
  q : List Event
  r : Nat

def refill (m : Mach) : Mach := if m.q.isEmpty then ⟨m.st, plan m.st, m.r + 1⟩ else m

/-- The block the validator starts from. -/
def r0 : Block := ⟨3, ByteArray.mk #[1]⟩

def mach : Nat → Mach
  | 0 => refill ⟨start r0 400 top, [], 0⟩
  | j + 1 => refill ⟨((mach j).q.headD (.tick top)).apply (mach j).st, (mach j).q.tail, (mach j).r⟩

def run : Run := ⟨r0, 400, top, fun j => (mach j).q.headD (.tick top)⟩

/-- Boundary `i` (after the first `i` events) is in the round of event `i - 1`. -/
def τ : Nat → Nat
  | 0 => 0
  | i + 1 => (mach i).r

/-! ## The machine -/

theorem refill_st (m : Mach) : (refill m).st = m.st := by unfold refill; split <;> rfl

theorem plan_ne (st : State) : plan st ≠ [] := by simp [plan, given]

theorem q_ne (j : Nat) : (mach j).q ≠ [] := by
  cases j with
  | zero => simp [mach, refill, plan_ne]
  | succ j =>
    simp only [mach, refill]
    split
    · exact plan_ne _
    · rename_i h; simpa using h

theorem st_mach (i : Nat) : run.st i = (mach i).st := by
  induction i with
  | zero => simp [Run.st, Run.pre, mach, refill_st]; rfl
  | succ i ih =>
    rw [Run.st_succ, ih]; simp only [mach, refill_st]; rfl

/-- The events of the run are certificates to skip, reports with no block, and ticks at the end of time. -/
def Ok : Event → Prop
  | .certificate k _ id now => k = 11 ∧ id = ByteArray.empty ∧ now = top
  | .weigh _ notar skip total => notar = #[] ∧ skip = 1 ∧ total = 1
  | .tick now => now = top
  | _ => False

theorem plan_ok (st : State) : ∀ e ∈ plan st, Ok e := by
  intro e he
  simp only [plan, given, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at he
  rcases he with ⟨a, _, he | he⟩ | he <;> subst he <;> simp [Ok]

theorem q_ok (j : Nat) : ∀ e ∈ (mach j).q, Ok e := by
  induction j with
  | zero => simp only [mach, refill, List.isEmpty_nil, if_true]; exact plan_ok _
  | succ j ih =>
    simp only [mach, refill]
    split
    · exact plan_ok _
    · intro e he; exact ih e (List.mem_of_mem_tail he)

theorem ev_ok (j : Nat) : Ok (run.ev j) := by
  show Ok ((mach j).q.headD _)
  cases h : (mach j).q with
  | nil => exact absurd h (q_ne j)
  | cons e l => exact q_ok j e (by rw [h]; exact List.mem_cons_self ..)

theorem ids : run.Ids := by
  intro j; have := ev_ok j
  cases e : run.ev j <;> rw [e] at this <;> simp_all [Ok, Event.ids]

/-! ## What the validator is told -/

theorem pre_ok (i : Nat) : ∀ e ∈ run.pre i, Ok e := by
  intro e he; obtain ⟨k, _, rfl⟩ := List.mem_map.mp he; exact ev_ok k

theorem seen_ok (es : List Event) (h : ∀ e ∈ es, Ok e) (sn : Seen) (h0 : sn.held = [])
    (hc : ∀ c ∈ sn.certs, c.1 = 11) (hr : ∀ r ∈ sn.reports, r.notar = []) :
    (es.foldl Seen.add sn).held = [] ∧ (∀ c ∈ (es.foldl Seen.add sn).certs, c.1 = 11) ∧
      ∀ r ∈ (es.foldl Seen.add sn).reports, r.notar = [] := by
  induction es generalizing sn with
  | nil => exact ⟨h0, hc, hr⟩
  | cons e es ih =>
    have he := h e (List.mem_cons_self ..)
    have hs : (sn.add e).held = [] ∧ (∀ c ∈ (sn.add e).certs, c.1 = 11) ∧
        ∀ r ∈ (sn.add e).reports, r.notar = [] := by
      cases e with
      | block b p n => exact he.elim
      | certificate k x id now =>
        obtain ⟨hk, _, _⟩ := he
        refine ⟨h0, fun c hc' => ?_, hr⟩
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact hk
        · exact hc c hc'
      | weigh x notar skip total =>
        obtain ⟨hn, _, _⟩ := he
        refine ⟨h0, hc, fun r hr' => ?_⟩
        rcases List.mem_cons.mp hr' with rfl | hr'
        · simp [hn]
        · exact hr r hr'
      | stall f => exact he.elim
      | tick now => exact ⟨h0, hc, hr⟩
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (sn.add e) hs.1 hs.2.1 hs.2.2

theorem sn_ok (i : Nat) : (run.sn i).held = [] ∧ (∀ c ∈ (run.sn i).certs, c.1 = 11) ∧
    ∀ r ∈ (run.sn i).reports, r.notar = [] :=
  seen_ok _ (pre_ok i) Seen.none rfl (by simp [Seen.none]) (by simp [Seen.none])

/-! ## The validator only votes to skip -/

/-- No vote for a block, to finalize, or as a fallback. -/
def Skips (l : List Act) : Prop := ∀ a ∈ l, a.kind ≠ 1 ∧ a.kind ≠ 2 ∧ a.kind ≠ 4 ∧ a.kind ≠ 5

theorem newOk_skips {sn : Seen} {c : Ctx} {base l : List Act} (h : NewOk r0 sn c base l) (hb : Skips base)
    (hh : sn.held = []) (hr : ∀ r ∈ sn.reports, r.notar = []) : Skips (base ++ l) := by
  induction h with
  | nil => simpa using hb
  | push l a _ ha ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x (List.mem_append_left _ hx)
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih x (List.mem_append_right _ hx)
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
    · obtain ⟨_, p, hp, _⟩ := ha.notar k; rw [hh] at hp; cases hp
    · obtain ⟨_, id, _, hm⟩ := ha.final k; exact (ih _ hm).1 rfl
    · obtain ⟨_, ⟨⟨rep, hrep, _, _, y, hy, _⟩, _⟩, _⟩ := ha.nf k
      rw [hr rep hrep] at hy; cases hy
    · obtain ⟨_, _, id, hm⟩ := ha.sf k; exact (ih _ hm).1 rfl

theorem skips (i : Nat) : Skips (run.st i).acts.toList := by
  induction i with
  | zero =>
    have := votes_refine_start r0 400 top
    have s := newOk_skips this (by simp [Skips]) rfl (by simp [Seen.none])
    have s' : Skips (start r0 400 top).acts.toList := by simpa using s
    exact s'
  | succ i ih =>
    obtain ⟨l, el, nl⟩ := votes_refine r0 400 top (run.pre i) (run.ev i)
      (fun x hx => by rcases List.mem_append.mp hx with hx | hx
                      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; exact ids k
                      · rw [List.mem_singleton.mp hx]; exact ids i)
    have hs := sn_ok (i + 1)
    rw [Run.sn, Run.pre_succ] at hs
    have := newOk_skips nl ih hs.1 hs.2.2
    rw [Run.st_succ]
    show Skips ((run.ev i).apply (Voter.run (start r0 400 top) (run.pre i))).acts.toList
    rw [el]; exact this

/-! ## Rounds -/

theorem step_cases (j : Nat) :
    ((mach j).q.tail = [] ∧ (mach (j + 1)).q = plan (mach (j + 1)).st ∧ (mach (j + 1)).r = (mach j).r + 1) ∨
    ((mach j).q.tail ≠ [] ∧ (mach (j + 1)).q = (mach j).q.tail ∧ (mach (j + 1)).r = (mach j).r) := by
  by_cases h : (mach j).q.tail = []
  · left; refine ⟨h, ?_, ?_⟩ <;> simp [mach, refill, h]
  · right; refine ⟨h, ?_, ?_⟩ <;> simp [mach, refill, h]

/-- A round starts at boundary `k`: its events are those `plan` gives for the state there. -/
def Start (k : Nat) : Prop := (mach k).q = plan (mach k).st ∧ (mach k).r = τ k + 1

theorem start_zero : Start 0 := by simp [Start, mach, refill, τ]

theorem tau_le (i : Nat) : τ i ≤ τ (i + 1) := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ j => rcases step_cases j with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> simp [τ, e]

theorem tau_mono {i j : Nat} (h : i ≤ j) : τ i ≤ τ j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with e | e
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (tau_le j)

theorem tau_lt (i : Nat) : τ i < (mach i).r + 1 := by
  cases i with
  | zero => simp [τ]
  | succ j => rcases step_cases j with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> simp only [τ, e] <;> omega

/-- Within a round, the events are taken one by one. -/
theorem drain (i : Nat) : ∀ m, m < (mach i).q.length →
    (mach (i + m)).q = (mach i).q.drop m ∧ (mach (i + m)).r = (mach i).r := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    obtain ⟨e1, e2⟩ := ih (by omega)
    have ht : (mach (i + m)).q.tail ≠ [] := by
      rw [e1, List.tail_drop]; intro h; have := congrArg List.length h; simp at this; omega
    rcases step_cases (i + m) with ⟨h, _, _⟩ | ⟨_, h1, h2⟩
    · exact absurd h ht
    · rw [← Nat.add_assoc, h1, h2, e1, e2, List.tail_drop]; exact ⟨rfl, rfl⟩

/-- Every round ends with the tick. -/
theorem q_last (j : Nat) : ∃ l, (mach j).q = l ++ [.tick top] := by
  induction j with
  | zero => exact ⟨given _, by rw [start_zero.1]; rfl⟩
  | succ j ih =>
    obtain ⟨l, hl⟩ := ih
    rcases step_cases j with ⟨_, h1, _⟩ | ⟨ht, h1, _⟩
    · exact ⟨given _, by rw [h1]; rfl⟩
    · rw [h1, hl]
      cases l with
      | nil => rw [hl] at ht; simp at ht
      | cons x l => exact ⟨l, rfl⟩

theorem ev_eq (j : Nat) {e : Event} {l : List Event} (h : (mach j).q = e :: l) : run.ev j = e := by
  show (mach j).q.headD _ = e; rw [h]; rfl

/-- **The clock.** After every boundary, a tick at the end of time comes. -/
theorem clock : run.Clock := by
  intro i tm _
  obtain ⟨l, hl⟩ := q_last i
  obtain ⟨e1, _⟩ := drain i l.length (by rw [hl]; simp)
  refine ⟨i + l.length, top, by omega, ev_eq _ (l := []) (by rw [e1, hl]; simp), le_top _⟩

/-- Each boundary is in a round, whose start is at or before it. -/
theorem back (j : Nat) : ∃ k ≤ j, Start k ∧ ∃ m, (mach j).q = (plan (mach k).st).drop m ∧ (mach j).r = (mach k).r := by
  induction j with
  | zero => exact ⟨0, Nat.le_refl _, start_zero, 0, by simp [mach, refill], rfl⟩
  | succ j ih =>
    rcases step_cases j with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact ⟨j + 1, Nat.le_refl _, ⟨h1, by rw [h2]; rfl⟩, 0, by rw [h1]; rfl, rfl⟩
    · obtain ⟨k, hk, hs, m, e1, e2⟩ := ih
      exact ⟨k, by omega, hs, m + 1, by rw [h1, e1, List.tail_drop], by rw [h2, e2]⟩

/-- The next round starts at most a round after a boundary's time. -/
theorem next (i : Nat) : ∃ k ≥ i, Start k ∧ (mach k).r ≤ τ i + 1 := by
  cases i with
  | zero => exact ⟨0, Nat.le_refl _, start_zero, by simp [mach, refill, τ]⟩
  | succ j =>
    rcases step_cases j with ⟨_, h1, h2⟩ | ⟨_, _, h2⟩
    · exact ⟨j + 1, Nat.le_refl _, ⟨h1, by rw [h2]; rfl⟩, by rw [h2]; simp [τ]⟩
    · obtain ⟨l, hl⟩ := q_last (j + 1)
      obtain ⟨e1, e2⟩ := drain (j + 1) l.length (by rw [hl]; simp)
      have hq : (mach (j + 1 + l.length)).q.tail = [] := by rw [e1, hl]; simp
      rcases step_cases (j + 1 + l.length) with ⟨_, h1', h2'⟩ | ⟨h, _, _⟩
      · refine ⟨j + 1 + l.length + 1, by omega, ⟨h1', ?_⟩, ?_⟩
        · rw [h2']; rfl
        · rw [h2', e2, h2]; simp [τ]
      · exact absurd hq h

/-! ## Acts and certificates over the run -/

theorem acts_mono {i j : Nat} (h : i ≤ j) {a : Act} (ha : a ∈ (run.st i).acts.toList) : a ∈ (run.st j).acts.toList := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact ha
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with e | e
    · rw [e] at ha; exact ha
    · have := ih (by omega)
      obtain ⟨l, el, _⟩ := votes_refine r0 400 top (run.pre j) (run.ev j)
        (fun x hx => by rcases List.mem_append.mp hx with hx | hx
                        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; exact ids k
                        · rw [List.mem_singleton.mp hx]; exact ids j)
      rw [Run.st_succ]
      show a ∈ ((run.ev j).apply (Voter.run (start r0 400 top) (run.pre j))).acts.toList
      rw [el]; exact List.mem_append_left _ this

theorem sn_succ (j : Nat) : run.sn (j + 1) = (run.sn j).add (run.ev j) := by
  simp [Run.sn, Run.pre_succ, seenOf, List.foldl_append]

/-- A certificate the validator holds was given by an event before. -/
theorem cert_ev {i : Nat} {c : UInt8 × UInt64 × ByteArray} (hc : c ∈ (run.sn i).certs) :
    ∃ j < i, ∃ now, run.ev j = .certificate c.1 c.2.1 c.2.2 now := by
  induction i with
  | zero => simp [Run.sn, Run.pre, seenOf, Seen.none] at hc
  | succ j ih =>
    rw [sn_succ] at hc
    cases e : run.ev j with
    | certificate k x id now =>
      rw [e] at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨j, by omega, now, e⟩
      · obtain ⟨j', hj, h⟩ := ih hc; exact ⟨j', by omega, h⟩
    | _ => rw [e] at hc; obtain ⟨j', hj, h⟩ := ih hc; exact ⟨j', by omega, h⟩

theorem ev_mem (j : Nat) : run.ev j ∈ (mach j).q := by
  show (mach j).q.headD _ ∈ (mach j).q
  cases h : (mach j).q with
  | nil => exact absurd h (q_ne j)
  | cons e l => exact List.mem_cons_self ..

/-- A skip cast by boundary `i` is certified in the next round, by time `τ i + 1`. -/
theorem skip_certified {i : Nat} {a : Act} (ha : a ∈ (run.st i).acts.toList) (hk : a.kind = 3) :
    ∃ i', τ i' ≤ τ i + 1 ∧ (11, a.slot, ByteArray.empty) ∈ (run.sn i').certs := by
  obtain ⟨k, hik, ⟨hq, _⟩, hr⟩ := next i
  have ha' : a ∈ (mach k).st.acts.toList := by rw [← st_mach]; exact acts_mono hik ha
  have hm : Event.certificate 11 a.slot ByteArray.empty top ∈ plan (mach k).st := by
    simp only [plan, given, List.mem_append, List.mem_flatMap, List.mem_filter]
    exact Or.inl ⟨a, ⟨ha', by simp [hk]⟩, List.mem_cons_self ..⟩
  obtain ⟨p, hp, hpe⟩ := List.mem_iff_getElem.mp hm
  obtain ⟨e1, e2⟩ := drain k p (by rw [hq]; exact hp)
  have hev : run.ev (k + p) = .certificate 11 a.slot ByteArray.empty top := by
    apply ev_eq _ (l := (plan (mach k).st).drop (p + 1))
    rw [e1, hq, List.drop_eq_getElem_cons hp, hpe]
  refine ⟨k + p + 1, ?_, ?_⟩
  · show (mach (k + p)).r ≤ _; rw [e2]; exact hr
  · rw [sn_succ, hev]; exact List.mem_cons_self ..

/-- A skip certificate the validator holds was for a skip cast in an earlier round. -/
theorem certified_skip {i : Nat} {x : UInt64} {id : ByteArray} (hc : (11, x, id) ∈ (run.sn i).certs) :
    ∃ k a, a ∈ (run.st k).acts.toList ∧ a.kind = 3 ∧ a.slot = x ∧ τ k < τ i := by
  obtain ⟨j, hj, now, hev⟩ := cert_ev hc
  obtain ⟨k, hkj, ⟨_, hk⟩, m, e1, e2⟩ := back j
  have hm : run.ev j ∈ plan (mach k).st := by
    have := ev_mem j; rw [e1] at this; exact List.mem_of_mem_drop this
  rw [hev] at hm
  simp only [plan, given, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨a, ⟨ha, hka⟩, h | h⟩ | h
  · simp only [Event.certificate.injEq] at h
    refine ⟨k, a, by rw [st_mach]; exact ha, by simpa using hka, h.2.1.symm, ?_⟩
    have h1 : τ k < τ (j + 1) := by show τ k < (mach j).r; rw [e2, hk]; omega
    exact Nat.lt_of_lt_of_le h1 (tau_mono hj)
  · cases h
  · cases h

/-! ## The network -/

/-- One validator, with all the stake, running `run`. -/
def X : Net Unit ByteArray where
  nodes := [()]
  stake := fun _ => 1
  correct := fun _ => true
  votes := fun _ => votesOf run τ
  slotOf := fun _ => r0.slot.toNat
  parent := id
  genesis := r0.id
  first := fun s => decide (s % 4 = 0 ∨ s = 1)

/-- Its Pool holds the votes cast, from when they are cast. -/
def obs (_ : Unit) (t : Nat) (n : Unit) (x : Vote ByteArray) : Prop := X.cast n t (· = x)

def V : Live X := liveOf X (fun _ => run) (fun _ => τ) obs

theorem st_eq (S : Unit → Bool) : X.st S = if S () = true then 1 else 0 := by
  simp [Net.st, Net.sum, X]

theorem total_eq : X.total = 1 := by simp [Net.total, st_eq]

/-- What the validator votes: skips, each from a boundary where it is among the acts. -/
theorem vote_skip {x : Vote ByteArray} {u : Nat} (h : (x, u) ∈ X.votes ()) :
    ∃ i a, a ∈ (run.st i).acts.toList ∧ a.kind = 3 ∧ x = .skip a.slot.toNat ∧ τ i ≤ u := by
  obtain ⟨i, a, ha, ho, hu⟩ := h
  obtain ⟨k1, k2, k4, k5⟩ := skips i a ha
  unfold Paper.ofAct at ho
  by_cases e3 : a.kind = 3
  · simp [k1, k2, e3] at ho; exact ⟨i, a, ha, e3, ho.symm, hu⟩
  · simp [k1, k2, e3, k4, k5] at ho

theorem seen_one {t q : Nat} {ok : Vote ByteArray → Prop} (hq : 1 ≤ q) (h : V.Seen () t q ok) :
    ∃ x u, (x, u) ∈ X.votes () ∧ u < t ∧ ok x := by
  obtain ⟨S, hS, hn⟩ := h
  rw [total_eq, st_eq] at hS
  have hs : S () = true := by
    cases e : S () with
    | true => rfl
    | false => rw [e] at hS; simp at hS; omega
  obtain ⟨x, ⟨y, u, hy, hu, rfl⟩, hx⟩ := hn () (List.mem_singleton_self _) hs
  exact ⟨y, u, hy, hu, hx⟩

theorem holds_skip {sn : Seen} (hc : ∀ c ∈ sn.certs, c.1 = 11) {c : Cert ByteArray} (h : holds sn c) :
    ∃ s, c = .skip s := by
  cases c with
  | skip s => exact ⟨s, rfl⟩
  | notar s h' => obtain ⟨x, hx, _⟩ := h; exact absurd (hc _ hx) (by simp)
  | nf s h' => obtain ⟨x, hx, _⟩ := h; exact absurd (hc _ hx) (by simp)
  | fast s h' => obtain ⟨x, hx, _⟩ := h; exact absurd (hc _ hx) (by simp)
  | final s => obtain ⟨x, id, hx, _⟩ := h; exact absurd (hc _ hx) (by simp)

/-- **What the network does** holds here. -/
theorem fair : V.Fair where
  mono := fun _ _ _ _ _ ⟨y, u, hy, hu, hx⟩ ht => ⟨y, u, hy, Nat.lt_of_lt_of_le hu ht, hx⟩
  hmono := fun _ _ _ _ ⟨i, hi, hc⟩ ht => ⟨i, Nat.le_trans hi ht, hc⟩
  sound := fun _ _ _ _ h _ _ => h
  deliver := fun _ _ _ n _ _ x u hx => ⟨u + 1, x, u, hx, Nat.lt_succ_self _, rfl⟩
  form := by
    intro v _ _ t c hs
    cases v
    have hq : 1 ≤ c.q := by cases c <;> simp [Cert.q]
    obtain ⟨x, u, hx, hu, hok⟩ := seen_one hq hs
    obtain ⟨i, a, ha, hk, rfl, hi⟩ := vote_skip hx
    cases c with
    | skip s =>
      rcases hok with e | e
      · cases e
        obtain ⟨i', hi', hc⟩ := skip_certified ha hk
        exact ⟨i', Nat.le_trans hi' (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hi hu)), a.slot, ByteArray.empty, hc, rfl⟩
      · cases e
    | notar s h => cases hok
    | nf s h => rcases hok with e | e <;> cases e
    | fast s h => cases hok
    | final s => cases hok
  sure := by
    intro v _ _ t c ⟨i, hi, hc⟩
    obtain ⟨s, rfl⟩ := holds_skip (sn_ok i).2.1 hc
    obtain ⟨x, id, hx, rfl⟩ := hc
    obtain ⟨k, a, ha, hk, hs, hki⟩ := certified_skip hx
    refine ⟨fun _ => true, by rw [total_eq, st_eq]; simp [Cert.q], fun n _ _ _ => ?_⟩
    cases n
    exact ⟨.skip x.toNat, τ k, ⟨k, a, ha, by unfold Paper.ofAct; simp [hk, hs], Nat.le_refl _⟩,
      Nat.lt_of_lt_of_le hki hi, Or.inl rfl⟩
  forward := fun v _ _ t c h w _ _ => by cases v; cases w; exact ⟨t, h⟩

theorem A1 : X.A1 := by
  unfold Net.A1 Net.byz; rw [total_eq, st_eq]; simp [X]

theorem correct : X.Correct := by
  intro n _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t y u hx hy _ _ he
    obtain ⟨_, a, _, _, rfl, _⟩ := vote_skip hx
    obtain ⟨_, b, _, _, rfl, _⟩ := vote_skip hy
    simp only [Vote.slot] at he; rw [he]
  all_goals first
    | (intro s t y u hx; obtain ⟨_, _, _, _, e, _⟩ := vote_skip hx; cases e)
    | (intro s h t hx; obtain ⟨_, _, _, _, e, _⟩ := vote_skip hx; cases e)
    | (intro s t hx; obtain ⟨_, _, _, _, e, _⟩ := vote_skip hx; cases e)

/-! ## The other assumptions -/

theorem mono : Mono τ := fun _ _ h => tau_mono h

theorem blocks : Blocks X run := by
  intro j b p n e; have := ev_ok j; rw [e] at this; exact this.elim

/-- After each round start, another one, a round later. -/
theorem after (k : Nat) : ∃ k' > k, Start k' ∧ (mach k').r = (mach k).r + 1 := by
  obtain ⟨l, hl⟩ := q_last k
  obtain ⟨e1, e2⟩ := drain k l.length (by rw [hl]; simp)
  have hq : (mach (k + l.length)).q.tail = [] := by rw [e1, hl]; simp
  rcases step_cases (k + l.length) with ⟨_, h1, h2⟩ | ⟨h, _, _⟩
  · exact ⟨k + l.length + 1, by omega, ⟨h1, by rw [h2]; rfl⟩, by rw [h2, e2]⟩
  · exact absurd hq h

theorem late (i T : Nat) : ∃ k ≥ i, Start k ∧ T ≤ (mach k).r := by
  induction T with
  | zero => obtain ⟨k, hk, hs, _⟩ := next i; exact ⟨k, hk, hs, Nat.zero_le _⟩
  | succ T ih =>
    obtain ⟨k, hk, hs, hT⟩ := ih
    obtain ⟨k', hk', hs', e⟩ := after k
    exact ⟨k', by omega, hs', by omega⟩

theorem repSkip : RepSkip X (fun _ => run) (fun _ => τ) obs () := by
  intro s t _ hvb _
  obtain ⟨x, u, hx, hu, hi, hs⟩ := hvb
  obtain ⟨i, a, ha, hk, rfl, hiu⟩ := vote_skip hx
  obtain ⟨k, hik, ⟨hq, hkr⟩, hT⟩ := late i (t + 1)
  have ha' : a ∈ (mach k).st.acts.toList := by rw [← st_mach]; exact acts_mono hik ha
  have hm : Event.weigh a.slot #[] 1 1 ∈ plan (mach k).st := by
    simp only [plan, given, List.mem_append, List.mem_flatMap, List.mem_filter]
    exact Or.inl ⟨a, ⟨ha', by simp [hk]⟩, by simp⟩
  obtain ⟨p, hp, hpe⟩ := List.mem_iff_getElem.mp hm
  obtain ⟨e1, _⟩ := drain k p (by rw [hq]; exact hp)
  have hev : run.ev (k + p) = .weigh a.slot #[] 1 1 := by
    apply ev_eq _ (l := (plan (mach k).st).drop (p + 1))
    rw [e1, hq, List.drop_eq_getElem_cons hp, hpe]
  refine ⟨k + p, a.slot, #[], 1, 1, ?_, hev, by simpa [Vote.slot] using hs, by decide, by simp [stakes], by simp [skipStake, stakes]⟩
  have := tau_mono (show k ≤ k + p by omega)
  show t ≤ τ (k + p); omega

theorem repNotar : RepNotar X (fun _ => run) (fun _ => τ) obs () := by
  intro s h t _ _ hst
  exfalso
  have get : ∀ q, 1 ≤ q → V.Seen () t q (· = Vote.notar s h) → False := by
    intro q hq hs
    obtain ⟨x, u, hx, _, rfl⟩ := seen_one hq hs
    obtain ⟨_, _, _, _, e, _⟩ := vote_skip hx
    cases e
  rcases hst with h2 | ⟨_, h1⟩
  · exact get 2 (by decide) h2
  · exact get 1 (by decide) h1

theorem arrives : Arrives X (fun _ => run) () := by
  intro s h ⟨m, _, _, u, hu⟩
  obtain ⟨_, _, _, _, e, _⟩ := vote_skip (by cases m; exact hu)
  cases e

theorem slots : Slots X run := by
  intro i k x id hc hk
  have := (sn_ok i).2.1 _ hc
  simp only at this; subst this
  rcases hk with e | e | e <;> cases e

end Voter.Stream.Witness
