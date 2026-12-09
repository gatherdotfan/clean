import Parallel
import Solana.Block

/-! How `leansol replay --workers` sends a block's transactions (`Parallel.choose`, by `--dispatch`) must never
change what any of them sees. Here `RunReplay.step`'s loop is played out over a block's plan with workers that
answer at seeded random times, each policy against the transactions run one after another:

- a transaction's accounts are numbers; it writes into each account it may write a mix of the numbers of all
  its accounts and its place in the block;
- the executor sends as `step` does, by the same functions: what next and where (`Parallel.choose`), whether
  it goes now (`Parallel.holdsOf`, `Parallel.pendingWrites`, `Parallel.mayGo`), with each account as it holds it
  now or by its address alone where the worker holds it, and what follows (`Parallel.tookIt`); or, one too large
  to send, runs it itself (`Parallel.runsHere`) before it takes an answer; it takes the earliest answer that came
  and keeps it, as `step`;
- a worker runs what it has in hand in turn, an account it holds as it left it, and holds every account of each
  as it leaves it, as `Parallel.worker` does.

Each block is played as it is, and again with some of its transactions too large to send, some whose accounts are
not as planned (no worker is then known to hold any account: `Parallel.noteHolders`), and some that need a
program's code a worker lacks (it goes with the transaction; one sent ahead must need none). For each, each policy
(0 to 15), 3 and 7 workers and three seeds: every transaction must be kept once, see the numbers it sees one after
another, and the accounts must end the block as they do then. Under policy 0 the sends must also be, one for one,
those of the loop `step` had before `Parallel.choose` (`oldRound`, kept here).

The blocks: the mainnet block `tests/blocks/mainnet-474319150.block` (its transactions' accounts; an account an
address table names is, for every other entry, one of the block's own addresses, as tables mostly name accounts
others name themselves, else one of its own: the tables' contents are not here), and made-up ones: one chain,
accounts many write, many reading what few write, transactions that change the address tables others read, and
accounts named through a table by some and by themselves by others. -/

/-- The next of a sequence of numbers (splitmix64). -/
def mix (x : UInt64) : UInt64 :=
  let z := (x ^^^ (x >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

/-- What transaction `t` writes into its `j`th account, from the numbers it sees. -/
def effect (t j : Nat) (seen : Array UInt64) : UInt64 := Id.run do
  let mut h := mix (t.toUInt64 * 1000003 + j.toUInt64)
  for v in seen do
    h := mix (h ^^^ v)
  return h

/-- The accounts of a transaction and whether it may write each, as `RunReplay.usesOf` gives them, but with each
account an address table names standing for itself (its table's address and its index, hashed). -/
def usesOf (tx : Tx.Transaction) (statics : Array ByteArray) : Array (ByteArray × Bool) := Id.run do
  let msg := tx.message
  let mut keys := msg.keys
  let mut writable : Array Bool := Array.emptyWithCapacity (keys.size + 8)
  for i in [0:keys.size] do
    writable := writable.push (if i < msg.signers then i < msg.signers - msg.readonlySigned else i < keys.size - msg.readonlyUnsigned)
  let mut uses : Array (ByteArray × Bool) := Array.emptyWithCapacity (keys.size + 8)
  for pass in [0:2] do
    for l in msg.lookups do
      if pass == 0 then
        uses := uses.push (l.table, false)
      for index in (if pass == 0 then l.writable else l.readonly) do
        let h := Sha256.hash (l.table.push index)
        let other := if statics.size != 0 then statics[(Wire.u64 h 1 % statics.size.toUInt64).toNat]! else h
        let mut named := false
        for k in keys do
          if k == other then
            named := true
        keys := keys.push (if h[0]! % 2 == 0 && !named then other else h)
        writable := writable.push (pass == 0)
  let mut loaderPresent := false
  for key in keys do
    if key == Sbpf.loaderId then
      loaderPresent := true
  for ix in msg.instructions do
    if h : !loaderPresent ∧ ix.program < writable.size then
      writable := writable.set ix.program false h.2
  for hk : k in [0:keys.size] do
    uses := uses.push (keys[k], Bank.writableAt writable k && !(Bank.reserved keys[k]))
  return uses

/-- An address of a made-up block. -/
def addr (i : Nat) : ByteArray := Sha256.hash s!"dispatch {i}".toUTF8

/-- What else than its payer transaction `t` of a made-up block of `kind` uses, from a random number `r`: 0, one
account all write; 1, a quarter write one of four busy accounts, the rest any of 60; 2, three of 12 accounts,
one written now and then; 3, address tables: one in ten writes table 500 or 501, the others read one of them as
their first account (their table), and write one of 30; 4, one in ten writes table 500, the others use one of 20
accounts (a third write it), half of them through table 500 (read first, as their table), half by itself. -/
def pick (kind _t : Nat) (r : UInt64) : Array (Nat × Bool) :=
  if kind == 0 then #[(0, true)]
  else if kind == 1 then
    (if r % 4 == 0 then #[(((r >>> 8) % 4).toNat, true)] else #[(((r >>> 8) % 60).toNat + 4, true)])
  else if kind == 2 then
    #[(((r >>> 4) % 12).toNat, r % 7 == 0), (((r >>> 12) % 12).toNat, false), (((r >>> 20) % 12).toNat, false)]
  else if kind == 3 then
    (if r % 10 == 0 then #[(((r >>> 8) % 2).toNat + 500, true)] else #[(((r >>> 8) % 30).toNat, true)])
  else
    (if r % 10 == 0 then #[(500, true)] else #[(((r >>> 8) % 20).toNat, (r >>> 16) % 3 == 0)])

/-- A made-up block of `n` transactions of `kind` (`pick`): each writes its own payer, and uses what `pick`
says, each account once; with `kind` 3, each that does not write a table reads one first, as its table. Its
uses, and how many address tables each has. -/
def madeUp (kind n : Nat) (seed : UInt64) : Array (Array (ByteArray × Bool)) × Array Nat := Id.run do
  let mut r := seed
  let mut out : Array (Array (ByteArray × Bool)) := Array.emptyWithCapacity n
  let mut lookups : Array Nat := Array.emptyWithCapacity n
  for t in [0:n] do
    r := mix r
    let mut u : Array (ByteArray × Bool) := Array.emptyWithCapacity 8
    let tableRead := (kind == 3 && r % 10 != 0) || (kind == 4 && r % 10 != 0 && (r >>> 24) % 2 == 0)
    if tableRead then
      u := u.push (addr (if kind == 3 then ((r >>> 8) % 2).toNat + 500 else 500), false)
    u := u.push (addr (100000 + t), true)
    let mut seen : Array Nat := Array.emptyWithCapacity 8
    for x in pick kind t r do
      let mut again := false
      for y in seen do
        if y == x.1 then
          again := true
      if !again then
        seen := seen.push x.1
        u := u.push (addr x.1, x.2)
    out := out.push u
    lookups := lookups.push (if tableRead then 1 else 0)
  return (out, lookups)

/-- The executor and its workers, as far as what each transaction sees: the accounts (numbers, by their place
in the plan) as the executor holds them; for each worker, what it has in hand (each transaction and the numbers
sent with it, `none` for an account it holds) and what it holds (`cache`, `has`); the plan's state as `step` keeps
it; the answers that came (each transaction with the numbers it saw and wrote); what each transaction saw; the
sends in order; whether a worker was to hold an account it did not; for each worker, the programs whose code it
has; those too large to send, to run on the executor. -/
structure Sim where
  state : Array UInt64
  queues : Array (Array (Nat × Array (Option UInt64)))
  cache : Array (Array UInt64)
  has : Array (Array Bool)
  waitsFor : Array Nat
  ready : Array Nat
  chained : Array (Array Nat)
  onWorker : Array Nat
  holders : Array UInt64
  arrived : Array (Nat × Array UInt64 × Array UInt64)
  seen : Array (Array UInt64)
  kept : Array Nat
  log : Array (Nat × Nat)
  missing : Bool
  r : UInt64
  knows : Array (Array Bool)
  tooLarge : Array Nat

/-- A block's plan, as `RunReplay.Plan` has it. -/
structure Planned where
  uses : Array (Array (ByteArray × Bool))
  deps : Array (Array Nat)
  places : Array (Array Nat)
  firsts : Array ByteArray
  writesTable : Array Bool
  waits : Array Nat
  unlocks : Array (Array Nat)
  free : Array Nat
  /-- for each transaction: whether its accounts are as planned, whether it is too large to send, and the program
  whose code it needs (0: one every worker has) -/
  aligned : Array Bool
  large : Array Bool
  programs : Array Nat

/-- The plan of a block; with `odd`, some transactions not as planned, some too large to send, and some needing
one of three programs' code. -/
def planOf (uses : Array (Array (ByteArray × Bool))) (lookups : Array Nat) (odd : Bool) : Planned := Id.run do
  let (deps, places, firsts, _) := Parallel.plan uses
  let writesTable := Parallel.tableWriters uses places lookups firsts.size
  let (waits, unlocks, free) := Parallel.order deps
  let mut aligned : Array Bool := Array.emptyWithCapacity uses.size
  let mut large : Array Bool := Array.emptyWithCapacity uses.size
  let mut programs : Array Nat := Array.emptyWithCapacity uses.size
  for i in [0:uses.size] do
    let r := mix (i.toUInt64 * 31 + 7)
    aligned := aligned.push (!odd || r % 9 != 0)
    large := large.push (odd && r % 13 == 1)
    programs := programs.push (if odd then ((r >>> 8) % 4).toNat else 0)
  return ⟨uses, deps, places, firsts, writesTable, waits, unlocks, free, aligned, large, programs⟩

/-- The numbers each transaction sees, and the accounts at the end, one transaction after another. -/
def oneByOne (p : Planned) : Array (Array UInt64) × Array UInt64 := Id.run do
  let mut state : Array UInt64 := Array.emptyWithCapacity p.firsts.size
  for k in [0:p.firsts.size] do
    state := state.push (mix (k.toUInt64 + 77))
  let mut seen : Array (Array UInt64) := Array.emptyWithCapacity p.uses.size
  for hi : i in [0:p.uses.size] do
    let mine := if h : i < p.places.size then p.places[i] else Array.emptyWithCapacity 0
    let mut vs : Array UInt64 := Array.emptyWithCapacity mine.size
    for at_ in mine do
      vs := vs.push (if h : at_ < state.size then state[at_] else 0)
    for hj : j in [0:p.uses[i].size] do
      if p.uses[i][j].2 then
        let at_ := if h : j < mine.size then mine[j] else state.size
        if h : at_ < state.size then
          state := state.set at_ (effect i j vs) h
    seen := seen.push vs
  return (seen, state)

/-- Sends transaction `u` to worker `wi`, as `step` does, by the same functions: or passes it over (sent ahead, not
to go yet: `Parallel.mayGo`), or, too large to send and free to go, has it run on the executor. -/
def sendOne (p : Planned) (s : Sim) (wi u : Nat) : Sim := Id.run do
  let early := (if h : u < s.waitsFor.size then s.waitsFor[u] else 0) != 0
  let mine := if h : u < p.places.size then p.places[u] else Array.emptyWithCapacity 0
  let uses := if h : u < p.uses.size then p.uses[u] else Array.emptyWithCapacity 0
  let mut accounts : Array Sbpf.Account := Array.emptyWithCapacity uses.size
  for x in uses do
    accounts := accounts.push ⟨x.1, Sbpf.systemProgram, 0, ByteArray.empty, false⟩
  let aligned := wi < 64 && (if h : u < p.aligned.size then p.aligned[u] else true)
  let (owns, holds) := Parallel.holdsOf mine p.firsts s.holders accounts aligned wi
  let program := if h : u < p.programs.size then p.programs[u] else 0
  let knows := if h : wi < s.knows.size then s.knows[wi] else Array.emptyWithCapacity 0
  let lacking := if program == 0 || (if h : program < knows.size then knows[program] else false) then 0 else 1
  let pending := if early then Parallel.pendingWrites (if h : u < p.deps.size then p.deps[u] else Array.emptyWithCapacity 0)
    s.onWorker p.places p.uses else Array.emptyWithCapacity 0
  if !(Parallel.mayGo early mine owns holds pending lacking) then
    return s
  if (if h : u < p.large.size then p.large[u] else false) then
    if early then
      return s
    let (onWorker, holders) := Parallel.runsHere s.onWorker s.holders u mine uses aligned
    return { s with onWorker := onWorker, holders := holders, tooLarge := s.tooLarge.push u, log := s.log.push (Parallel.here, u) }
  let mut sent : Array (Option UInt64) := Array.emptyWithCapacity mine.size
  for hk : k in [0:mine.size] do
    if (if h : k < holds.size then holds[k] else false) then
      sent := sent.push none
    else
      sent := sent.push (some (if h : mine[k] < s.state.size then s.state[mine[k]] else 0))
  let queues := if h : wi < s.queues.size then s.queues.set wi (s.queues[wi].push (u, sent)) h else s.queues
  let (onWorker, holders, chained) := Parallel.tookIt s.onWorker s.holders s.chained u wi mine owns uses aligned p.unlocks p.deps
    p.writesTable
  let knows2 := if h : program < knows.size then knows.set program true h else knows
  return { s with
    queues := queues, onWorker := onWorker, holders := holders, chained := chained, log := s.log.push (wi, u),
    knows := if h : wi < s.knows.size then s.knows.set wi knows2 h else s.knows }

/-- The sends of one round, as the loop `step` had before `Parallel.choose`: to each worker, while it has fewer
than `Parallel.depth` in hand, one that may follow what it has, or, when it has none, the earliest free to go. -/
def oldRound (p : Planned) (s0 : Sim) (workers : Nat) : Sim := Id.run do
  let mut s := s0
  for wi in [0:workers] do
    let mut more := true
    while more do
      more := false
      let inHand := if h : wi < s.queues.size then s.queues[wi].size else Parallel.depth
      let mut u := Parallel.idle
      if inHand < Parallel.depth then
        let mut list := if h : wi < s.chained.size then s.chained[wi] else Array.emptyWithCapacity 0
        while u == Parallel.idle && list.size != 0 do
          let x := if h : 0 < list.size then list[0] else 0
          list := Parallel.removeAt list 0
          if (if h : x < s.onWorker.size then s.onWorker[x] else 0) == Parallel.idle then
            u := x
        s := { s with chained := if h : wi < s.chained.size then s.chained.set wi list h else s.chained }
        let mut ready := s.ready
        while u == Parallel.idle && inHand == 0 && ready.size != 0 do
          let x := if h : 0 < ready.size then ready[0] else 0
          ready := Parallel.removeAt ready 0
          if (if h : x < s.onWorker.size then s.onWorker[x] else 0) == Parallel.idle then
            u := x
        s := { s with ready := ready }
      if u != Parallel.idle then
        more := true
        s := sendOne p s wi u
  return s

/-- The sends of one round by `Parallel.choose`, as `step` makes them now. -/
def newRound (p : Planned) (s0 : Sim) (workers policy : Nat) : Sim := Id.run do
  let mut s := s0
  let mut cursor := 0
  for _ in [0:100000] do
    let mut hands : Array Nat := Array.emptyWithCapacity s.queues.size
    let mut inHand : Array (Array Nat) := Array.emptyWithCapacity s.queues.size
    for q in s.queues do
      hands := hands.push q.size
      let mut mine : Array Nat := Array.emptyWithCapacity q.size
      for e in q do
        mine := mine.push e.1
      inHand := inHand.push mine
    let (wi, u, chained, ready) := Parallel.chooseBy policy cursor workers hands s.chained s.ready s.onWorker inHand p.deps
    s := { s with chained := chained, ready := ready }
    if u == Parallel.idle then
      break
    cursor := wi
    s := sendOne p s wi u
  return s

def dropFirst (q : Array (Nat × Array (Option UInt64))) : Array (Nat × Array (Option UInt64)) := Id.run do
  let mut out : Array (Nat × Array (Option UInt64)) := Array.emptyWithCapacity q.size
  for hk : k in [1:q.size] do
    out := out.push q[k]
  return out

/-- Worker `wi` runs the first it has in hand, and its answer comes. -/
def runFirst (p : Planned) (s : Sim) (wi : Nat) : Sim := Id.run do
  let q := if h : wi < s.queues.size then s.queues[wi] else Array.emptyWithCapacity 0
  if h0 : 0 < q.size then
    let (u, sent) := q[0]
    let mine := if h : u < p.places.size then p.places[u] else Array.emptyWithCapacity 0
    let uses := if h : u < p.uses.size then p.uses[u] else Array.emptyWithCapacity 0
    let mut cache := if h : wi < s.cache.size then s.cache[wi] else Array.emptyWithCapacity 0
    let mut has := if h : wi < s.has.size then s.has[wi] else Array.emptyWithCapacity 0
    let mut missing := s.missing
    let mut vs : Array UInt64 := Array.emptyWithCapacity mine.size
    for hk : k in [0:mine.size] do
      let at_ := mine[k]
      match (if h : k < sent.size then sent[k] else some 0) with
      | some v => vs := vs.push v
      | none =>
        if !(if h : at_ < has.size then has[at_] else false) then
          missing := true
        vs := vs.push (if h : at_ < cache.size then cache[at_] else 0)
    let mut out : Array UInt64 := Array.emptyWithCapacity mine.size
    for hk : k in [0:mine.size] do
      let w := if h : k < uses.size then uses[k].2 else false
      out := out.push (if w then effect u k vs else (if h : k < vs.size then vs[k] else 0))
    -- (it holds every account as the transaction leaves it)
    for hk : k in [0:mine.size] do
      let at_ := mine[k]
      if h : at_ < cache.size then
        cache := cache.set at_ (if h2 : k < out.size then out[k] else 0) h
      if h : at_ < has.size then
        has := has.set at_ true h
    return { s with
      queues := if h : wi < s.queues.size then s.queues.set wi (dropFirst q) h else s.queues,
      cache := if h : wi < s.cache.size then s.cache.set wi cache h else s.cache,
      has := if h : wi < s.has.size then s.has.set wi has h else s.has,
      arrived := s.arrived.push (u, vs, out), missing := missing }
  return s

/-- The executor keeps transaction `t`, which saw `vs` and left its accounts `out`, as `step` does, and frees those
that waited for it. -/
def keepIt (p : Planned) (s : Sim) (t : Nat) (vs out : Array UInt64) (rank : Array Nat) : Sim := Id.run do
  let mine := if h : t < p.places.size then p.places[t] else Array.emptyWithCapacity 0
  let uses := if h : t < p.uses.size then p.uses[t] else Array.emptyWithCapacity 0
  let mut state := s.state
  for hk : k in [0:mine.size] do
    if (if h : k < uses.size then uses[k].2 else false) then
      if h : mine[k] < state.size then
        state := state.set mine[k] (if h2 : k < out.size then out[k] else 0) h
  let mut seen := s.seen
  if h : t < seen.size then
    seen := seen.set t vs h
  let mut onWorker := s.onWorker
  if h : t < onWorker.size then
    onWorker := onWorker.set t Parallel.kept h
  let freed := if h : t < p.unlocks.size then p.unlocks[t] else Array.emptyWithCapacity 0
  let mut waitsFor := s.waitsFor
  let mut ready := s.ready
  for v in freed do
    if hv : v < waitsFor.size then
      let left := waitsFor[v] - 1
      waitsFor := waitsFor.set v left hv
      if left == 0 && (if h : v < onWorker.size then onWorker[v] else 0) == Parallel.idle then
        ready := Parallel.insertRanked ready v rank
  let chained := Parallel.offer s.chained freed p.deps onWorker p.writesTable
  return { s with
    state := state, seen := seen, onWorker := onWorker, waitsFor := waitsFor,
    ready := ready, chained := chained, kept := s.kept.push t }

/-- The executor keeps the earliest answer that came, as `step` does. -/
def keepEarliest (p : Planned) (s : Sim) (rank : Array Nat) : Sim := Id.run do
  if s.arrived.size == 0 then
    return s
  let mut best := 0
  for hk : k in [0:s.arrived.size] do
    if s.arrived[k].1 < (if h : best < s.arrived.size then s.arrived[best].1 else 0) then
      best := k
  let (t, vs, out) := if h : best < s.arrived.size then s.arrived[best] else (0, #[], #[])
  let mut arrived : Array (Nat × Array UInt64 × Array UInt64) := Array.emptyWithCapacity s.arrived.size
  for hk : k in [0:s.arrived.size] do
    if k != best then
      arrived := arrived.push s.arrived[k]
  return keepIt p { s with arrived := arrived } t vs out rank

/-- The executor runs the first too large to send itself, on the accounts as it holds them, and keeps it. -/
def runHere (p : Planned) (s : Sim) (rank : Array Nat) : Sim := Id.run do
  if h0 : 0 < s.tooLarge.size then
    let t := s.tooLarge[0]
    let mut rest : Array Nat := Array.emptyWithCapacity s.tooLarge.size
    for hk : k in [1:s.tooLarge.size] do
      rest := rest.push s.tooLarge[k]
    let mine := if h : t < p.places.size then p.places[t] else Array.emptyWithCapacity 0
    let uses := if h : t < p.uses.size then p.uses[t] else Array.emptyWithCapacity 0
    let mut vs : Array UInt64 := Array.emptyWithCapacity mine.size
    for at_ in mine do
      vs := vs.push (if h : at_ < s.state.size then s.state[at_] else 0)
    let mut out : Array UInt64 := Array.emptyWithCapacity mine.size
    for hk : k in [0:mine.size] do
      let w := if h : k < uses.size then uses[k].2 else false
      out := out.push (if w then effect t k vs else (if h : k < vs.size then vs[k] else 0))
    return keepIt p { s with tooLarge := rest } t vs out rank
  return s

/-- The block played out: `old`, sent as `oldRound` does, else by `policy`. -/
def play (p : Planned) (workers policy : Nat) (seed : UInt64) (old : Bool) : Sim := Id.run do
  let n := p.uses.size
  let rank := if policy &&& Parallel.byChain != 0 then Parallel.chainLengths p.unlocks else Array.emptyWithCapacity 0
  let mut state : Array UInt64 := Array.emptyWithCapacity p.firsts.size
  for k in [0:p.firsts.size] do
    state := state.push (mix (k.toUInt64 + 77))
  let mut s : Sim := ⟨state, Array.replicate workers (Array.emptyWithCapacity 4), Array.replicate workers (Array.replicate p.firsts.size 0),
    Array.replicate workers (Array.replicate p.firsts.size false), p.waits, Parallel.ranked p.free rank,
    Array.replicate workers (Array.emptyWithCapacity 0), Array.replicate n Parallel.idle, Array.replicate p.firsts.size 0,
    Array.emptyWithCapacity 16, Array.replicate n (Array.emptyWithCapacity 0), Array.emptyWithCapacity n,
    Array.emptyWithCapacity n, false, mix seed, Array.replicate workers (Array.replicate 4 false), Array.emptyWithCapacity 4⟩
  for _ in [0:20 * n + 100] do
    if s.kept.size >= n then
      break
    if s.tooLarge.size != 0 then
      s := runHere p s rank
      continue
    if s.arrived.size != 0 then
      s := keepEarliest p s rank
      continue
    s := if old then oldRound p s workers else newRound p s workers policy
    -- (the workers: each answers now or not, at random; at least one that has something in hand does)
    let mut any := false
    for wi in [0:workers] do
      let r := mix s.r
      s := { s with r := r }
      if r % 3 != 0 && (if h : wi < s.queues.size then s.queues[wi].size else 0) != 0 then
        s := runFirst p s wi
        any := true
    if !any then
      for wi in [0:workers] do
        if !any && (if h : wi < s.queues.size then s.queues[wi].size else 0) != 0 then
          s := runFirst p s wi
          any := true
  return s

/-- Whether `xs` holds each of 0 to `n - 1` exactly once. -/
def once (xs : Array Nat) (n : Nat) : Bool := Id.run do
  let mut seen : Array Bool := Array.replicate n false
  for x in xs do
    if h : x < seen.size then
      if seen[x] then
        return false
      seen := seen.set x true h
    else
      return false
  return xs.size == n

def same (a b : Array UInt64) : Bool := Id.run do
  if a.size != b.size then
    return false
  for hk : k in [0:a.size] do
    if a[k] != (if h : k < b.size then b[k] else 0) then
      return false
  return true

def sameAll (a b : Array (Array UInt64)) : Bool := Id.run do
  if a.size != b.size then
    return false
  for hk : k in [0:a.size] do
    if !(same a[k] (if h : k < b.size then b[k] else Array.emptyWithCapacity 0)) then
      return false
  return true

def sameLog (a b : Array (Nat × Nat)) : Bool := Id.run do
  if a.size != b.size then
    return false
  for hk : k in [0:a.size] do
    let y := if h : k < b.size then b[k] else (0, 0)
    if a[k].1 != y.1 || a[k].2 != y.2 then
      return false
  return true

def check (name : String) (uses : Array (Array (ByteArray × Bool))) (lookups : Array Nat) : IO Unit := do
  let longest := Parallel.longestChain (Parallel.chainLengths (planOf uses lookups false).unlocks)
  let mut bad : Array String := Array.emptyWithCapacity 0
  let mut runs := 0
  for odd in [0:2] do
    let p := planOf uses lookups (odd == 1)
    let (seen, final) := oneByOne p
    for workers in #[3, 7] do
      for seed in #[1, 2, 3] do
        let before := play p workers 0 seed.toUInt64 true
        for policy in [0:16] do
          let s := play p workers policy seed.toUInt64 false
          runs := runs + 1
          let what := s!"{if odd == 1 then "with some too large, not as planned and needing code, " else ""}policy {policy}, {workers} workers, seed {seed}"
          if !(once s.kept uses.size) then
            bad := bad.push s!"{what}: kept {s.kept.size} of {uses.size}, not each once"
          else if s.missing then
            bad := bad.push s!"{what}: a worker was to hold an account it did not"
          else if !(sameAll s.seen seen) then
            bad := bad.push s!"{what}: a transaction saw other numbers than one after another"
          else if !(same s.state final) then
            bad := bad.push s!"{what}: the accounts end otherwise than one after another"
          if policy == 0 && !(sameLog s.log before.log) then
            bad := bad.push s!"{what}: the sends differ from the loop before Parallel.choose"
  IO.println s!"{name}: {uses.size} transactions, the longest run waiting one on another {longest}: {if bad.size == 0 then s!"all {runs} runs as one after another" else s!"{bad.size} runs NOT"}"
  for hk : k in [0:min 5 bad.size] do
    IO.println s!"  {bad[k]'(Nat.lt_of_lt_of_le hk.upper (Nat.min_le_right _ _))}"

def main : IO Unit := do
  let file ← IO.FS.readBinFile "tests/blocks/mainnet-474319150.block"
  let c := Block.contents (Block.savedShreds file)
  let mut statics : Array ByteArray := Array.emptyWithCapacity 1024
  for tx in c.transactions do
    for k in tx.message.keys do
      statics := statics.push k
  let mut uses : Array (Array (ByteArray × Bool)) := Array.emptyWithCapacity c.transactions.size
  let mut lookups : Array Nat := Array.emptyWithCapacity c.transactions.size
  for tx in c.transactions do
    uses := uses.push (usesOf tx statics)
    lookups := lookups.push tx.message.lookups.size
  check "mainnet block 474319150" uses lookups
  let names := #["one chain", "busy accounts", "reads and writes", "address tables written", "accounts through tables and not"]
  let sizes := #[40, 300, 200, 150, 200]
  for kind in [0:5] do
    let (made, tables) := madeUp kind (if h : kind < sizes.size then sizes[kind] else 0) (kind.toUInt64 + 1)
    check (if h : kind < names.size then names[kind] else "") made tables
