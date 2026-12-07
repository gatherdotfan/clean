import Parallel

/-! What the executor spends on the way to and from the lattice hash of the accounts a block changed, without
the hashing itself.

    lattice_stage ACCOUNTS ROUNDS [copied]

Makes ACCOUNTS changed accounts of mainnet-like sizes, and nine workers' rings as `replay` makes them (eight
that run transactions and the one that hashes aside). Then, ROUNDS times (timed with the time stamp counter):

  aside  as `RunReplay.Aside.send` does after each transaction (here four accounts at a time): the accounts'
         `LtHash.accountInput`s written straight into the last worker's ring (`Parallel.sendHashInputs`); with
         `copied`, as it did before: each account's input made, then the message (`Parallel.hashMessage`),
         then the message pushed
  moved  as `RunReplay.latticeMoved` does at the end of the block: every account's `LtHash.accountInput`, then
         `Parallel.hashAll` across the nine rings, its answers taken back; with `copied`, `hashAllCopied`:
         `hashAll` as it was before, each share's message made (`Parallel.hashMessage`) and then pushed

No worker runs: before each `hashAll` the answer of each worker (its share hashed, worked out once
beforehand with `Parallel.hashes`, as `Parallel.worker` does it) is put in its ring, so that what is timed is
the executor's side alone. The messages sent are taken out of the rings, untimed. Prints the median µs of each
over the rounds, and the lattice sum made from `hashAll`'s answer (as `latticeMoved` adds them up), which must
be the one worked out on the spot from the inputs: `sum_ok`. -/

def nowNs : IO UInt64 := do
  let ts := Sys.scratch 16
  let p := Unsafe.addr ts
  let _ ← Sys.syscall 228 1 (p + 24) 0 0 0 0
  let sec ← Mem.load64 (p + 24)
  let nsec ← Mem.load64 (p + 32)
  return sec * 1000000000 + nsec

def bytesOf (n seed : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for j in [0:n] do
    b := b.push ((seed * 131 + j * 7) % 251).toUInt8
  return b

/-- Changed account `i`, sized as mainnet's mostly are: token accounts (165 bytes) above all, system accounts
(no data), mints (82), program state of a few hundred bytes to a few KB, and one in fifty of 10–100 KB. -/
def accountOf (i : Nat) : Sbpf.Account :=
  let r := (i * 2654435761 + 12345) % 1000
  let size := if r < 400 then 165 else if r < 550 then 0 else if r < 650 then 82
    else if r < 820 then 200 + (i * 7919) % 800 else if r < 980 then 1000 + (i * 104729) % 3000
    else 10000 + (i * 15485863) % 90000
  ⟨bytesOf 32 (i + 1), bytesOf 32 (r % 5 + 7), 1000000 + i.toUInt64, bytesOf size i, r % 97 == 0⟩

def median (xs : Array UInt64) : UInt64 := Id.run do
  -- (insertion sort: a few dozen rounds)
  let mut a := xs
  for i in [1:a.size] do
    let mut j := i
    while j > 0 && a[j - 1]! > a[j]! do
      let x := a[j]!
      a := (a.set! j a[j - 1]!).set! (j - 1) x
      j := j - 1
  return if h : a.size / 2 < a.size then a[a.size / 2] else 0

/-- The share bounds `Parallel.hashAll` chooses (copied from it, to work out each worker's answer beforehand;
the sum check fails if they differ). -/
def boundsOf (inputs : Array ByteArray) (shares : Nat) : Array Nat := Id.run do
  let mut total : UInt64 := 1
  for x in inputs do
    total := total + x.size.toUInt64
  let mut bounds : Array Nat := Array.emptyWithCapacity (shares + 1)
  bounds := bounds.push 0
  let mut bytes : UInt64 := 0
  for hk : k in [0:inputs.size] do
    if bounds.size < shares && bytes * shares.toUInt64 >= total * bounds.size.toUInt64 then
      bounds := bounds.push k
    bytes := bytes + inputs[k].size.toUInt64
  while bounds.size <= shares do
    bounds := bounds.push inputs.size
  return bounds

/-- `Parallel.hashAll` as it was before it wrote each share's message straight into the ring
(`Parallel.sendHashMessage`): the message made, then pushed. (No worker here can end: no time limit.) -/
def hashAllCopied (pool : Array Parallel.Worker) (inputs : Array ByteArray) : IO ByteArray := do
  let shares := if pool.size != 0 && inputs.size >= 64 then pool.size else 1
  let bounds := boundsOf inputs shares
  let mut sentTo : Array Bool := Array.emptyWithCapacity shares
  for hj : j in [0:shares] do
    let mut sent := false
    if hw : j < pool.size ∧ j + 1 < bounds.size then
      let message := Parallel.hashMessage inputs bounds[j] bounds[j + 1]
      if shares > 1 && message.size.toUInt64 + 64 < Parallel.messageMost then
        sent ← pool[j].ask.push 0 message
    sentTo := sentTo.push sent
  let mut outs := ByteArray.emptyWithCapacity (2048 * inputs.size)
  for hj : j in [0:sentTo.size] do
    let mut got : Option Ipc.Msg := none
    if hw : j < pool.size then
      if sentTo[j] then
        while got.isNone do
          got ← Parallel.spinPop pool[j].hear 20000
          if got.isNone then
            got ← pool[j].hear.recv 1000
    if hb : j + 1 < bounds.size then
      outs := outs ++ (match got with | some m => m.data | none => Parallel.hashes inputs bounds[j] bounds[j + 1] 0)
  return outs

def sumOf (outs : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut f := LtHash.toFile LtHash.zero
  for k in [0:n] do
    f := LtHash.addToFile f (outs.extract (2048 * k) (2048 * k + 2048)) false Fast.quick
  return f

def main : IO Unit := do
  let count := (← Sys.arg 1).toNat!
  let rounds := (← Sys.arg 2).toNat!
  let copied := (← Sys.arg 3) == "copied"
  let accounts : Array Sbpf.Account := Id.run do
    let mut a : Array Sbpf.Account := Array.emptyWithCapacity count
    for i in [0:count] do
      a := a.push (accountOf i)
    return a
  let waiter ← Ipc.Waiter.create
  let mut pool : Array Parallel.Worker := Array.emptyWithCapacity 9
  for _ in [0:9] do
    let ask ← Ipc.Ring.createLazy 4 (Parallel.messageMost + 4096) (← Ipc.Waiter.create)
    let hear ← Ipc.Ring.createLazy 4 (Parallel.messageMost + 4096) waiter
    pool := pool.push ⟨ask, hear, Array.emptyWithCapacity 0, Parallel.indexOf (Array.emptyWithCapacity 0),
      Array.emptyWithCapacity 0, Array.emptyWithCapacity 4, false, 0, Array.emptyWithCapacity 0⟩
  -- (each worker's answer, and the sum the answers must give)
  let mut inputs0 : Array ByteArray := Array.emptyWithCapacity count
  let mut bytes := 0
  for x in accounts do
    inputs0 := inputs0.push (LtHash.accountInput x.lamports x.data x.executable x.owner x.key)
    bytes := bytes + x.data.size
  let bounds := boundsOf inputs0 pool.size
  let mut answers : Array ByteArray := Array.emptyWithCapacity pool.size
  for j in [0:pool.size] do
    answers := answers.push (Parallel.hashes inputs0 bounds[j]! bounds[j + 1]! 0)
  let want := sumOf (Parallel.hashes inputs0 0 inputs0.size 0) count
  let mut asideNs : Array UInt64 := Array.emptyWithCapacity rounds
  let mut movedNs : Array UInt64 := Array.emptyWithCapacity rounds
  let mut ok := true
  let mut asideBytes := 0
  let c0 ← Mem.rdtsc
  let n0 ← nowNs
  -- (one round more, first, untimed: the rings' memory is made as it is first used)
  for round in [0:rounds + 1] do
    -- ---- aside: four accounts at a time, as after each transaction (`Aside.send`)
    let mut popped : UInt64 := 0
    let t0 ← Mem.rdtsc
    let mut k := 0
    while k < accounts.size do
      let mut batch : Array Sbpf.Account := Array.emptyWithCapacity 4
      for j in [k:min (k + 4) accounts.size] do
        batch := batch.push accounts[j]!
      k := k + 4
      -- (from here as `Aside.send`)
      if h : 0 < pool.size then
        let mut sent := false
        if copied then
          let mut inputs : Array ByteArray := Array.emptyWithCapacity batch.size
          for x in batch do
            inputs := inputs.push (LtHash.accountInput x.lamports x.data x.executable x.owner x.key)
          let message := Parallel.hashMessage inputs 0 inputs.size
          if message.size.toUInt64 + 64 < Parallel.messageMost then
            sent ← pool[pool.size - 1].ask.push 0 message
        else
          sent ← Parallel.sendHashInputs pool[pool.size - 1].ask batch
        if sent then
          -- (taken out at once, as the worker would: not the executor's time, so taken back off)
          let t1 ← Mem.rdtsc
          match ← pool[pool.size - 1].ask.pop with
          | some m => asideBytes := asideBytes + m.data.size
          | none => ok := false
          popped := popped + ((← Mem.rdtsc) - t1)
    let t3 ← Mem.rdtsc
    -- ---- moved: as `latticeMoved` (inputs, then `hashAll`), each worker's answer already in its ring
    -- (fewer than 64 are hashed by `hashAll` itself, none sent)
    let shared := count >= 64
    if shared then
      for hj : j in [0:pool.size] do
        let _ ← pool[j].hear.push 0 answers[j]!
    let t4 ← Mem.rdtsc
    let mut inputs : Array ByteArray := Array.emptyWithCapacity accounts.size
    for x in accounts do
      inputs := inputs.push (LtHash.accountInput x.lamports x.data x.executable x.owner x.key)
    let outs ← if copied then hashAllCopied pool inputs else Parallel.hashAll pool inputs "" 0 0
    let t5 ← Mem.rdtsc
    if shared then
      for hj : j in [0:pool.size] do
        match ← pool[j].ask.pop with
        | some _ => pure ()
        | none => ok := false
    if sumOf outs count != want then
      ok := false
    if round != 0 then
      asideNs := asideNs.push (t3 - t0 - popped)
      movedNs := movedNs.push (t5 - t4)
  -- (time stamp counter ticks per µs)
  let perUs := ((← Mem.rdtsc) - c0) * 1000 / ((← nowNs) - n0)
  IO.println s!"{if copied then "copied " else ""}accounts={count} data_bytes={bytes} rounds={rounds} aside_us={median asideNs / perUs} moved_us={median movedNs / perUs} aside_ticks={median asideNs} moved_ticks={median movedNs} aside_message_bytes={asideBytes / (rounds + 1)} sum_ok={ok}"
