import Solana.VoteService

/-! What the voting service decides, on random inputs, as a check of the compiler.

The theorems about `VoteService` (`rate_limit`, `outbox_bounded`, `rankFor_window`) are about the
source, as the official Lean toolchain reads it. The node runs what `leanc` makes of the same source.
This test drives both builds through random histories: votes arriving from random validators for random
slots (counted or not, made into certificates or not), certificates arriving, the root moving, messages
queued and sent as time passes, budgets spent, peers worked out as the epochs turn, records read back.
Every decision goes into a digest, printed with counts. `tests/run.sh --oracle` (and the CI job
"official Lean agrees") requires the two builds to print the same.

The validators' BLS keys are left out (48 zero bytes, which are no point), so a certificate the votes
would make is given up as not holding, and one that arrives does not hold: what is compared is the
counting, the thresholds, the exclusions, the pruning, the weights and the queues, not the curve.

What the theorems promise is also counted where it is cheap to see: no budget lets through more than
`rate × seconds + burst`, no queue holds more than 250, and no vote is counted for a slot out of reach
of the root or from outside its epoch. Each count must be 0. -/

open VoteService

/-- Mainnet's epochs: these tests are of a cluster laid out as mainnet is. -/
def slotsPerEpoch : UInt64 := EpochSchedule.mainnet.slotsPerEpoch

/-- xorshift64*: the next state. -/
def mix (s : UInt64) : UInt64 :=
  let a := s ^^^ (s >>> 12)
  let b := a ^^^ (a <<< 25)
  b ^^^ (b >>> 27)

/-- A number below `n` (`n` > 0) from the state `s`. -/
def below (s n : UInt64) : UInt64 := ((s * 0x2545F4914F6CDD1D) >>> 11) % n

/-- 64-bit FNV-1a, a byte at a time. -/
def fnvByte (h : UInt64) (b : UInt8) : UInt64 := (h ^^^ b.toUInt64) * 0x100000001B3

def fnv64 (h v : UInt64) : UInt64 := Id.run do
  let mut x := h
  for i in [0:8] do
    x := fnvByte x ((v >>> (8 * i).toUInt64) &&& 0xFF).toUInt8
  return x

def fnvBytes (h : UInt64) (b : ByteArray) : UInt64 := Id.run do
  let mut x := fnv64 h b.size.toUInt64
  for c in b do
    x := fnvByte x c
  return x

def version : UInt64 := 50093

/-- The first slot of the epochs the histories run in. -/
def base : UInt64 := 1100 * slotsPerEpoch

def secretOf (k : Nat) : Array UInt64 := Alpenglow.blsKey (Sha256.hash s!"validator {k}".toUTF8)
def nodeOf (k : Nat) : ByteArray := Sha256.hash s!"node {k}".toUTF8

/-- An epoch's validators as the executor writes them: vote account, identity, BLS key, stake. -/
def file (ks : Array Nat) (stakes : Array UInt64) (keys : Array ByteArray) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for h : i in [0:ks.size] do
    let k := ks[i]
    b := Wire.putU64 (b ++ Sha256.hash s!"vote {k}".toUTF8 ++ nodeOf k ++ keys[k]!) stakes[i]!
  return b

/-- The block of `slot` a vote names: `variant` 0 or 1. -/
def blockOf (slot variant : UInt64) : ByteArray := Wire.putU64 (Wire.putU64 ByteArray.empty slot) variant ++ Fast.zeroed 16 16

/-- The votes there are to deliver: from each of validators 0 to 5, for the first `slots` slots of the
epoch, a vote for block 0, for block 1, to finalize and to skip, and the fallback votes for each block and
to skip; some are delivered on another validator's
connection, where they count for that one. They all carry one signature (`sig`): the pairings that check
a certificate are what `tests/voteservice.lean` covers, and would take the official toolchain's
interpreter hours here. -/
def votesFor (slots : Nat) (sig : ByteArray) : Array (Nat × Votes.Message) := Id.run do
  let mut out : Array (Nat × Votes.Message) := #[]
  for k in [0:6] do
    for s in [0:slots] do
      let slot := base + 1 + s.toUInt64
      out := out.push (k, ⟨1, slot, blockOf slot 0, sig, ByteArray.empty⟩)
      out := out.push (k, ⟨1, slot, blockOf slot 1, sig, ByteArray.empty⟩)
      out := out.push (k, ⟨2, slot, ByteArray.empty, sig, ByteArray.empty⟩)
      out := out.push (k, ⟨3, slot, ByteArray.empty, sig, ByteArray.empty⟩)
      out := out.push (k, ⟨4, slot, blockOf slot 0, sig, ByteArray.empty⟩)
      out := out.push (k, ⟨4, slot, blockOf slot 1, sig, ByteArray.empty⟩)
      out := out.push (k, ⟨5, slot, ByteArray.empty, sig, ByteArray.empty⟩)
  return out

/-- What the histories have come to: the digest, and counts. -/
structure Seen where
  digest : UInt64
  counted : Nat
  passed : Nat
  made : Nat
  certs : Array Nat
  sent : Nat
  dropped : Nat
  -- what the theorems rule out, seen anyway (each must stay 0)
  overBudget : Nat
  overQueue : Nat
  outOfReach : Nat

def Seen.empty : Seen := ⟨0xCBF29CE484222325, 0, 0, 0, #[0, 0, 0], 0, 0, 0, 0, 0⟩

def Seen.bump (t : Seen) (k : Nat) : Seen := { t with certs := t.certs.set! k (t.certs[k]! + 1) }

/-- Budgets spent at random times: what each take decides, into the digest, and how many it let through
against `rate × seconds + burst` (`rate_limit`, with the budget starting full). -/
def budgets (seed : UInt64) (t0 : Seen) : Seen := Id.run do
  let mut s := mix (seed + 77)
  let mut t := t0
  let rate := 1 + below s 100
  s := mix s
  let burst := 1 + below s 100
  let mut b : Bucket := ⟨1000 * burst, 0⟩
  let mut now : UInt64 := 0
  let mut taken : UInt64 := 0
  for _ in [0:200] do
    s := mix s
    now := now + below s 60
    let (b2, ok) := b.take rate burst now
    b := b2
    t := { t with digest := fnv64 (fnvByte t.digest (if ok then 1 else 0)) b.left }
    if ok then
      taken := taken + 1
    if 1000 * taken > rate * now + 1000 * burst then
      t := { t with overBudget := t.overBudget + 1 }
  return t

/-- One random history of `events` events from `seed`. -/
def scenario (seed0 : UInt64) (events : Nat) (epochs : Array (Array Epoch)) (votes : Array (Nat × Votes.Message))
    (t0 : Seen) : Seen := Id.run do
  let mut s := mix (seed0 * 0x9E3779B97F4A7C15 + 1)
  let es := epochs[(below s epochs.size.toUInt64).toNat]!
  s := mix s
  let self := (below s 7).toNat
  let mut root := base + below (mix s) 3
  let mut highest := root
  let mut pool : Pool := { Pool.empty with root := root }
  -- another validator's pool, which hears of the certificates this one makes only as they arrive
  let mut other : Pool := { Pool.empty with root := root }
  let mut out := Outbox.empty
  let mut now : UInt64 := 1000
  let mut made : Array Votes.Message := #[]
  let mut t := budgets seed0 t0
  for _ in [0:events] do
    s := mix s
    let what := below s 100
    s := mix s
    let r1 := s
    s := mix s
    let r2 := s
    s := mix s
    let r3 := s
    now := now + below r3 30
    if what < 55 then
      -- a vote arrives, on the connection of its signer, or now and then another's
      let (signer, m) := votes[(below r1 votes.size.toUInt64).toNat]!
      let on := if below r2 10 == 0 then (below r3 7).toNat else signer
      match rankFor EpochSchedule.mainnet es (nodeOf self) (nodeOf on) m.slot root highest with
      | none => t := { t with digest := fnvByte t.digest 0xEE }
      | some (e, rank) =>
        t := { t with counted := t.counted + 1, digest := fnv64 (fnv64 t.digest e.signers.epoch) rank.toUInt64 }
        if m.slot + rewardDelay <= root || m.slot > (if highest > root then highest else root) + 40 || e.rank (nodeOf on) != rank then
          t := { t with outOfReach := t.outOfReach + 1 }
        let (p2, c) := pool.vote e rank m version
        pool := p2
        match c with
        | none => pure ()
        | some cert =>
          t := { t with made := t.made + 1, digest := fnvBytes (fnvBytes (fnv64 (fnvByte t.digest cert.kind) cert.slot) cert.block) cert.bitmap }
          made := made.push cert
          out := out.add (cert.bitmap ++ cert.signature)
    else if what < 65 then
      -- a certificate arrives, here or at another validator: of a random kind, slot and bitmap
      let kind : UInt8 := 6 + (below r1 6).toUInt8
      let slot := root - 2 + below r2 12
      let mut roles : Array Nat := Array.emptyWithCapacity 6
      let mut q := r1
      for _ in [0:3 + (below r3 4).toNat] do
        q := mix q
        roles := roles.push (below q 3).toNat
      let c2 : Votes.Message := ⟨kind, slot, if kind == 7 || kind == 11 then ByteArray.empty else blockOf slot (below r3 2),
        (votes[0]!).2.signature, Votes.bitmapOf roles⟩
      if below r3 3 == 0 then
        let (p2, k) := pool.certificate EpochSchedule.mainnet es c2 version
        pool := p2
        t := t.bump k
        t := { t with digest := fnvByte t.digest k.toUInt8 }
      else
        let (p2, k) := other.certificate EpochSchedule.mainnet es c2 version
        other := p2
        t := t.bump k
        t := { t with digest := fnvByte t.digest k.toUInt8 }
    else if what < 72 then
      -- the root moves on
      root := root + below r1 3
      highest := if highest > root then highest else root
      pool := pool.prune root
      other := other.prune root
      t := { t with digest := fnv64 (fnv64 t.digest pool.tallies.size.toUInt64) pool.known.size.toUInt64 }
    else if what < 78 then
      -- a slot is ready to be built on
      highest := highest + 1 + below r1 4
    else if what < 86 then
      -- messages of this validator's to send, now and then a burst of them
      let n := if below r2 4 == 0 then 120 else 1
      for i in [0:n] do
        out := out.add (Wire.putU64 ByteArray.empty (r1 + i.toUInt64))
        if out.waiting.size - out.next > 250 then
          t := { t with overQueue := t.overQueue + 1 }
    else if what < 94 then
      -- time to send what the budget allows
      now := now + below r1 200
      let (o2, msgs) := out.due now
      out := o2
      t := { t with sent := t.sent + msgs.size }
      for m in msgs do
        t := { t with digest := fnvBytes t.digest m }
    else
      -- what the fallback votes and the rewards would be told of a slot
      let slot := base + 1 + below r1 4
      let (notar, skip) := pool.weights slot
      t := { t with digest := fnv64 (fnv64 t.digest skip) (pool.rewardWeight slot) }
      for x in notar do
        t := { t with digest := fnv64 (fnvBytes t.digest x.1) x.2 }
      if below r2 4 == 0 then
        match find es (slot / slotsPerEpoch) with
        | none => pure ()
        | some e => t := { t with digest := fnvBytes t.digest (pool.rewards e slot version) }
  -- whom it speaks to, as the root turns around the epochs' edges
  for k in [0:6] do
    let r := base - 10 + mix (seed0 + k.toUInt64) % 20 + (if k >= 3 then slotsPerEpoch - 30005 else 0)
    let ps := peers EpochSchedule.mainnet es r
    t := { t with digest := fnv64 t.digest ps.size.toUInt64 }
    for p in ps do
      t := { t with digest := fnvBytes t.digest p }
    t := { t with digest := fnvByte t.digest (if sending (k == 0) ps (nodeOf self) then 1 else 0) }
  -- a record read back: whole, of another identity, cut short
  let rec_ := Wire.putU64 (ByteArray.empty.push 1) root ++ Fast.zeroed 32 32
  let fileOk := nodeOf self ++ Fast.zeroed 8 8 ++ rec_
  for f in #[fileOk, nodeOf (self + 1) ++ Fast.zeroed 8 8 ++ rec_, fileOk.extract 0 (fileOk.size - 1), ByteArray.empty] do
    let d := match recordOf (nodeOf self) f with
      | none => fnvByte t.digest 0xDD
      | some r => fnvBytes t.digest r
    t := { t with digest := d }
  let d := fnv64 (fnv64 (fnv64 t.digest out.dropped) pool.root) other.known.size.toUInt64
  return { t with dropped := t.dropped + out.dropped.toNat, digest := d }

def summary (t : Seen) : String :=
  s!"votes counted {t.counted}, certificates made {t.made}; certificates that arrived: {t.certs[1]!} new, {t.certs[2]!} false, {t.certs[0]!} passed over; messages sent {t.sent}, dropped {t.dropped}; beyond the budget {t.overBudget}, beyond the queue {t.overQueue}, counted out of reach {t.outOfReach}; digest {t.digest}"

def main : IO Unit := do
  let keys : Array ByteArray := Array.replicate 6 (Fast.zeroed 48 48)
  -- three ways the validators may stand across epochs 1099 to 1101 (stake in rank order)
  let layouts : Array (Array Epoch) := #[
    #[Epoch.read 1100 (file #[0, 1, 2, 3, 4] #[50, 40, 30, 20, 10] keys),
      Epoch.read 1101 (file #[2, 3, 4, 5] #[60, 50, 10, 5] keys)],
    #[Epoch.read 1099 (file #[5, 4] #[70, 30] keys),
      Epoch.read 1100 (file #[3, 1, 0] #[100, 100, 100] keys)],
    #[Epoch.read 1100 (file #[1, 0, 5, 2, 4, 3] #[1, 1, 1, 1, 1, 1] keys),
      Epoch.read 1101 (file #[0, 1, 2, 3, 4, 5] #[9, 8, 7, 6, 5, 4] keys)]]
  let votes := votesFor 4 (Votes.cast (secretOf 0) 1 (base + 1) (blockOf (base + 1) 0) version).signature
  IO.println s!"{votes.size} votes from 6 validators, for 4 slots"
  let mut t := Seen.empty
  for k in [0:1000] do
    t := scenario k.toUInt64 60 layouts votes t
    if (k + 1) % 250 == 0 then
      IO.println s!"after {k + 1} histories: {summary t}"
