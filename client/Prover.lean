import Ipc
import Parallel
import Solana.Alpenglow

/-!
# Finality certificates checked aside

Following the chain (`leansol replay --live`), the executor makes a block final once a later block's footer
proves it is: a certificate whose BLS signatures carry enough of the stake (`Alpenglow.finalProven`). That check
adds up the keys of hundreds of validators and pairs points; done in the executor's loop, it holds up the next
block that came meanwhile. With `--certs-aside` it is done in a process of its own (`serve`): the executor asks
(`State.settle`), goes on executing blocks ahead of their being final, and takes each answer when it comes
(`State.poll`), for whichever block it is about (`State.answersFor`). The answer is `Alpenglow.finalProven` of the
same certificate, version and validators as the executor would have checked them with, so what is made final is
the same; only when the executor learns it changes. A request too large for the ring, a process that ended, or one
that does not answer for `patience` (then stopped): the executor checks the certificate itself, as without
`--certs-aside` (and every one after, but for a request too large).

A request: the block whose footer carries the certificate (its slot and id), the shred version, the epoch of the
validators, the validators (`votersBytes`; empty for those of the request before: they are sent only when they
change), and the footer's certificates as the block has them (`Alpenglow.parse` reads them again). An answer: the
slot, the id, and 1 if the certificate holds.
-/

namespace Prover

def putBytes (b data : ByteArray) : ByteArray := Fast.push32 b data.size.toUInt64 ++ data

def bytesAt (b : ByteArray) (o : UInt64) : ByteArray × UInt64 :=
  let len := Wire.u32 b o.toNat
  (b.extract (o + 4).toNat (o + 4 + len).toNat, o + 4 + len)

/-- Validators, each field with its length (a key may be empty: `Snapshot.Voter`), so that they come back as
they were whatever their sizes (`EpochStakes.toBytes` counts on 48-byte BLS keys and 32-byte collectors). -/
def votersBytes (voters : Array Snapshot.Voter) : ByteArray := Id.run do
  let mut b := Fast.push32 (ByteArray.emptyWithCapacity (200 * voters.size + 4)) voters.size.toUInt64
  for v in voters do
    b := Wire.putU64 (Wire.putU64 (putBytes (putBytes (putBytes (putBytes b v.vote) v.node) v.bls) v.collector) v.stake) v.commission
  return b

def votersOf (b : ByteArray) : Array Snapshot.Voter := Id.run do
  let count := (Wire.u32 b 0).toNat
  let mut voters : Array Snapshot.Voter := Array.emptyWithCapacity count
  let mut o : UInt64 := 4
  for _ in [0:count] do
    let (vote, o1) := bytesAt b o
    let (node, o2) := bytesAt b o1
    let (bls, o3) := bytesAt b o2
    let (collector, o4) := bytesAt b o3
    voters := voters.push ⟨vote, node, Wire.u64 b o4.toNat, bls, collector, Wire.u64 b (o4 + 8).toNat⟩
    o := o4 + 16
  return voters

def request (slot : UInt64) (id : ByteArray) (version epoch : UInt64) (voters certs : ByteArray) : ByteArray :=
  putBytes (putBytes (Wire.putU64 (Wire.putU64 (putBytes (Wire.putU64 ByteArray.empty slot) id) version) epoch) voters) certs

/-- The process: answers each request, until the executor ends. -/
def serve (ask hear : Ipc.Ring) : IO Unit := do
  let mut signers := Alpenglow.signers 0 (Array.emptyWithCapacity 0)
  repeat
    match ← ask.recv 1000 with
    | none => pure ()
    | some m =>
      let b := m.data
      let slot := Wire.u64 b 0
      let (id, o1) := bytesAt b 8
      let version := Wire.u64 b o1.toNat
      let epoch := Wire.u64 b (o1 + 8).toNat
      let (voters, o2) := bytesAt b (o1 + 16)
      let (certs, _) := bytesAt b o2
      if voters.size != 0 then
        signers := Alpenglow.signers epoch (votersOf voters)
      let holds := Alpenglow.finalProven (Alpenglow.parse certs) signers version
      let answer := (putBytes (Wire.putU64 ByteArray.empty slot) id).push (if holds then 1 else 0)
      while !(← hear.push 0 answer) do
        IO.sleep 1

/-- The executor's side: the rings, the process, the validators last sent (their epoch, and whether there were
any: none are sent again until there are), the request out (its block, and when it went), and the answers come
and not yet taken (`verdict`). -/
structure State where
  ask : Ipc.Ring
  hear : Ipc.Ring
  pid : UInt64
  sentEpoch : UInt64
  sentAny : Bool
  out : Bool
  outSlot : UInt64
  outId : ByteArray
  outAt : UInt64
  slots : Array UInt64
  ids : Array ByteArray
  holds : Array Bool
  deriving Inhabited

/-- None started (`pid` 0). -/
def none_ : State := ⟨⟨0, 0, 0, ⟨0⟩⟩, ⟨0, 0, 0, ⟨0⟩⟩, 0, 0, false, false, 0, ByteArray.empty, 0, Array.emptyWithCapacity 0,
  Array.emptyWithCapacity 0, Array.emptyWithCapacity 0⟩

def State.on (p : State) : Bool := p.pid != 0

/-- Takes `m`, an answer, in. -/
def State.took (p : State) (m : ByteArray) : State :=
  let slot := Wire.u64 m 0
  let (id, o) := bytesAt m 8
  let holds := Wire.u8 m o.toNat == 1
  let done := p.out && p.outSlot == slot && p.outId == id
  { p with slots := p.slots.push slot, ids := p.ids.push id, holds := p.holds.push holds, out := p.out && !done }

/-- Takes every answer that has come in. -/
def State.poll (p0 : State) : IO State := do
  let mut p := p0
  if p.on then
    repeat
      match ← p.hear.pop with
      | none => break
      | some m => p := p.took m.data
  return p

/-- Waits up to `ms` for an answer, if one is to come (else sleeps that long). -/
def State.wait (p : State) (ms : UInt64) : IO State := do
  if p.on && p.out then
    match ← p.hear.recv ms with
    | none => return p
    | some m => return p.took m.data
  IO.sleep ms.toUInt32
  return p

/-- Without the answers about blocks of `final` or before (made final, or passed over: never asked about again). -/
def State.prune (p : State) (final : UInt64) : State := Id.run do
  let mut slots : Array UInt64 := Array.emptyWithCapacity p.slots.size
  let mut ids : Array ByteArray := Array.emptyWithCapacity p.slots.size
  let mut hs : Array Bool := Array.emptyWithCapacity p.slots.size
  for hj : j in [0:p.slots.size] do
    if p.slots[j] > final then
      slots := slots.push p.slots[j]
      ids := ids.push (if h : j < p.ids.size then p.ids[j] else ByteArray.empty)
      hs := hs.push (if h : j < p.holds.size then p.holds[j] else false)
  return { p with slots := slots, ids := ids, holds := hs }

/-- The answer for the certificate of block (`slot`, `id`), if it came: taken out. -/
def State.verdict (p : State) (slot : UInt64) (id : ByteArray) : State × Option Bool := Id.run do
  for hk : k in [0:p.slots.size] do
    if p.slots[k] == slot && (if h : k < p.ids.size then p.ids[k] else ByteArray.empty) == id then
      let holds := if h : k < p.holds.size then p.holds[k] else false
      let mut slots : Array UInt64 := Array.emptyWithCapacity p.slots.size
      let mut ids : Array ByteArray := Array.emptyWithCapacity p.slots.size
      let mut hs : Array Bool := Array.emptyWithCapacity p.slots.size
      for hj : j in [0:p.slots.size] do
        if j != k then
          slots := slots.push p.slots[j]
          ids := ids.push (if h : j < p.ids.size then p.ids[j] else ByteArray.empty)
          hs := hs.push (if h : j < p.holds.size then p.holds[j] else false)
      return ({ p with slots := slots, ids := ids, holds := hs }, some holds)
  return (p, none)

/-- Asks whether the certificates `certs` of block (`slot`, `id`) prove it final, with the validators of `epoch`
(`voters`, sent if they are not those sent last), unless a request is out: one at a time. -/
def State.check (p : State) (slot : UInt64) (id : ByteArray) (version epoch : UInt64) (voters : Array Snapshot.Voter)
    (certs : ByteArray) : IO State := do
  if !p.on || p.out then
    return p
  let fresh := epoch != p.sentEpoch || !p.sentAny
  let message := request slot id version epoch (if fresh then votersBytes voters else ByteArray.empty) certs
  if !(← p.ask.push 0 message) then
    return p
  let now ← Sys.monoMs
  return { p with
    out := true, outSlot := slot, outId := id, outAt := now,
    sentEpoch := if fresh then epoch else p.sentEpoch, sentAny := if fresh then voters.size != 0 else p.sentAny }

/-- How long a request may be out before the process is taken to be stuck (ms). -/
def patience : UInt64 := 10000

/-- With the process on, the certificate of block (`slot`, `id`) not answered yet: asks about it, if no request is
out (`State.check`); and says why it must be checked here instead, if it must (else ""): the request too large to
send; or the process ended, or a request out for `patienceMs` unanswered (the process is then stopped). In those
two the state is off: every certificate is checked here from then on. -/
def State.settle (p : State) (slot : UInt64) (id : ByteArray) (version epoch : UInt64) (voters : Array Snapshot.Voter)
    (certs : ByteArray) (patienceMs : UInt64) : IO (State × String) := do
  if !p.on then
    return (p, "")
  if !p.out then
    let q ← p.check slot id version epoch voters certs
    if !q.out then
      return (q, "its certificate is too large to send to the process that checks them, and is checked here")
    return (q, "")
  let how ← Parallel.ended p.pid
  let waited := (← Sys.monoMs) - p.outAt
  if how == "" && waited < patienceMs then
    return (p, "")
  if how != "" then
    return (none_, s!"the process that checks certificates (pid {p.pid}) {how}: they are checked here from now on")
  Sys.kill p.pid 9
  for _ in [0:200] do
    if (← Parallel.ended p.pid) != "" then
      break
    IO.sleep 5
  return (none_, s!"the process that checks certificates (pid {p.pid}) has not answered in {waited} ms, and is stopped: they are checked here from now on")

/-- For each block waiting (`slots`, `ids`), the answer about its certificate, if one came; and the state without
the answers (those about no block waiting are dropped: blocks made final, passed over, or held no more). -/
def State.answersFor (p : State) (slots : Array UInt64) (ids : Array ByteArray) : State × Array (Option Bool) := Id.run do
  let mut out : Array (Option Bool) := Array.replicate slots.size none
  for hj : j in [0:p.slots.size] do
    let id := if h : j < p.ids.size then p.ids[j] else ByteArray.empty
    let holds := if h : j < p.holds.size then p.holds[j] else false
    for hk : k in [0:slots.size] do
      if slots[k] == p.slots[j] && (if h : k < ids.size then ids[k] else ByteArray.empty) == id then
        if h : k < out.size then
          out := out.set k (some holds) h
  return ({ p with slots := Array.emptyWithCapacity 0, ids := Array.emptyWithCapacity 0, holds := Array.emptyWithCapacity 0 }, out)

/-- Starts the process (`Sys.fork`; it dies with its parent), with rings for requests of up to `most` bytes. -/
def start (most : UInt64) : IO State := do
  let ask ← Ipc.Ring.createLazy 4 (most + 4096) (← Ipc.Waiter.create)
  let hear ← Ipc.Ring.create 64 256 (← Ipc.Waiter.create)
  let pid ← Sys.fork
  if pid == 0 then
    Sys.dieWithParent
    serve ask hear
    Sys.exit 0
  if Sys.isErr pid then
    return none_
  return { none_ with ask := ask, hear := hear, pid := pid }

end Prover
