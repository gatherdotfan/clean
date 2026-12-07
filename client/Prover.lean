import Ipc
import Parallel
import Solana.Alpenglow

/-!
# Finality certificates checked aside

The executor makes a block final once a later block's footer proves it is: a certificate whose BLS signatures
carry enough of the stake (`Alpenglow.finalProven`). That check adds up the keys of hundreds of validators and
pairs points; done in the executor's loop, it holds up the next block. Here it is done in a process of its own
(`serve`): the executor asks about the certificates of the blocks it holds ahead of needing them (`State.check`,
up to `most` out at a time), and takes each answer when it comes (`State.poll`, `State.take`). Following the
chain (`leansol replay --live --certs-aside`) it goes on executing blocks ahead of their being final meanwhile
(`State.settle`, `State.answersFor`); replaying saved blocks (without `--live`), it takes the answer for the block
it executes next, mostly come by then.

The answer is `Alpenglow.finalProven` of the same certificate, version and validators as the executor would have
checked them with: it says which version, which epoch's validators and which of them (`digest`) it was checked
with, and the executor takes it only if they are those it would check with now (`Answer.fits`); so what is made
final is the same, only when the executor learns it changes. An answer that does not fit, a request too large
for the ring, a process that ended, or one that does not answer for `patience` (then stopped): the executor
checks the certificate itself (and every one after, if the process is gone).

A request: the block whose footer carries the certificate (its slot and id), the shred version, the epoch of the
validators and their `digest`, the validators (`votersBytes`; empty for those of the request before: they are
sent only when they change), and the footer's certificates as the block has them (`Alpenglow.parse` reads them
again). An answer: the slot, the id, the version, the epoch and digest of the validators it was checked with, and
1 if the certificate holds.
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

/-- Mixes `x` into `h` (a 64-bit hash step). -/
def mixIn (h x : UInt64) : UInt64 :=
  let z := (h ^^^ x) + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def mixBytes (h0 : UInt64) (b : ByteArray) : UInt64 := Id.run do
  let mut h := mixIn h0 b.size.toUInt64
  for k in [0:b.size / 8] do
    h := mixIn h (Wire.u64 b (8 * k))
  for i in [8 * (b.size / 8):b.size] do
    h := mixIn h (Wire.u8 b i)
  return h

/-- Which validators these are, in 64 bits: every field of every one, in order. Two lists with the same digest
are taken to be the same (the executor's own lists, not anyone's choosing). -/
def digest (voters : Array Snapshot.Voter) : UInt64 := Id.run do
  let mut h := mixIn 0 voters.size.toUInt64
  for v in voters do
    h := mixBytes (mixBytes (mixBytes (mixBytes h v.vote) v.node) v.bls) v.collector
    h := mixIn (mixIn h v.stake) v.commission
  return h

def request (slot : UInt64) (id : ByteArray) (version epoch digest : UInt64) (voters certs : ByteArray) : ByteArray :=
  putBytes (putBytes (Wire.putU64 (Wire.putU64 (Wire.putU64 (putBytes (Wire.putU64 ByteArray.empty slot) id) version) epoch) digest) voters) certs

/-- An answer: the block, what its certificate was checked with, and whether it holds. -/
structure Answer where
  slot : UInt64
  id : ByteArray
  version : UInt64
  epoch : UInt64
  digest : UInt64
  holds : Bool
  deriving Inhabited

def Answer.bytes (a : Answer) : ByteArray :=
  (Wire.putU64 (Wire.putU64 (Wire.putU64 (putBytes (Wire.putU64 ByteArray.empty a.slot) a.id) a.version) a.epoch) a.digest).push
    (if a.holds then 1 else 0)

def Answer.ofBytes (m : ByteArray) : Answer :=
  let (id, o) := bytesAt m 8
  ⟨Wire.u64 m 0, id, Wire.u64 m o.toNat, Wire.u64 m (o + 8).toNat, Wire.u64 m (o + 16).toNat, Wire.u8 m (o + 24).toNat == 1⟩

/-- Was the certificate checked with the version, epoch and validators (by their `digest`) the executor would
check it with now? Only then is the answer its answer. -/
def Answer.fits (a : Answer) (version epoch digest : UInt64) : Bool :=
  a.version == version && a.epoch == epoch && a.digest == digest

/-- The process: answers each request, until the executor ends. -/
def serve (ask hear : Ipc.Ring) : IO Unit := do
  let mut signers := Alpenglow.signers 0 (Array.emptyWithCapacity 0)
  let mut sentDigest : UInt64 := digest (Array.emptyWithCapacity 0)
  repeat
    match ← ask.recv 1000 with
    | none => pure ()
    | some m =>
      let b := m.data
      let slot := Wire.u64 b 0
      let (id, o1) := bytesAt b 8
      let version := Wire.u64 b o1.toNat
      let epoch := Wire.u64 b (o1 + 8).toNat
      let d := Wire.u64 b (o1 + 16).toNat
      let (voters, o2) := bytesAt b (o1 + 24)
      let (certs, _) := bytesAt b o2
      if voters.size != 0 then
        signers := Alpenglow.signers epoch (votersOf voters)
        sentDigest := d
      let holds := Alpenglow.finalProven (Alpenglow.parse certs) signers version
      let answer : Answer := ⟨slot, id, version, signers.epoch, sentDigest, holds⟩
      while !(← hear.push 0 answer.bytes) do
        IO.sleep 1

/-- How many requests may be out at a time (the request ring's slots). -/
def most : Nat := 4

/-- The executor's side: the rings, the process, the validators last sent (their epoch and digest, and whether
there were any: none are sent again until they change), the requests out (their blocks, and when each went), and
the answers come and not yet taken; and the validators the executor last worked out (`RunReplay.certValidators`),
kept with the process off too. -/
structure State where
  ask : Ipc.Ring
  hear : Ipc.Ring
  pid : UInt64
  sentEpoch : UInt64
  sentDigest : UInt64
  sentAny : Bool
  outSlots : Array UInt64
  outIds : Array ByteArray
  outAts : Array UInt64
  answers : Array Answer
  /-- the validators of an epoch the executor last worked out for certificates, and their digest (`digest`):
  kept while the epoch stays the same (`knownAny`: there are any) -/
  knownEpoch : UInt64
  knownVoters : Array Snapshot.Voter
  knownDigest : UInt64
  knownAny : Bool
  deriving Inhabited

/-- None started (`pid` 0). -/
def none_ : State := ⟨⟨0, 0, 0, ⟨0⟩⟩, ⟨0, 0, 0, ⟨0⟩⟩, 0, 0, 0, false, Array.emptyWithCapacity 0, Array.emptyWithCapacity 0,
  Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, 0, Array.emptyWithCapacity 0, 0, false⟩

/-- Off (as `none_`), keeping the validators known (`knownVoters`). -/
def State.off (p : State) : State :=
  { none_ with knownEpoch := p.knownEpoch, knownVoters := p.knownVoters, knownDigest := p.knownDigest,
               knownAny := p.knownAny }

def State.on (p : State) : Bool := p.pid != 0

/-- Is a request out? -/
def State.out (p : State) : Bool := p.outSlots.size != 0

/-- Is a request about block (`slot`, `id`) out? -/
def State.asked (p : State) (slot : UInt64) (id : ByteArray) : Bool := Id.run do
  for hk : k in [0:p.outSlots.size] do
    if p.outSlots[k] == slot && (if h : k < p.outIds.size then p.outIds[k] else ByteArray.empty) == id then
      return true
  return false

/-- Has an answer about block (`slot`, `id`) come, not yet taken? -/
def State.answered (p : State) (slot : UInt64) (id : ByteArray) : Bool := Id.run do
  for a in p.answers do
    if a.slot == slot && a.id == id then
      return true
  return false

/-- Takes `m`, an answer, in: its request is no longer out. -/
def State.took (p : State) (m : ByteArray) : State := Id.run do
  let a := Answer.ofBytes m
  let mut slots : Array UInt64 := Array.emptyWithCapacity p.outSlots.size
  let mut ids : Array ByteArray := Array.emptyWithCapacity p.outSlots.size
  let mut ats : Array UInt64 := Array.emptyWithCapacity p.outSlots.size
  let mut done := false
  for hk : k in [0:p.outSlots.size] do
    let id := if h : k < p.outIds.size then p.outIds[k] else ByteArray.empty
    if !done && p.outSlots[k] == a.slot && id == a.id then
      done := true
    else
      slots := slots.push p.outSlots[k]
      ids := ids.push id
      ats := ats.push (if h : k < p.outAts.size then p.outAts[k] else 0)
  return { p with outSlots := slots, outIds := ids, outAts := ats, answers := p.answers.push a }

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
  let mut kept : Array Answer := Array.emptyWithCapacity p.answers.size
  for a in p.answers do
    if a.slot > final then
      kept := kept.push a
  return { p with answers := kept }

/-- The answer about block (`slot`, `id`), if it came: taken out. -/
def State.take (p : State) (slot : UInt64) (id : ByteArray) : State × Option Answer := Id.run do
  let mut kept : Array Answer := Array.emptyWithCapacity p.answers.size
  let mut found : Option Answer := none
  for a in p.answers do
    if found.isNone && a.slot == slot && a.id == id then
      found := some a
    else
      kept := kept.push a
  return ({ p with answers := kept }, found)

/-- Whether the certificate of block (`slot`, `id`) holds, if its answer came and was checked with `version`,
`epoch` and the validators of `digest` (`Answer.fits`): taken out either way. -/
def State.verdict (p : State) (slot : UInt64) (id : ByteArray) (version epoch digest : UInt64) : State × Option Bool :=
  let (q, a) := p.take slot id
  match a with
  | some x => (q, if x.fits version epoch digest then some x.holds else none)
  | none => (q, none)

/-- Asks whether the certificates `certs` of block (`slot`, `id`) prove it final, with the validators of `epoch`
(`voters`, whose `digest` is `d`; sent if they are not those sent last), unless `most` requests are out or one
about that block is. Says whether it was sent. -/
def State.check (p : State) (slot : UInt64) (id : ByteArray) (version epoch d : UInt64) (voters : Array Snapshot.Voter)
    (certs : ByteArray) : IO (State × Bool) := do
  if !p.on || p.outSlots.size >= most || p.asked slot id then
    return (p, false)
  let fresh := epoch != p.sentEpoch || d != p.sentDigest || !p.sentAny
  let message := request slot id version epoch d (if fresh then votersBytes voters else ByteArray.empty) certs
  if !(← p.ask.push 0 message) then
    return (p, false)
  let now ← Sys.monoMs
  return ({ p with
    outSlots := p.outSlots.push slot, outIds := p.outIds.push id, outAts := p.outAts.push now,
    sentEpoch := if fresh then epoch else p.sentEpoch, sentDigest := if fresh then d else p.sentDigest,
    sentAny := if fresh then voters.size != 0 else p.sentAny }, true)

/-- How long a request may be out before the process is taken to be stuck (ms). -/
def patience : UInt64 := 10000

/-- With the process on: if it ended, or the oldest request out has gone unanswered for `patienceMs` (the process
is then stopped), the state is off and why (every certificate is checked here from then on); else "". -/
def State.health (p : State) (patienceMs : UInt64) : IO (State × String) := do
  if !p.on then
    return (p, "")
  let how ← Parallel.ended p.pid
  let oldest := if h : 0 < p.outAts.size then p.outAts[0] else 0
  let now ← Sys.monoMs
  let waited := if p.out then now - oldest else 0
  if how == "" && waited < patienceMs then
    return (p, "")
  if how != "" then
    return (p.off, s!"the process that checks certificates (pid {p.pid}) {how}: they are checked here from now on")
  Sys.kill p.pid 9
  for _ in [0:200] do
    if (← Parallel.ended p.pid) != "" then
      break
    IO.sleep 5
  return (p.off, s!"the process that checks certificates (pid {p.pid}) has not answered in {waited} ms, and is stopped: they are checked here from now on")

/-- With the process on, the certificate of block (`slot`, `id`) not answered yet: asks about it, if it is not
asked already and fewer than `most` are out (`State.check`); and says why it must be checked here instead, if it
must (else ""): the request too large to send; or the process ended, or a request out for `patienceMs`
unanswered (`State.health`). In those two the state is off: every certificate is checked here from then on. -/
def State.settle (p : State) (slot : UInt64) (id : ByteArray) (version epoch d : UInt64) (voters : Array Snapshot.Voter)
    (certs : ByteArray) (patienceMs : UInt64) : IO (State × String) := do
  if !p.on then
    return (p, "")
  if !p.asked slot id && p.outSlots.size < most then
    let (q, sent) ← p.check slot id version epoch d voters certs
    if !sent then
      return (q, "its certificate is too large to send to the process that checks them, and is checked here")
    return (q, "")
  p.health patienceMs

/-- For each block waiting (`slots`, `ids`), the answer about its certificate, if one came; and the state without
the answers (those about no block waiting are dropped: blocks made final, passed over, or held no more). -/
def State.answersFor (p : State) (slots : Array UInt64) (ids : Array ByteArray) : State × Array (Option Answer) := Id.run do
  let mut out : Array (Option Answer) := Array.replicate slots.size none
  for a in p.answers do
    for hk : k in [0:slots.size] do
      if slots[k] == a.slot && (if h : k < ids.size then ids[k] else ByteArray.empty) == a.id then
        if h : k < out.size then
          out := out.set k (some a) h
  return ({ p with answers := Array.emptyWithCapacity 0 }, out)

/-- Starts the process (`Sys.fork`; it dies with its parent), with rings for `most` requests of up to `bytes` bytes. -/
def start (bytes : UInt64) : IO State := do
  let ask ← Ipc.Ring.createLazy most.toUInt64 (bytes + 4096) (← Ipc.Waiter.create)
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
