import Prover

/-! `leansol replay --live --certs-aside` checks the certificates that make blocks final in a process of its
own (`Prover`), and `leansol replay` without `--live` too, asked ahead: its answer must be
`Alpenglow.finalProven` of the same certificate, version and validators, whatever they are, and says which version
and validators (their epoch and `Prover.digest`) it was checked with. Here a prover process is asked about good and bad certificates over 24 validators (BLS keys
from secrets of their own, as tests/bls_certs.lean makes them; two with no BLS key, and one with no fee
collector, which `Prover.votersBytes` must carry as they are), with the validators sent once for an epoch and
then not again, then another epoch's; each answer is set beside the check made here. Also: up to four requests
out at a time (a fifth is not sent, nor a second about the same block), an answer taken only for its own block,
and only if it was checked with the version and validators it would be checked with here, and those of blocks
made final dropped; an answer used for the block it is about after the executor moved on to another
(`State.answersFor`); and the certificate checked here instead (`State.settle`) when the request is too large for
the ring, when the process died, and when it is stuck (stopped with SIGSTOP: it is then killed, and gone). -/

open Bls12381

def count : Nat := 24

def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def secretOf (k : Nat) : UInt64 := (mix (k.toUInt64 + 77) >>> 1) ||| 1

def stakeOf (k : Nat) : UInt64 := 30000000000000000 / (k.toUInt64 + 25)

def bitmapOf (ranks : Array Nat) (n : Nat) : ByteArray := Id.run do
  let mut b := Fast.pushZeros (Fast.push16 (ByteArray.empty.push 0) n.toUInt64) ((n + 7) / 8)
  for r in ranks do
    b := b.set! (3 + r / 8) (b[3 + r / 8]! ||| (1 <<< (r % 8).toUInt8))
  return b

def ranksBelow (n : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity n
  for k in [0:n] do
    out := out.push k
  return out

/-- The validators with a BLS key, in rank order (stake falls with `k`): rank `r` is the `r`-th of them. -/
def keyed : Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity count
  for k in [0:count] do
    if k != 5 && k != 11 then
      out := out.push k
  return out

/-- The signatures of `message` by the validators `ks` (by `k`), added up. -/
def signed (message : ByteArray) (ks : Array Nat) : ByteArray := Id.run do
  let mut lo : UInt64 := 0
  let mut hi : UInt64 := 0
  for k in ks do
    let t := lo + secretOf k
    hi := hi + (if t < lo then 1 else 0)
    lo := t
  return ((hashToCurve message Alpenglow.voteDomain).scale #[lo, hi]).toBytes true

/-- A footer's certificates that `slot`'s block is final, by one aggregate (no rewards). -/
def certs (slot : UInt64) (block signature bitmap : ByteArray) : ByteArray :=
  let b := Wire.putU64 (ByteArray.empty.push 1) slot ++ block
  ((Wire.putU16 (b ++ signature) bitmap.size.toUInt64 ++ bitmap).push 0 |>.push 0).push 0

/-- Whether `s` has `part` in it. -/
def has (s part : String) : Bool := Id.run do
  let a := s.toUTF8
  let b := part.toUTF8
  for i in [0:a.size + 1] do
    if i + b.size <= a.size then
      let mut all := true
      for j in [0:b.size] do
        if a[i + j]! != b[j]! then
          all := false
      if all then
        return true
  return false

def saidOf (v : Option Prover.Answer) : String :=
  match v with
  | some x => if x.holds then "true" else "false"
  | none => "none"

/-- Asks `p` about block (`slot`, `id`) and waits for its answer. -/
def answer (p0 : Prover.State) (slot : UInt64) (id : ByteArray) (version epoch : UInt64) (voters : Array Snapshot.Voter)
    (c : ByteArray) : IO (Prover.State × Option Bool) := do
  let (p1, _) ← p0.check slot id version epoch (Prover.digest voters) voters c
  let mut p := p1
  for _ in [0:600] do
    p ← p.wait 100
    let (taken, found) := p.verdict slot id version epoch (Prover.digest voters)
    if found.isSome then
      return (taken, found)
  return (p, none)

def main : IO Unit := do
  let mut voters : Array Snapshot.Voter := Array.emptyWithCapacity count
  for k in [0:count] do
    let key := (generator.scale #[secretOf k]).toBytes false
    voters := voters.push ⟨Sha256.hash (ByteArray.empty.push k.toUInt8), Sha256.hash ((ByteArray.empty.push 1).push k.toUInt8),
      stakeOf k, (if k == 5 || k == 11 then ByteArray.empty else key), (if k == 7 then ByteArray.empty else Sha256.hash (ByteArray.empty.push 9)), 0⟩
  -- (another epoch's: the same validators but for the top four, whose stake moved to a newcomer)
  let mut others : Array Snapshot.Voter := Array.emptyWithCapacity count
  for hk : k in [4:count] do
    others := others.push voters[k]!
  others := others.push ⟨Sha256.hash "newcomer".toUTF8, Sha256.hash "newcomer node".toUTF8, 4 * stakeOf 0,
    (generator.scale #[secretOf 99]).toBytes false, ByteArray.empty, 0⟩
  let back := Prover.votersOf (Prover.votersBytes voters)
  let mut same := back.size == voters.size
  for hk : k in [0:min back.size voters.size] do
    let a := back[k]!
    let b := voters[k]!
    if a.vote != b.vote || a.node != b.node || a.stake != b.stake || a.bls != b.bls || a.collector != b.collector || a.commission != b.commission then
      same := false
  IO.println s!"validators through votersBytes and back: {if same then "the same" else "NOT the same"}"
  let version : UInt64 := 50093
  let slot : UInt64 := 477663900
  let block := Sha256.hash "a block".toUTF8
  let forBlock := Alpenglow.vote 1 slot block version
  let ranked := keyed.size
  let good := certs slot block (signed forBlock keyed) (bitmapOf (ranksBelow ranked) ranked)
  let few := certs slot block (signed forBlock #[0, 1, 2]) (bitmapOf (ranksBelow 3) ranked)
  let cases : Array (String × UInt64 × UInt64 × Array Snapshot.Voter × ByteArray) := #[
    ("all of them sign", 900, version, voters, good),
    ("the same, the validators not sent again", 900, version, voters, good),
    ("another shred version", 900, version + 1, voters, good),
    ("three sign", 900, version, voters, few),
    ("all sign, checked with another epoch's validators", 901, version, others, good),
    ("and with the first epoch's again", 900, version, voters, good)]
  let mut p ← Prover.start 16777216
  IO.println s!"the process started: {p.on}"
  let mut sent : Array Bool := Array.emptyWithCapacity cases.size
  for hc : c in [0:cases.size] do
    let (name, epoch, v, vs, cert) := cases[c]
    let here := Alpenglow.finalProven (Alpenglow.parse cert) (Alpenglow.signers epoch vs) v
    let before := p.sentEpoch
    let (q, there) ← answer p (slot + 10 + c.toUInt64) (Sha256.hash (ByteArray.empty.push c.toUInt8)) v epoch vs cert
    sent := sent.push (q.sentEpoch != before || c == 0)
    p := q
    let got := match there with
      | some x => x
      | none => false
    let said := if there.isNone then "no answer" else if got then "true" else "false"
    let agrees := there.isSome && got == here
    IO.println s!"{name}: here {here}, aside {said}{if agrees then "" else " (DIFFERENT)"}"
  let mut sentSaid := ""
  for x in sent do
    sentSaid := sentSaid ++ (if x then " yes" else " no")
  IO.println s!"validators sent with the requests:{sentSaid}"
  -- up to four at a time
  let dg := Prover.digest voters
  let mut sentAll : Array Bool := Array.emptyWithCapacity 6
  let mut q := p
  for k in [0:5] do
    let (q2, sent) ← q.check (5 + k.toUInt64) (Sha256.hash (ByteArray.empty.push (40 + k).toUInt8)) version 900 dg voters good
    q := q2
    sentAll := sentAll.push sent
  let (q3, again) ← q.check 5 (Sha256.hash (ByteArray.empty.push 40)) version 900 dg voters good
  q := q3
  let mut sentSaid2 := ""
  for x in sentAll do
    sentSaid2 := sentSaid2 ++ (if x then " yes" else " no")
  IO.println s!"five requests, sent:{sentSaid2}; out: {q.outSlots.size}; the first again: {again}"
  for _ in [0:600] do
    if !q.out then
      break
    q ← q.wait 100
  let x5 := Sha256.hash (ByteArray.empty.push 40)
  let (_, other) := q.verdict 5 (Sha256.hash "not x".toUTF8) version 900 dg
  let (_, stale) := q.verdict 5 x5 version 900 (Prover.digest others)
  let (_, otherVersion) := q.verdict 5 x5 (version + 1) 900 dg
  let (_, otherEpoch) := q.verdict 5 x5 version 901 dg
  let (_, its) := q.verdict 5 x5 version 900 dg
  IO.println s!"its answer taken for another block: {other.isSome}; with other validators: {stale.isSome}, another version: {otherVersion.isSome}, another epoch: {otherEpoch.isSome}; for its own: {its.isSome}; answers left: {q.answers.size}, once slots to 7 are final: {(q.prune 7).answers.size}"
  -- an answer about a block that is no longer the one checked: still used for it
  -- (asked about block 7, the answer waited for but not taken; then blocks 8, 7 and another of slot 7 wait; slot 5's
  -- answer, still there, is about none of them)
  let (late0, _) ← (q.prune 100).check 107 (Sha256.hash "a".toUTF8) version 900 dg voters good
  let mut late := late0
  for _ in [0:600] do
    if !late.out then
      break
    late ← late.wait 100
  let waitingSlots : Array UInt64 := #[108, 107, 107]
  let waitingIds : Array ByteArray := #[Sha256.hash "b".toUTF8, Sha256.hash "a".toUTF8, Sha256.hash "not a".toUTF8]
  let (cleared, verdicts) := late.answersFor waitingSlots waitingIds
  IO.println s!"answers for the blocks waiting (another, it, one of its slot held no more): {saidOf verdicts[0]!} {saidOf verdicts[1]!} {saidOf verdicts[2]!}; answers left: {cleared.answers.size}"
  -- a request too large for the ring
  -- (its slots 5 KB; the validators of this epoch four times over, some 17 KB)
  let small ← Prover.start 1024
  let mut many : Array Snapshot.Voter := Array.emptyWithCapacity (4 * count)
  for _ in [0:4] do
    for v in voters do
      many := many.push v
  let (small2, whySmall) ← small.settle 9 (Sha256.hash "c".toUTF8) version 902 (Prover.digest many) many good 10000
  IO.println s!"a request too large: checked here: {whySmall != ""}, the process still on: {small2.on}"
  -- a process that died
  let dying ← Prover.start 16777216
  let (dying2, _) ← dying.settle 10 (Sha256.hash "d".toUTF8) version 900 dg voters good 10000
  Sys.kill dying2.pid 9
  let mut d := dying2
  let mut whyDied := ""
  for _ in [0:400] do
    if whyDied != "" then
      break
    IO.sleep 5
    let (d2, why) ← d.settle 10 (Sha256.hash "d".toUTF8) version 900 (Prover.digest voters) voters good 10000
    d := d2
    whyDied := why
  IO.println s!"a process that died: checked here: {whyDied != ""}, saying it was killed by signal 9: {has whyDied "killed by signal 9"}, off: {!d.on}"
  -- a process stuck
  let stuck ← Prover.start 16777216
  Sys.kill stuck.pid 19
  let (stuck2, whyFirst) ← stuck.settle 11 (Sha256.hash "e".toUTF8) version 900 dg voters good 300
  let mut st := stuck2
  let mut whyStuck := ""
  for _ in [0:400] do
    if whyStuck != "" then
      break
    IO.sleep 5
    let (st2, why) ← st.settle 11 (Sha256.hash "e".toUTF8) version 900 dg voters good 300
    st := st2
    whyStuck := why
  let gone ← Parallel.ended stuck.pid
  IO.println s!"a process stuck: asked first: {whyFirst == ""}, then checked here: {whyStuck != ""}, saying it did not answer: {has whyStuck "has not answered"}, off: {!st.on}, the process gone: {gone != ""}"
