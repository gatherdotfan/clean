import Solana.Votes
import Solana.Voter
import Solana.EpochSchedule

/-!
# What the voting service decides

`leansol vote` exchanges votes with the other validators over QUIC and acts on them by the rules of
`Voter`. This is what it decides that is not sockets and files:

* **with whom**: the validators of the root's epoch, and also of the next one in its last 30,000
  slots and of the one before in its first 8 (`peers`);
* **how fast**: at most 50 datagrams a second to each, which is what validators take from one
  another without dropping any (`Outbox`);
* **what to make of what arrives**. A vote counts as its connection's, whose identity the handshake
  proved; it is counted for a slot near the root, from a validator of that slot's epoch, once, and not
  if it contradicts a vote the same validator cast in the slot, by the rules Agave's pool keeps
  (`rankFor`, `Tally.admits`, `Pool.vote`). When votes of three fifths of the stake agree, their
  signatures added up are a certificate, which is checked like any other before it is used. The second
  votes count too: votes to notarize a block and to notarize it as a fallback make, together, a
  notarize-fallback certificate, and votes to skip a slot and to skip it as a fallback a skip
  certificate, each signer marked in the bitmap as having cast the one or the other. A certificate that
  arrives is checked against the slot's epoch's validators, and used and sent on only the first time
  (`Pool.certificate`).
-/

namespace VoteService

/-- How many slots after a slot the block comes whose footer rewards those who voted in it. -/
def rewardDelay : UInt64 := 8

/-- A validator of an epoch: its vote account, its identity, its BLS key (48 bytes), its stake. -/
structure Member where
  vote : ByteArray
  node : ByteArray
  bls : ByteArray
  stake : UInt64
  deriving Inhabited

/-- An epoch's validators in rank order (most stake first), and their keys for checking certificates. -/
structure Epoch where
  members : Array Member
  signers : Alpenglow.Signers
  deriving Inhabited

/-- An epoch's validators from the file the executor writes: 120 bytes each, in rank order. -/
def Epoch.read (epoch : UInt64) (b : ByteArray) : Epoch := Id.run do
  let mut members : Array Member := Array.emptyWithCapacity (b.size / 120)
  let mut keys : Array Bls12381.Point := Array.emptyWithCapacity (b.size / 120)
  let mut stakes : Array UInt64 := Array.emptyWithCapacity (b.size / 120)
  let mut all := Bls12381.Point.infinity
  let mut total : UInt64 := 0
  for k in [0:b.size / 120] do
    let o := 120 * k
    let m : Member := ⟨b.extract o (o + 32), b.extract (o + 32) (o + 64), b.extract (o + 64) (o + 112), Wire.u64 b (o + 112)⟩
    let key := match Bls12381.Point.ofBytes m.bls with
      | some p => p
      | none => Bls12381.Point.infinity
    members := members.push m
    keys := keys.push key
    stakes := stakes.push m.stake
    all := all.add key
    total := total + m.stake
  return ⟨members, ⟨epoch, keys, stakes, all, total⟩⟩

/-- The rank of the validator with identity `node`, or the number of validators if it is not one. -/
def Epoch.rank (e : Epoch) (node : ByteArray) : Nat := Id.run do
  for h : k in [0:e.members.size] do
    if e.members[k].node == node then
      return k
  return e.members.size

/-- This validator's rank: that of its vote account, listed with its identity and its BLS key (else it
cannot vote in the epoch, spec 3.1); the number of validators if it is not among them. -/
def Epoch.own (e : Epoch) (vote node bls : ByteArray) : Nat := Id.run do
  for h : k in [0:e.members.size] do
    let m := e.members[k]
    if m.vote == vote && m.node == node && m.bls == bls then
      return k
  return e.members.size

def find (epochs : Array Epoch) (epoch : UInt64) : Option Epoch := Id.run do
  for e in epochs do
    if e.signers.epoch == epoch then
      return some e
  return none

def among (list : Array ByteArray) (x : ByteArray) : Bool := Id.run do
  for y in list do
    if y == x then
      return true
  return false

/-- The identities votes are exchanged with when the root is `root` (spec 5.4): the validators of the
root's epoch; in its first 8 slots also those of the epoch before, and in its last 30,000 those of the
next; of each epoch only if its validators are known. Epochs are as the cluster's schedule lays them out. -/
def peers (schedule : EpochSchedule.Schedule) (epochs : Array Epoch) (root : UInt64) : Array ByteArray := Id.run do
  let epoch := schedule.epochOf root
  let into := schedule.into root
  let last := schedule.inLast 30000 root
  let mut out : Array ByteArray := Array.emptyWithCapacity 1024
  for e in epochs do
    let n := e.signers.epoch
    if n == epoch || (n + 1 == epoch && into < 8) || (n == epoch + 1 && last) then
      -- (an epoch's identities are all different: only a second epoch's are compared with the first's)
      let first := out.size == 0
      for m in e.members do
        if first || !(among out m.node) then
          out := out.push m.node
  return out

/-- Whether votes and certificates go out: not in shadow, and only from a validator among the peers
(one that is not dials no one and sends nothing; spec 5.4). -/
def sending (shadow : Bool) (peers : Array ByteArray) (self : ByteArray) : Bool := !shadow && among peers self

-- ---------------------------------------------------------------------------- how fast

/-- A budget of datagrams, in thousandths of one, and when it was last counted (ms). -/
structure Bucket where
  left : UInt64
  at_ : UInt64
  deriving Inhabited

/-- Spends a datagram's worth at `now`, if there is one: the budget grows by `rate` a second, to `burst` at most. -/
def Bucket.take (b : Bucket) (rate burst now : UInt64) : Bucket × Bool :=
  let grown := b.left + (if now > b.at_ then (now - b.at_) * rate else 0)
  let left := if grown > 1000 * burst then 1000 * burst else grown
  if left >= 1000 then (⟨left - 1000, now⟩, true) else (⟨left, now⟩, false)

/-- What a validator takes from another without dropping any: 50 datagrams a second (spec 5.6). -/
def perSecond : UInt64 := 50

/-- Messages for every peer, in order: those from `next` on wait for the budget. -/
structure Outbox where
  waiting : Array ByteArray
  next : Nat
  budget : Bucket
  dropped : UInt64
  deriving Inhabited

def Outbox.empty : Outbox := ⟨Array.emptyWithCapacity 64, 0, ⟨1000 * perSecond, 0⟩, 0⟩

/-- Adds a message, unless 250 wait already (the queue validators keep is as long, and drops the same way). -/
def Outbox.add (o : Outbox) (m : ByteArray) : Outbox :=
  if o.waiting.size - o.next >= 250 then { o with dropped := o.dropped + 1 } else { o with waiting := o.waiting.push m }

/-- The messages that may go at `now`, in order, within the budget; the others wait. -/
def Outbox.due (o : Outbox) (now : UInt64) : Outbox × Array ByteArray := Id.run do
  let w := o.waiting
  let mut budget := o.budget
  let mut next := o.next
  let mut out : Array ByteArray := Array.emptyWithCapacity 4
  while h : next < w.size do
    let (b, ok) := budget.take perSecond perSecond now
    budget := b
    if !ok then
      break
    out := out.push w[next]
    next := next + 1
  if next == w.size then
    return ({ o with waiting := Array.emptyWithCapacity 64, next := 0, budget := budget }, out)
  return ({ o with next := next, budget := budget }, out)

-- ---------------------------------------------------------------------------- what arrives

/-- The epoch and rank of the validator whose connection a vote of `slot` came on (proven to be `node`),
if the vote is to be counted (spec 7.3): not this validator's own (`self`); for a slot after the root
(or less than eight before it, for the rewards of the block that many slots on), and at most 40 past
the highest slot that has been ready to be built on; from a validator of the slot's epoch. -/
def rankFor (schedule : EpochSchedule.Schedule) (epochs : Array Epoch) (self node : ByteArray) (slot root highest : UInt64) : Option (Epoch × Nat) := Id.run do
  if node == self || slot + rewardDelay <= root || slot > (if highest > root then highest else root) + 40 then
    return none
  match find epochs (schedule.epochOf slot) with
  | none => return none
  | some e =>
    let k := e.rank node
    return if k < e.members.size then some (e, k) else none

/-- The votes heard for one message (a kind, and the block it names if any) in a slot: from which
ranks (a byte each: 1 where it voted and is counted, 2 where its signature was found false), their
signatures added up, their stake, the certificates made of them (bits: 1 at three fifths, 2 at four
fifths), and each counted rank's signature, to find a false one by when what they add up to does not
hold (`cleanHeard`). -/
structure Heard where
  kind : UInt8
  block : ByteArray
  ranks : ByteArray
  signature : Bls12381.Point
  stake : UInt64
  made : UInt8
  sigs : Array (Nat × ByteArray)
  deriving Inhabited

/-- One slot's votes: what each rank voted in it (bits: 1 for a block, 2 final, 4 skip, 8 skip as a fallback,
and from 16 on the number of blocks it voted for as a fallback), and the votes by message. -/
structure Tally where
  slot : UInt64
  marks : ByteArray
  heard : Array Heard
  deriving Inhabited

/-- The votes heard in the slots from the root on, and the certificates known for them (kind, slot, block). -/
structure Pool where
  root : UInt64
  tallies : Array Tally
  known : Array Voter.Act
  deriving Inhabited

def Pool.empty : Pool := ⟨0, Array.emptyWithCapacity 64, Array.emptyWithCapacity 256⟩

def Pool.knows (p : Pool) (kind : UInt8) (slot : UInt64) (block : ByteArray) : Bool := Id.run do
  for c in p.known do
    if c.kind == kind && c.slot == slot && c.id == block then
      return true
  return false

/-- Forgets what is about the slots before `root`, but the votes of those whose rewards are still to come. -/
def Pool.prune (p : Pool) (root : UInt64) : Pool := Id.run do
  let mut tallies : Array Tally := Array.emptyWithCapacity p.tallies.size
  for t in p.tallies do
    if t.slot + rewardDelay > root then
      tallies := tallies.push t
  let mut known : Array Voter.Act := Array.emptyWithCapacity p.known.size
  for c in p.known do
    if c.slot >= root then
      known := known.push c
  return ⟨root, tallies, known⟩

/-- The mark of a vote of `kind` among a rank's marks in a slot (`Tally.marks`); a notarize-fallback
vote is counted from 16 on instead. -/
def markOf (kind : UInt8) : UInt8 :=
  if kind == 1 then 1 else if kind == 2 then 2 else if kind == 3 then 4 else if kind == 5 then 8 else 0

/-- The votes heard for a message, if any. -/
def findHeard (hs : Array Heard) (kind : UInt8) (block : ByteArray) : Option Heard := Id.run do
  for x in hs do
    if x.kind == kind && x.block == block then
      return some x
  return none

/-- `x` in place of the votes heard for its message, or after the others if there were none. -/
def putHeard (hs : Array Heard) (x : Heard) : Array Heard := Id.run do
  let mut out : Array Heard := Array.emptyWithCapacity (hs.size + 1)
  let mut placed := false
  for y in hs do
    if y.kind == x.kind && y.block == x.block then
      out := out.push x
      placed := true
    else
      out := out.push y
  if !placed then
    out := out.push x
  return out

/-- Did rank `rank` vote `kind` for `block` in the slot (counted, or found to carry a false signature)? -/
def Tally.cast (t : Tally) (kind : UInt8) (block : ByteArray) (rank : Nat) : Bool :=
  match findHeard t.heard kind block with
  | none => false
  | some x => Wire.u8 x.ranks rank != 0

/-- The roles of a certificate's signers of one kind of vote: 1 for each rank counted. -/
def rolesOf (x : Heard) : Array Nat := Id.run do
  let mut roles : Array Nat := Array.emptyWithCapacity x.ranks.size
  for r in x.ranks do
    roles := roles.push (if r == 1 then 1 else 0)
  return roles

/-- The BLS key of rank `r` (the point at infinity if there is none, or it did not parse). -/
def keyAt (e : Epoch) (r : Nat) : Bls12381.Point :=
  if hr : r < e.signers.keys.size then e.signers.keys[r] else Bls12381.Point.infinity

/-- Has some vote of `x` a validator with a key to check it against? -/
def anyKeyed (e : Epoch) (x : Heard) : Bool := Id.run do
  for v in x.sigs do
    if !(keyAt e v.1).isInfinity then
      return true
  return false

/-- Do the votes of `x` from `lo` to `hi` hold together (`h`: the message hashed to the curve)? -/
def sumHolds (e : Epoch) (x : Heard) (slot : UInt64) (h : Bls12381.Point) (lo hi : Nat) : Bool := Id.run do
  let mut keys := Bls12381.Point.infinity
  let mut sum := Bls12381.Point.infinity
  for hi2 : i in [0:x.sigs.size] do
    if lo <= i && i < hi then
      let key := keyAt e (x.sigs[i]'hi2.upper).1
      if key.isInfinity then
        return false
      keys := keys.add key
      sum := sum.add (Votes.point ⟨x.kind, slot, x.block, (x.sigs[i]'hi2.upper).2, ByteArray.empty⟩)
  return hi > lo && Bls12381.pairingsCancel #[keys, Bls12381.generator.neg] #[h, sum]

/-- Is the vote of `x` at `i` true on its own: a point of the group, and its validator's signature? -/
def voteHolds (e : Epoch) (x : Heard) (slot version : UInt64) (i : Nat) : Bool :=
  if hi2 : i < x.sigs.size then
    !(keyAt e (x.sigs[i]'hi2).1).isInfinity &&
      Votes.holds ⟨x.kind, slot, x.block, (x.sigs[i]'hi2).2, ByteArray.empty⟩ (keyAt e (x.sigs[i]'hi2).1) version
  else true

def hasIndex (l : Array Nat) (i : Nat) : Bool := Id.run do
  for b in l do
    if b == i then
      return true
  return false

/-- The votes `x` (of `slot`) with every false signature taken out. Their signatures were added up
unchecked (checking each as it comes would take 20 ms a vote); when the sum does not hold, it is split in
halves, and each half that does not hold again, down to single votes, which are checked one by one. One
false signature among `n` costs about `2 log n` checks. A rank found false is marked (2): it is no longer
counted, and its votes for this message are refused from then on. -/
def cleanHeard (e : Epoch) (x : Heard) (slot version : UInt64) : Heard := Id.run do
  let n := x.sigs.size
  let keyed := anyKeyed e x
  -- (the message is hashed only if some vote has a validator with a key to check it against)
  let h := if keyed then Bls12381.hashToCurve (Alpenglow.vote x.kind slot x.block version) Alpenglow.voteDomain else Bls12381.Point.infinity
  if n == 0 || sumHolds e x slot h 0 n then
    return x
  if !keyed then
    -- (no vote can be checked: none is counted)
    let mut ranks := x.ranks
    for v in x.sigs do
      ranks := if hr : v.1 < ranks.size then ranks.set v.1 2 hr else ranks
    return { x with ranks := ranks, sigs := Array.emptyWithCapacity 1, signature := Bls12381.Point.infinity, stake := 0 }
  let mut bad : Array Nat := Array.emptyWithCapacity 1
  -- (the ranges still to look into: the first `top` of `work`)
  let mut work : Array (Nat × Nat) := #[(0, n)]
  let mut top : Nat := 1
  for _ in [0:4 * n + 4] do
    if top == 0 then
      break
    let w : Nat × Nat := if hw : top - 1 < work.size then work[top - 1] else (0, 0)
    top := top - 1
    let lo := w.1
    let hi := w.2
    if hi - lo <= 1 then
      if !(voteHolds e x slot version lo) then
        bad := bad.push lo
    else
      let mid := hi - (hi - lo) / 2
      let left := sumHolds e x slot h lo mid
      let right := sumHolds e x slot h mid hi
      if !left then
        if hw : top < work.size then
          work := work.set top (lo, mid) hw
          top := top + 1
        else
          work := work.push (lo, mid)
          top := work.size
      if !right then
        if hw : top < work.size then
          work := work.set top (mid, hi) hw
          top := top + 1
        else
          work := work.push (mid, hi)
          top := work.size
      if left && right then
        -- (the whole does not hold, and each half does: some point is not on the curve, so each is checked)
        for i in [0:n] do
          if lo <= i && i < hi && !(voteHolds e x slot version i) then
            bad := bad.push i
  let mut ranks := x.ranks
  let mut sigs : Array (Nat × ByteArray) := Array.emptyWithCapacity n
  let mut sum := Bls12381.Point.infinity
  let mut stake : UInt64 := 0
  for hi2 : i in [0:n] do
    let v := x.sigs[i]'hi2.upper
    if hasIndex bad i then
      ranks := if hr : v.1 < ranks.size then ranks.set v.1 2 hr else ranks
    else
      sigs := sigs.push v
      sum := sum.add (Votes.point ⟨x.kind, slot, x.block, v.2, ByteArray.empty⟩)
      stake := stake + (if hm : v.1 < e.members.size then e.members[v.1].stake else 0)
  return { x with ranks := ranks, sigs := sigs, signature := sum, stake := stake }

/-- May rank `rank` vote `m` in the slot, after what it voted there before? The rules of Agave's pool
(spec 7.4): one vote to notarize, and not after a skip, nor for a block it voted for as a fallback; a
skip not after a vote to notarize, to finalize or to skip as a fallback; a skip as a fallback not after
a vote to finalize or to skip; a vote to finalize not after a skip, nor after any fallback vote; and
fallback votes for at most three blocks, not after a vote to finalize, nor for the block it voted to
notarize. Each vote once. -/
def Tally.admits (t : Tally) (rank : Nat) (m : Votes.Message) : Bool :=
  let mark := (Wire.u8 t.marks rank).toUInt8
  if m.kind == 1 then mark &&& 5 == 0 && !(t.cast 4 m.block rank)
  else if m.kind == 2 then mark &&& 0xFE == 0
  else if m.kind == 3 then mark &&& 0x0F == 0
  else if m.kind == 5 then mark &&& 0x0E == 0
  else if m.kind == 4 then mark &&& 2 == 0 && mark >>> 4 < 3 && !(t.cast 4 m.block rank) && !(t.cast 1 m.block rank)
  else false

/-- A notarize-fallback (10) or skip (11) certificate of the votes `first` (to notarize the block, or to
skip the slot; if any) and `second` (the fallback votes), and whether one was tried: there must be three
fifths of the stake in them together. Each signer is marked in the bitmap as having cast the first vote or
the second (a bitmap in threes), and the signature is all of theirs added up. A part whose signatures add
up to nothing counts for nothing, as in Agave's pool. -/
def combined (e : Epoch) (kind : UInt8) (slot : UInt64) (block : ByteArray) (first : Option Heard)
    (second : Heard) (version : UInt64) : Option Votes.Message × Bool := Id.run do
  let one : Heard := match first with
    | some x => if x.signature.isInfinity then ⟨x.kind, x.block, ByteArray.empty, Bls12381.Point.infinity, 0, x.made, #[]⟩ else x
    | none => ⟨0, ByteArray.empty, ByteArray.empty, Bls12381.Point.infinity, 0, 0, #[]⟩
  let two : Heard := if second.signature.isInfinity then ⟨second.kind, second.block, ByteArray.empty, Bls12381.Point.infinity, 0, second.made, #[]⟩ else second
  let stake := one.stake + two.stake
  if stake == 0 || 5 * stake < 3 * e.signers.total then
    return (none, false)
  let mut roles : Array Nat := Array.emptyWithCapacity e.members.size
  for r in [0:e.members.size] do
    roles := roles.push (if Wire.u8 one.ranks r == 1 then 1 else if Wire.u8 two.ranks r == 1 then 2 else 0)
  let c : Votes.Message := ⟨kind, slot, block, (one.signature.add two.signature).toWide, Votes.bitmapOf roles⟩
  return (if Votes.certified c e.signers version then some c else none, true)

/-- A vote of the validator of rank `rank` in the slot's epoch `e` (found by `rankFor`). It is counted
once, and not if it contradicts what that validator voted in the slot before (`Tally.admits`), nor if
`e` has another number of validators than the epoch the slot's votes were first counted against. Returns
the certificate the votes now make, if that is new and holds (none for a slot at or before the root,
whose votes are kept only for rewards; a false signature among the votes is found and taken out first,
`cleanHeard`): votes to notarize a block make it notarized at three fifths of the
stake and final at once at four; votes to finalize the slot final, at three fifths. With the second votes:
a block's votes to notarize it and to notarize it as a fallback make a notarize-fallback certificate, at
three fifths together (unless the block is notarized already); the slot's votes to skip it and to skip it
as a fallback make a skip certificate, at three fifths together. -/
def Pool.vote (p : Pool) (e : Epoch) (rank : Nat) (m : Votes.Message) (version : UInt64) : Pool × Option Votes.Message := Id.run do
  let count := e.members.size
  if m.kind == 0 || m.kind > 5 || m.slot + rewardDelay <= p.root then
    return (p, none)
  if h : e.members.size ≤ rank then
    return (p, none)
  else
  let mut at_ := p.tallies.size
  for h : k in [0:p.tallies.size] do
    if p.tallies[k].slot == m.slot then
      at_ := k
  let t : Tally := if h : at_ < p.tallies.size then p.tallies[at_] else ⟨m.slot, Fast.zeroed count count, Array.emptyWithCapacity 3⟩
  -- (a slot's votes are counted against one epoch's validators: a vote passed an epoch of another size
  -- than the slot's tally was made for is not counted, rather than written past the tally's ranks)
  if t.marks.size != count then
    return (p, none)
  if !(t.admits rank m) then
    return (p, none)
  let mark := (Wire.u8 t.marks rank).toUInt8
  let marks := if h : rank < t.marks.size then t.marks.set rank (if m.kind == 4 then mark + 16 else mark ||| markOf m.kind) h else t.marks
  let was : Heard := match findHeard t.heard m.kind m.block with
    | some x => x
    | none => ⟨m.kind, m.block, Fast.zeroed count count, Bls12381.Point.infinity, 0, 0, Array.emptyWithCapacity 4⟩
  let ranks := if h : rank < was.ranks.size then was.ranks.set rank 1 h else was.ranks
  let stake := was.stake + (e.members[rank]'(by omega)).stake
  let mut heard : Heard := ⟨m.kind, m.block, ranks, was.signature.add (Votes.point m), stake, was.made, was.sigs.push (rank, m.signature)⟩
  let mut heards := putHeard t.heard heard
  let mut made : Option Votes.Message := none
  let mut known := p.known
  let total := e.signers.total
  if m.slot > p.root then
    -- a certificate of one kind of vote: notarized (or final at once, at four fifths), final, skipped
    -- (a skip with no fallback votes to skip beside it)
    if m.kind == 1 || m.kind == 2 || (m.kind == 3 && (findHeard heards 5 ByteArray.empty).isNone) then
      -- (tried again once, with any false signature taken out, if the votes' sum does not hold)
      for _ in [0:2] do
        let fast := m.kind == 1 && 5 * heard.stake >= 4 * total
        let reached : UInt8 := if fast then 2 else if 5 * heard.stake >= 3 * total then 1 else 0
        let kind : UInt8 := if fast then 8 else if m.kind == 1 then 9 else if m.kind == 2 then 7 else 11
        if reached == 0 || heard.made &&& reached != 0 || p.knows kind m.slot m.block then
          break
        let c : Votes.Message := ⟨kind, m.slot, m.block, heard.signature.toWide, Votes.bitmapOf (rolesOf heard)⟩
        if Votes.certified c e.signers version then
          made := some c
          known := known.push ⟨kind, m.slot, m.block⟩
          heard := { heard with made := heard.made ||| reached ||| (if fast then 1 else 0) }
          break
        heard := cleanHeard e heard m.slot version
      heards := putHeard heards heard
    -- with the second votes: notarize-fallback, for a block not notarized by its votes alone; skip
    let nf := m.kind == 4 || (m.kind == 1 && 5 * stake < 3 * total)
    let sk := m.kind == 5 || m.kind == 3
    let block := if nf then m.block else ByteArray.empty
    let cKind : UInt8 := if nf then 10 else 11
    let k : Pool := ⟨p.root, p.tallies, known⟩
    if made.isNone && (nf || sk) && !(k.knows cKind m.slot block) &&
        !(nf && (k.knows 8 m.slot block || k.knows 9 m.slot block)) then
      match findHeard heards (if nf then 4 else 5) block with
      | none => pure ()
      | some second0 =>
        let mut second := second0
        let mut first := findHeard heards (if nf then 1 else 3) block
        for _ in [0:2] do
          let (cert, tried) := combined e cKind m.slot block first second version
          match cert with
          | some c =>
            made := some c
            known := known.push ⟨cKind, m.slot, block⟩
            break
          | none =>
            if !tried then
              break
            -- (the sum does not hold: the false signatures are taken out of both kinds, and it is tried again)
            second := cleanHeard e second m.slot version
            heards := putHeard heards second
            match first with
            | some x =>
              let y := cleanHeard e x m.slot version
              first := some y
              heards := putHeard heards y
            | none => pure ()
  let t2 : Tally := ⟨t.slot, marks, heards⟩
  let tallies := if h : at_ < p.tallies.size then p.tallies.set at_ t2 else p.tallies.push t2
  return (⟨p.root, tallies, known⟩, made)

/-- What the stake voted in `slot`, as the fallback votes weigh it (`Voter.State.weigh`): for each block,
the stake that voted for it; and the stake that voted to skip. -/
def Pool.weights (p : Pool) (slot : UInt64) : Array (ByteArray × UInt64) × UInt64 := Id.run do
  let mut notar : Array (ByteArray × UInt64) := Array.emptyWithCapacity 2
  let mut skip : UInt64 := 0
  for t in p.tallies do
    if t.slot == slot then
      for x in t.heard do
        if x.kind == 1 then
          notar := notar.push (x.block, x.stake)
        else if x.kind == 3 then
          skip := x.stake
  return (notar, skip)

/-- How much of the votes in `slot` that rewards count (for a block, or to skip it) have been heard: their
stake, added up. -/
def Pool.rewardWeight (p : Pool) (slot : UInt64) : UInt64 := Id.run do
  let mut sum : UInt64 := 0
  for t in p.tallies do
    if t.slot == slot then
      for x in t.heard do
        if x.kind == 1 || x.kind == 3 then
          sum := sum + x.stake
  return sum

/-- The reward certificates of `slot` as a footer carries them, from the votes heard (`e`: its epoch's
validators): who voted to skip it, and who voted for the block most of the stake voted for, with any
false signature taken out (`cleanHeard`); each absent (a zero byte) if it does not hold. -/
def Pool.rewards (p : Pool) (e : Epoch) (slot version : UInt64) : ByteArray := Id.run do
  let mut skip := ByteArray.empty.push 0
  let mut notar := ByteArray.empty.push 0
  let mut best : UInt64 := 0
  for t in p.tallies do
    if t.slot == slot then
      for x in t.heard do
        if (x.kind == 3 || (x.kind == 1 && x.stake > best)) && x.stake != 0 && !x.signature.isInfinity then
          let message := Alpenglow.vote x.kind slot x.block version
          -- (a false signature among the votes is taken out, as for a certificate)
          let x := if Alpenglow.signedStake e.signers (Votes.bitmapOf (rolesOf x)) (x.signature.toBytes true) message != 0 then x
            else cleanHeard e x slot version
          let bitmap := Votes.bitmapOf (rolesOf x)
          let signature := x.signature.toBytes true
          if x.stake != 0 && Alpenglow.signedStake e.signers bitmap signature message != 0 then
            if x.kind == 3 then
              skip := Alpenglow.rewardCert 3 slot ByteArray.empty signature bitmap
            else
              notar := Alpenglow.rewardCert 1 slot x.block signature bitmap
              best := x.stake
  return skip ++ notar

/-- A certificate that arrived (spec 7.6): 1 if it is new and holds, for a slot from the root to 30,000
past it, checked against the validators of the slot's epoch; 2 if it does not hold; 0 if it is passed
over (known already, out of reach, or of an epoch whose validators are not known). -/
def Pool.certificate (p : Pool) (schedule : EpochSchedule.Schedule) (epochs : Array Epoch) (m : Votes.Message) (version : UInt64) : Pool × Nat :=
  if m.kind < 7 || m.slot < p.root || m.slot > p.root + 30000 || p.knows m.kind m.slot m.block then (p, 0)
  else match find epochs (schedule.epochOf m.slot) with
    | none => (p, 0)
    | some e => if Votes.certified m e.signers version then ({ p with known := p.known.push ⟨m.kind, m.slot, m.block⟩ }, 1) else (p, 2)

-- ---------------------------------------------------------------------------- the record

/-- The record of votes as kept on disk: the identity that cast them, then `Voter.State.record`. -/
def recordFile (identity : ByteArray) (st : Voter.State) : ByteArray := identity ++ st.record

/-- The votes a file records for `identity` (empty if there is no file); none if the file is another
identity's or damaged, when it is not safe to vote at all. -/
def recordOf (identity file : ByteArray) : Option ByteArray :=
  if file.size == 0 then some ByteArray.empty
  else if file.size < 40 || (file.size - 40) % 41 != 0 || file.extract 0 32 != identity then none
  else some (file.extract 32 file.size)

/-- The largest record of votes read back: 64 MiB. -/
def recordMost : Nat := 0x4000000

/-- The votes a record file holds for `identity`, as `Sys.readFileOrWhy` read it (asked for one byte more
than `most`): `why` is why it could not be read (0 if it was), `file` its bytes. Only no file at all
(ENOENT, 2) is a fresh start, with no votes. Anything else that does not give this identity's votes is an
error, as voting without the votes cast before is not safe: a file that cannot be read (a directory, no
permission, an I/O error), one longer than `most` bytes (read in part), an empty one (a record holds at
least the identity and a slot, 40 bytes), another identity's, or a damaged one. Returns what is wrong
("" if nothing) and the votes. -/
def recordRead (identity : ByteArray) (why : UInt64) (file : ByteArray) (most : Nat) : String × ByteArray :=
  if why == 2 then ("", ByteArray.empty)
  else if why != 0 then (s!"cannot be read (errno {why})", ByteArray.empty)
  else if file.size > most then (s!"is longer than a record may be ({most} bytes)", ByteArray.empty)
  else if file.size == 0 then ("is empty, and a record is never", ByteArray.empty)
  else match recordOf identity file with
    | none => ("is not a record of this identity's votes", ByteArray.empty)
    | some r => ("", r)

end VoteService
