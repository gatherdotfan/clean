import Sys
import Solana.Alpenglow
import Encoding.Base58

/-! What a block's footer costs in the vote accounts it rewrites (`RunReplay`'s footer: for each validator a
certificate names, `VoteState.parse`, then `voted`, `credit`, `rooted` and `bytes`), and whether the bytes
written are still the same.

    footer [ROUNDS] [WHAT]

The accounts: 1,000 vote accounts in the present layout as mainnet holds them, 3,762 bytes with a BLS key,
each with a full history of 64 credit entries (some with fewer, some with 31 votes or two voters), built
here byte by byte (`account`). A round is one footer over all of them: parse, then for the reward certificate
`voted` and `credit` (the epoch in progress, as nearly every footer credits), for the finality certificate
`rooted` and `voted`, then `bytes`, as `RunReplay.step` does.

First the check, on those accounts and on edge cases (accounts in layouts 1 and 2 read as the vote program
reads them; no credits, one entry, 64 and more entries; a new epoch with a full history; the epoch Alpenglow
took over, with and without its marker; an entry nothing was added to; credits that saturate): the bytes
`Alpenglow.VoteState` writes after each step must be the bytes `Ref`, the code as it was before the credits
were carried as bytes, writes. Prints a digest of all of them, to compare two builds by, and stops if
anything differs.

Then the timing: ROUNDS (default 300) footers over the 1,000 accounts. Prints nanoseconds per account
updated. WHAT is `all` (the default), or `footer` to time without the check (for `perf stat`; the difference
between two values of ROUNDS gives the instructions per round), or `parse` to time `VoteState.parse` alone. -/

namespace Ref

/-- A vote account's state (the current layout, version 4), taken apart as far as a footer changes it. -/
structure VoteState where
  ok : Bool
  /-- everything before the votes: identities, commissions, the BLS key -/
  head : ByteArray
  /-- the votes as stored: a count, then 13 bytes each (latency, slot, confirmations) -/
  votes : ByteArray
  hasRoot : Bool
  root : UInt64
  /-- the authorised voters as stored: a count, then 40 bytes each -/
  voters : ByteArray
  /-- (epoch, credits, credits before the epoch), flattened -/
  credits : Array UInt64
  timestampSlot : UInt64
  timestamp : UInt64
  size : Nat
  deriving Inhabited

def notVoteState : VoteState := ⟨false, ByteArray.empty, ByteArray.empty, false, 0, ByteArray.empty, Array.emptyWithCapacity 0, 0, 0, 0⟩
/-- A vote account's state, read from the present layout (3) or one of the two before it (1 and 2),
which accounts untouched since still have: a shorter head, a list of earlier voters (1,545 bytes) before
the credits, and in layout 1 votes of 12 bytes. Those are read as the validators convert them: the
account itself (`key`) collects the rewards' commission, the node all of the block fees, and there is no
BLS key. -/
def VoteState.read (d key : ByteArray) : VoteState := Id.run do
  if short : d.size < 200 then
    return notVoteState
  else
  let layout := Wire.u32 d 0
  if layout == 0 || layout > 3 then
    return notVoteState
  let withKey := if d[144]'(by omega) == 1 then 193 else 145
  let mut o := if layout < 3 then 69 else withKey
  let votesAt := o
  let count := Wire.u64 d o
  if count > 64 then
    return notVoteState
  o := o + 8 + (if layout == 1 then 12 * count.toNat else 13 * count.toNat)
  if h : o + 9 > d.size then
    return notVoteState
  else
  let hasRoot := d[o]'(by omega) == 1
  let root := if hasRoot then Wire.u64 d (o + 1) else 0
  let votesEnd := o
  o := if hasRoot then o + 9 else o + 1
  let votersAt := o
  let voters := Wire.u64 d o
  if voters > 64 then
    return notVoteState
  let votersEnd := o + 8 + 40 * voters.toNat
  o := if layout < 3 then votersEnd + 1545 else votersEnd
  if o + 8 > d.size then
    return notVoteState
  let creditsCount := Wire.u64 d o
  if creditsCount > 128 || o + 8 + 24 * creditsCount.toNat + 16 > d.size then
    return notVoteState
  let mut credits : Array UInt64 := Array.emptyWithCapacity (3 * creditsCount.toNat + 3)
  for i in [0:3 * creditsCount.toNat] do
    credits := credits.push (Wire.u64 d (o + 8 + 8 * i))
  let after := o + 8 + 24 * creditsCount.toNat
  let mut head := d.extract 0 votesAt
  let mut votes := d.extract votesAt votesEnd
  if layout < 3 then
    let node := d.extract 4 36
    head := Wire.putU32 (ByteArray.emptyWithCapacity 145) 3 ++ node ++ d.extract 36 68 ++ key ++ node
    head := (Wire.putU64 (Wire.putU16 (Wire.putU16 head ((d[68]'(by omega)).toUInt64 * 100)) 10000) 0).push 0
  if layout == 1 then
    -- (a vote gains a first byte: how late it landed, unknown)
    votes := d.extract votesAt (votesAt + 8)
    for k in [0:count.toNat] do
      votes := votes.push 0 ++ d.extract (votesAt + 8 + 12 * k) (votesAt + 20 + 12 * k)
  return ⟨true, head, votes, hasRoot, root, Alpenglow.byEpoch (d.extract votersAt votersEnd), credits, Wire.u64 d after, Wire.u64 d (after + 8), d.size⟩

/-- The state of a vote account in the present layout. -/
def VoteState.parse (d : ByteArray) : VoteState := if d.size >= 200 && Wire.u32 d 0 == 3 then VoteState.read d ByteArray.empty else notVoteState

/-- The state as it is written into an account, in the present layout. -/
def VoteState.serial (s : VoteState) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 3762
  b := b ++ s.head ++ s.votes
  if s.hasRoot then
    b := Wire.putU64 (b.push 1) s.root
  else
    b := b.push 0
  b := b ++ s.voters
  b := Wire.putU64 b (s.credits.size / 3).toUInt64
  for c in s.credits do
    b := Wire.putU64 b c
  return Wire.putU64 (Wire.putU64 b s.timestampSlot) s.timestamp

/-- The state as account data again, padded to the account's size. Empty if it no longer fits. -/
def VoteState.bytes (s : VoteState) : ByteArray :=
  let b := s.serial
  if b.size > s.size then ByteArray.empty else Fast.pushZeros b (s.size - b.size)


/-- The slot of the newest vote, or 0. -/
def VoteState.lastVoted (s : VoteState) : UInt64 :=
  let count := (Wire.u64 s.votes 0).toNat
  -- (past the end there is no vote: it reads as 0)
  if count == 0 || count > s.votes.size then 0 else Wire.u64 s.votes (8 + 13 * (count - 1) + 1)

/-- A certificate says the validator voted on `slot`, at about `nanos`: its votes become that one vote, and its timestamp moves if this is later. -/
def VoteState.voted (s : VoteState) (slot nanos : UInt64) : VoteState :=
  let a := if s.lastVoted > slot then s.lastVoted else slot
  let latest := if s.hasRoot && s.root > a then s.root else a
  let votes := Wire.putU32 (Wire.putU64 ((Wire.putU64 (ByteArray.emptyWithCapacity 21) 1).push 0) latest) 1
  let seconds := nanos / 1000000000
  if seconds > s.timestamp && s.timestamp < 0x8000000000000000 then
    { s with votes := votes, timestampSlot := slot, timestamp := seconds }
  else
    { s with votes := votes }

/-- A certificate says `slot` is final: the validator's root is at least that. -/
def VoteState.rooted (s : VoteState) (slot : UInt64) : VoteState :=
  { s with hasRoot := true, root := if s.hasRoot && s.root > slot then s.root else slot }


/-- Adds credits for an epoch, as Agave keeps them: one entry per epoch (epoch, total, total before it), at most 64. -/
def VoteState.credit (s : VoteState) (migrationEpoch epoch new : UInt64) : VoteState := Id.run do
  let mut c := s.credits
  if epoch == migrationEpoch then
    let mut marked := false
    for h : i in [0:c.size / 3] do
      have : i < c.size / 3 := h.upper
      if c[3 * i]'(by omega) == Alpenglow.marker && c[3 * i + 1]'(by omega) == Alpenglow.marker && c[3 * i + 2]'(by omega) == Alpenglow.marker then
        marked := true
    if !marked then
      c := (c.push Alpenglow.marker).push Alpenglow.marker
      c := c.push Alpenglow.marker
  let n := c.size / 3
  if h : n = 0 then
    return { s with credits := #[epoch, new, 0] }
  else
  let last := 3 * (n - 1)
  -- the last entry: its epoch, the credits up to it and those before it
  let lastEpoch := c[last]'(by omega)
  let total := c[last + 1]'(by omega)
  let prior := c[last + 2]'(by omega)
  let mut pushed := false
  if lastEpoch == Alpenglow.marker && total == Alpenglow.marker && prior == Alpenglow.marker then
    let before := if n >= 2 then c[last - 2]'(by omega) else 0
    c := (c.push epoch).push (Alpenglow.saturating new before)
    c := c.push before
    pushed := true
  else if lastEpoch == epoch then
    c := c.set (last + 1) (Alpenglow.saturating total new) (by omega)
  else if total == prior then
    c := (c.set last epoch (by omega)).set (last + 1) (Alpenglow.saturating total new) (by rw [Array.size_set]; omega)
  else
    c := (c.push epoch).push (Alpenglow.saturating new total)
    c := c.push total
    pushed := true
  if pushed && c.size / 3 > 64 then
    let mut kept : Array UInt64 := Array.emptyWithCapacity 192
    for h : i in [c.size - 192:c.size] do
      kept := kept.push (c[i]'h.upper)
    c := kept
  return { s with credits := c }



end Ref

/-- A vote account as Agave lays it out (version 4): identities, commissions, a BLS key, `votes` votes
ending at slot `slot`, a root, `voters` authorised voters, the credits given (flattened triples), a
timestamp. -/
def account (seed : Nat) (votes : Nat) (slot : UInt64) (voters : Nat) (credits : Array UInt64) (timestamp : UInt64) : ByteArray := Id.run do
  let mut b := Wire.putU32 (ByteArray.emptyWithCapacity 3762) 3
  for i in [0:128] do
    b := b.push ((i * 7 + seed * 13) % 251).toUInt8
  b := Wire.putU64 (Wire.putU16 (Wire.putU16 b 500) 10000) 77
  b := b.push 1
  for i in [0:48] do
    b := b.push ((200 + i + seed) % 256).toUInt8
  b := Wire.putU64 b votes.toUInt64
  for k in [0:votes] do
    b := Wire.putU32 (Wire.putU64 (b.push 0) (slot - votes.toUInt64 + 1 + k.toUInt64)) (votes - k).toUInt64
  b := Wire.putU64 (b.push 1) (slot - 40)
  b := Wire.putU64 b voters.toUInt64
  for k in [0:voters] do
    b := Wire.putU64 b (900 + k.toUInt64)
    for i in [0:32] do
      b := b.push ((i + seed + k) % 256).toUInt8
  b := Wire.putU64 b (credits.size / 3).toUInt64
  for c in credits do
    b := Wire.putU64 b c
  b := Wire.putU64 (Wire.putU64 b slot) timestamp
  while b.size < 3762 do
    b := b.push 0
  return b

/-- `n` entries of credits, for the epochs up to `last`, growing as mainnet's do. -/
def history (n : Nat) (last : UInt64) (seed : Nat) : Array UInt64 := Id.run do
  let mut c : Array UInt64 := Array.emptyWithCapacity (3 * n)
  let mut total : UInt64 := 0
  for k in [0:n] do
    let before := total
    total := total + 400000 + ((k * 7919 + seed * 104729) % 30000).toUInt64
    c := ((c.push (last + 1 - n.toUInt64 + k.toUInt64)).push total).push before
  return c

def epoch : UInt64 := 900
def migration : UInt64 := 880
def slot : UInt64 := 388800000

/-- The mainnet-like accounts. -/
def accounts : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity 1000
  for i in [0:1000] do
    let votes := if i % 10 == 3 then 31 else 1
    let voters := if i % 25 == 7 then 2 else 1
    let entries := if i % 20 == 11 then 20 else 64
    out := out.push (account i votes (slot - (i % 5).toUInt64) voters (history entries epoch i) 1764800000)
  return out

/-- What one footer does to an account, in `Alpenglow.VoteState`, giving the bytes after each step. -/
def footerNew (d : ByteArray) (about final nanos ep mig reward : UInt64) : Array ByteArray := Id.run do
  let s := Alpenglow.VoteState.parse d
  let a := s.voted about nanos
  let b := a.credit mig ep reward
  let c := (b.rooted final).voted final nanos
  return #[s.bytes, a.bytes, b.bytes, c.bytes]

/-- The same in `Ref`. -/
def footerRef (d : ByteArray) (about final nanos ep mig reward : UInt64) : Array ByteArray := Id.run do
  let s := Ref.VoteState.parse d
  let a := s.voted about nanos
  let b := a.credit mig ep reward
  let c := (b.rooted final).voted final nanos
  return #[s.bytes, a.bytes, b.bytes, c.bytes]

/-- An account in layout 1 or 2 (a shorter head, earlier voters, votes of 12 bytes in layout 1), as the vote
program reads it (`VoteState.read` with the account's key), and credited. -/
def oldLayout (layout : UInt64) (credits : Array UInt64) : ByteArray := Id.run do
  let mut b := Wire.putU32 (ByteArray.emptyWithCapacity 3731) layout
  for i in [0:64] do
    b := b.push (i + 3).toUInt8
  b := b.push 7
  b := Wire.putU64 b 2
  for k in [0:2] do
    b := Wire.putU64 b (1000 + k.toUInt64)
    if layout == 2 then
      b := b.push 0
    b := Wire.putU32 b (2 - k).toUInt64
  b := Wire.putU64 (b.push 1) 990
  b := Wire.putU64 b 1
  b := Wire.putU64 b 5
  for i in [0:32] do
    b := b.push (i + 9).toUInt8
  for _ in [0:1545] do
    b := b.push 0
  b := Wire.putU64 b (credits.size / 3).toUInt64
  for c in credits do
    b := Wire.putU64 b c
  b := Wire.putU64 (Wire.putU64 b 1001) 1700000000
  while b.size < 3731 do
    b := b.push 0
  return b

/-- An account, and the epoch, migration epoch and reward a footer credits it with. -/
/-- The bytes of each, joined with their lengths: equal arrays, equal joins. -/
def joined (xs : Array ByteArray) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for x in xs do
    b := Wire.putU64 b x.size.toUInt64 ++ x
  return b

structure Case where
  data : ByteArray
  epoch : UInt64
  migration : UInt64
  reward : UInt64

def main : IO Unit := do
  let rounds := if (← Sys.argc) > 1 then (← Sys.arg 1).toNat! else 300
  let what := if (← Sys.argc) > 2 then ← Sys.arg 2 else "all"
  let all := accounts
  let nanos : UInt64 := 1764900000123456789
  if what == "all" then
    let mut digest := Sha256.hash ByteArray.empty
    let mut checked := 0
    -- the mainnet-like accounts, credited in the epoch of their last entry, a new epoch, and the migration epoch
    let mut cases : Array Case := Array.emptyWithCapacity 2000
    for d in all do
      cases := cases.push ⟨d, epoch, migration, 1234⟩
    for i in [0:50] do
      cases := cases.push ⟨all[i]!, epoch + 1, migration, 999⟩
      cases := cases.push ⟨all[i]!, epoch, epoch, 77⟩
      cases := cases.push ⟨all[i]!, epoch + 1, epoch + 1, 77⟩
    -- edge cases
    let big : UInt64 := 0xFFFFFFFFFFFFFF00
    let m := Alpenglow.marker
    let edge : Array (Array UInt64) := #[#[], #[5, 10, 0], #[900, 10, 10], #[899, 10, 10], #[899, 10, 5],
      #[900, big, 3], #[899, big, 3], #[1, 2, 3, m, m, m], #[m, m, m], #[1, 2, 3, m, m, m, 890, 50, 2],
      history 63 epoch 1, history 64 (epoch - 1) 2, history 100 (epoch - 1) 3, history 128 epoch 4, history 129 epoch 5]
    -- (epoch, migration epoch) pairs
    let eps : Array UInt64 := #[epoch, epoch + 1, epoch, epoch + 1, 890]
    let migs : Array UInt64 := #[migration, migration, epoch, epoch + 1, 890]
    for c in edge do
      for j in [0:eps.size] do
        for r in (#[0, 1, 500, 0xFFFFFFFFFFFFFFFF] : Array UInt64) do
          cases := cases.push ⟨account 1 1 slot 1 c 1764800000, eps[j]!, migs[j]!, r⟩
          cases := cases.push ⟨account 2 31 slot 2 c 0x8000000000000001, eps[j]!, migs[j]!, r⟩
    -- damaged: a truncated account, and one not in layout 3
    cases := cases.push ⟨(account 3 1 slot 1 (history 64 epoch 3) 0).extract 0 1800, epoch, migration, 1⟩
    cases := cases.push ⟨(account 3 1 slot 1 (history 64 epoch 3) 0).set! 0 2, epoch, migration, 1⟩
    for c in cases do
      let got := footerNew c.data (slot - 2) (slot - 3) nanos c.epoch c.migration c.reward
      let want := footerRef c.data (slot - 2) (slot - 3) nanos c.epoch c.migration c.reward
      if joined got != joined want then
        IO.println s!"DIFFERS from the reference: case {checked}"
        IO.Process.exit 1
      for b in got do
        digest := Sha256.hash (digest ++ b)
      checked := checked + 1
    -- layouts 1 and 2, read as the vote program reads them
    let key := Sha256.hash "vote account".toUTF8
    for layout in (#[1, 2] : Array UInt64) do
      for c in edge do
        for j in [0:3] do
          let ep := eps[j]!
          let mig := migs[j]!
          let d := oldLayout layout c
          let s := Alpenglow.VoteState.read d key
          let t := Ref.VoteState.read d key
          let got := #[s.serial, s.bytes, (s.credit mig ep 5).serial, (s.credit mig ep 5).bytes]
          let want := #[t.serial, t.bytes, (t.credit mig ep 5).serial, (t.credit mig ep 5).bytes]
          if joined got != joined want || s.ok != t.ok then
            IO.println s!"DIFFERS from the reference: layout {layout}, case {checked}"
            IO.Process.exit 1
          for b in got do
            digest := Sha256.hash (digest ++ b)
          checked := checked + 1
    IO.println s!"{checked} cases equal to the reference; digest {Base58.encode digest}"
  -- the timing
  let t0 ← Sys.nowUs
  let mut sink := 0
  if what == "parse" then
    for _ in [0:rounds] do
      for d in all do
        if (Alpenglow.VoteState.parse d).ok then
          sink := sink + 1
  else if what != "none" then
    for k in [0:rounds] do
      for d in all do
        let s := Alpenglow.VoteState.parse d
        let a := (s.voted (slot - 2) nanos).credit migration epoch (1000 + k.toUInt64)
        let b := (a.rooted (slot - 3)).voted (slot - 3) nanos
        sink := sink + b.bytes.size
  let t1 ← Sys.nowUs
  IO.println s!"{what}_ns_per_account={(t1 - t0).toNat * 1000 / (rounds * all.size)} rounds={rounds} sink={sink}"
