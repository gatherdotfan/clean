import Sys
import RunBlock

/-! Which fetcher of `leansol replay --live` is asked for which missing block, and when.

The fetchers are processes that each fetch one block at a time by repair (`RunBlock.fetchFrom`, at most
4 s an attempt). The executor used to send every missing slot of the 256 ahead of it down the fetchers'
pipes every half second, to fetcher `slot % n`, and again 30 s later if the block had not come (8 s for
the slot the chain needed next). A fetcher's pipe then held tens of slots, each fetched in turn: a slot
waited behind all those before it, and a slot asked again went to the back of another fetcher's queue
while the first still had it, so the two fetched it twice. On mainnet, 24 fetchers back-filled 0.6–1.5
blocks a second.

Now each fetcher tells the executor of every slot as it is through with it (`report`, down one pipe they
share), and holds at most `depth` slots: the one it fetches and the next, so that it does not wait for
the executor's loop (which may be executing a block) to give it more. The executor gives the lowest slot
wanted to the fetcher whose turn it is for that slot (`RunBlock.fetcherFor`: another one each attempt), or
to the next one with room. A slot is in no two fetchers' hands at once; one a fetcher could not get is
asked again of another after `backoff`, or at once if the chain needs it next. -/

namespace Asking

/-- What a fetcher reports of a slot it was asked for: the block was there already when its turn came, it
fetched the block, or it could not get it this time. -/
def fetchedAlready : UInt64 := 0
def fetchedNow : UInt64 := 1
def fetchedNot : UInt64 := 2

/-- A fetcher's report of a slot: 16 bytes, written to the pipe the fetchers share in one write, so that
reports from several never interleave (a pipe writes up to 4 KiB at once). -/
def report (slot : UInt64) (fetcher : Nat) (outcome : UInt64) : ByteArray :=
  Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity 16) slot) ((fetcher.toUInt64 <<< 8) ||| outcome)

/-- The most slots a fetcher holds at once: the one it fetches and the next. -/
def depth : UInt64 := 2

/-- What a fetcher that is gone holds: more than `depth`, so that it is given nothing more. -/
def gone_ : UInt64 := 1000

/-- The most fetchers there are (`--fetchers`). -/
def most : Nat := 1024

/-- How long after the `tries`-th ask of a slot came to nothing it is asked again (ms): a second, twice
as long each time, at most 30 s. A slot its leader skipped is never got, and its asks would take
fetchers from the slots that can be. -/
def backoff (tries : UInt64) : UInt64 :=
  min 30000 ((1000 : UInt64) <<< (min (if tries == 0 then 0 else tries - 1) 5))

/-- A slot in a fetcher's hand this long (ms) is taken to be lost and may be asked of another (a fetch
takes 4 s at most, and a fetcher holds two). -/
def lostAfter : UInt64 := 30000

end Asking

/-- Where the asking stands. By slot % 4096: the slot a fetcher has in hand there (0: none), since when and
which fetcher; the slot a fetcher could not get there, and until when it is not asked again; the slot
asked for there, and how many times (a slot taking the place of another, 4096 before it, starts from
none). And how many slots each of the `fetchers` holds (at most `most`). -/
structure Asking where
  flying : Vector UInt64 4096
  flyingAt : Vector UInt64 4096
  flyingBy : Vector UInt64 4096
  failedSlot : Vector UInt64 4096
  retryAt : Vector UInt64 4096
  triedSlot : Vector UInt64 4096
  tries : Vector UInt64 4096
  load : Vector UInt64 1024
  fetchers : Nat

namespace Asking

def create (fetchers : Nat) : Asking :=
  ⟨Vector.replicate 4096 0, Vector.replicate 4096 0, Vector.replicate 4096 0, Vector.replicate 4096 0,
    Vector.replicate 4096 0, Vector.replicate 4096 0, Vector.replicate 4096 0, Vector.replicate 1024 0,
    min fetchers most⟩

/-- How many times `slot` was asked for: none if its place (`slot % 4096`) is another slot's count. -/
def triesOf (a : Asking) (slot : UInt64) : UInt64 :=
  let ix := slot.toNat % 4096
  have hx : ix < 4096 := Nat.mod_lt _ (by decide)
  if a.triedSlot[ix] == slot then a.tries[ix] else 0

/-- How many slots fetcher `k` holds. -/
def loadOf (a : Asking) (k : Nat) : UInt64 :=
  a.load[k % 1024]'(Nat.mod_lt _ (by decide))

/-- `a` with fetcher `k` holding `l` slots. -/
def withLoad (a : Asking) (k : Nat) (l : UInt64) : Asking :=
  { a with load := a.load.set (k % 1024) l (Nat.mod_lt _ (by decide)) }

/-- How many fetchers hold a slot. -/
def busy (a : Asking) : UInt64 := Id.run do
  let mut n : UInt64 := 0
  for k in [0:a.fetchers] do
    let l := a.loadOf k
    if l != 0 && l < gone_ then
      n := n + 1
  return n

/-- `a` with the fetchers' reports `r` taken in (`report`, 16 bytes each), at `now`. -/
def took (a0 : Asking) (r : ByteArray) (now : UInt64) : Asking := Id.run do
  let mut a := a0
  for q in [0:r.size / 16] do
    let sl := Wire.u64 r (16 * q)
    let w := Wire.u64 r (16 * q + 8)
    let k := (w >>> 8).toNat
    let ix := sl.toNat % 4096
    have hx : ix < 4096 := Nat.mod_lt _ (by decide)
    -- (a fetcher that is gone keeps its mark: a late report of one does not take it back below `depth`)
    if k < a.fetchers && a.loadOf k != 0 && a.loadOf k < gone_ then
      a := a.withLoad k (a.loadOf k - 1)
    -- (in no hand now, unless another fetcher was asked for it since, this one having held it too long)
    if a.flying[ix] == sl && a.flyingBy[ix] == w >>> 8 then
      a := { a with flying := a.flying.set ix 0 hx }
    if (w &&& 0xFF) == fetchedNot then
      a := { a with failedSlot := a.failedSlot.set ix sl hx, retryAt := a.retryAt.set ix (now + backoff (a.triesOf sl)) hx }
  return a

/-- `a` with all the reports waiting in `done` (a pipe that does not block) taken in. -/
def collect (a0 : Asking) (done now : UInt64) : IO Asking := do
  let mut a := a0
  repeat
    -- (whole reports only: each was one write of 16 bytes, and 4096 is a multiple of 16)
    let r ← Sys.read done 4096
    a := a.took r now
    if r.size < 4096 then
      break
  return a

/-- Which fetcher to give `want`: the one whose turn it is for the slot (`RunBlock.fetcherFor` of how many
times it was asked, so that a slot one fetcher could not get goes to another), or the next one with room;
`fetchers` if none has room. -/
def fetcherWithRoom (a : Asking) (want : UInt64) : Nat := Id.run do
  let n := a.fetchers
  if n == 0 then
    return 0
  let k0 := RunBlock.fetcherFor want (a.triesOf want) n % n
  for d in [0:n] do
    let c := (k0 + d) % n
    if a.loadOf c < depth then
      return c
  return n

/-- Of the `wanted` slots (lowest first), those to ask now and of which fetcher, at `now`, and `a` as it is
once they are asked: each goes to a fetcher with room (`fetcherWithRoom`), unless a fetcher has it in hand
(for less than `lostAfter`), or it came to nothing and is waiting out its `backoff` (unless it is
`missing`: the chain needs it next). -/
def pick (a0 : Asking) (wanted : Array UInt64) (missing now : UInt64) : Array (UInt64 × Nat) × Asking := Id.run do
  let mut a := a0
  let mut sends : Array (UInt64 × Nat) := Array.emptyWithCapacity 16
  for want in wanted do
    let ix := want.toNat % 4096
    have hx : ix < 4096 := Nat.mod_lt _ (by decide)
    let inHand := a.flying[ix] == want && now - a.flyingAt[ix] < lostAfter
    let waitMore := want != missing && a.failedSlot[ix] == want && now < a.retryAt[ix]
    if !inHand && !waitMore then
      let k := a.fetcherWithRoom want
      if k >= a.fetchers then
        -- (no fetcher has room: the rest wait for the next round)
        break
      a := a.withLoad k (a.loadOf k + 1)
      let tried := a.triesOf want
      a := { a with flying := a.flying.set ix want hx, flyingAt := a.flyingAt.set ix now hx,
                    flyingBy := a.flyingBy.set ix k.toUInt64 hx, triedSlot := a.triedSlot.set ix want hx,
                    tries := a.tries.set ix (tried + 1) hx }
      sends := sends.push (want, k)
  return (sends, a)

/-- `a` with fetcher `k` gone (it has ended, or its pipe cannot be written to): it is given nothing more, and
every slot in its hand is in no hand, to be asked of another at once. -/
def ended (a : Asking) (k : Nat) : Asking := Id.run do
  let mut b := a.withLoad k gone_
  for h : ix in [0:4096] do
    have hx : ix < 4096 := h.upper
    if b.flying[ix] != 0 && b.flyingBy[ix] == k.toUInt64 then
      b := { b with flying := b.flying.set ix 0 hx }
  return b

/-- `a` with fetcher `k` gone (its pipe cannot be written to), and `want`, just given to it, in no hand: as
`ended`. -/
def gone (a : Asking) (k : Nat) (_want : UInt64) : Asking :=
  a.ended k

/-- Whether fetcher `k` is gone. -/
def isGone (a : Asking) (k : Nat) : Bool :=
  a.loadOf k >= gone_

/-- How many fetchers are not gone. -/
def left (a : Asking) : Nat := Id.run do
  let mut n := 0
  for k in [0:a.fetchers] do
    if !a.isGone k then
      n := n + 1
  return n

end Asking
