import Sys
import Fmt
import Net.Ip
import Net.Udp
import Encoding.Base58
import Solana.Block
import Solana.Repair
import RunProgram

/-!
`leansol block`: fetch a block from the network and check it.

Asks a running node (this program with `--metrics`) who is out there and
what the newest slot is, then asks those validators for the block's shreds
one by one with the repair protocol, and checks what comes back: Merkle
paths, the leader's signature, the chain of sets, the proof of history, and
every transaction signature. Nothing is taken from the node on trust except
the list of keys the leader might be.
-/

namespace RunBlock

def usage : String :=
  "leansol block — fetch a block from the cluster and verify it\n" ++
  "\n" ++
  "usage: leansol block [SLOT] [options]\n" ++
  "  SLOT                the slot to fetch (default: a few seconds behind the newest)\n" ++
  "  --node HOST:PORT    a running leansol node's --metrics address to learn peers from\n" ++
  "                      (default 127.0.0.1:9184)\n" ++
  "  --peers N           how many validators to ask (default 24)\n" ++
  "  --save FILE         also write the block to FILE: its shreds, its leader, and what links it to its parent\n" ++
  "  --file FILE         verify a saved block offline; cannot be combined with SLOT, --node or --save\n" ++
  "\n" ++
  "Checks: each shred's Merkle path, the leader's signature on every set of shreds, that each\n" ++
  "set follows the one before, that the entries' hashes form an unbroken proof of history\n" ++
  "from the parent block, and every transaction signature.\n"

/-- A validator that can be asked for shreds. -/
structure Peer where
  key : ByteArray
  ip : UInt32
  port : UInt16
  /-- 0 = not tried, 1 = answered, 2 = silent so far -/
  state : Nat
  deriving Inhabited

/-- The most an answer to `httpGet` may hold: the list of every node is a few megabytes. -/
def httpMaxAnswer : Nat := 67108864

/-- Header names are ASCII and case-insensitive; the name here includes its colon. -/
private def headerStarts (b : ByteArray) (start stop : Nat) (name : String) : Bool := Id.run do
  let key := name.toUTF8
  if start + key.size > stop then return false
  for h : j in [0:key.size] do
    if h2 : start + j < b.size then
      let c := b[start + j]'h2
      if (if 65 <= c && c <= 90 then c + 32 else c) != key[j]'h.upper then return false
    else return false
  return true

/-- The node's whole successful HTTP/1.x response. A lengthless HTTP/1.0 body ends at EOF. -/
def httpBody (b : ByteArray) : ByteArray := Id.run do
  if h : 12 < b.size then
    if !(Wire.eqAt b 0 "HTTP/1.0 200".toUTF8 0 12 || Wire.eqAt b 0 "HTTP/1.1 200".toUTF8 0 12) ||
        (b[12]'h != 32 && b[12]'h != 13) then return ByteArray.empty
  else return ByteArray.empty
  let mut start := 0
  let mut length := httpMaxAnswer + 1  -- no Content-Length yet
  for h : i in [0:b.size] do
    if h2 : i + 1 < b.size then
      if b[i]'h.upper == 13 && b[i + 1]'h2 == 10 then
        if start == i then
          if length <= httpMaxAnswer && b.size - (i + 2) != length then return ByteArray.empty
          return b.extract (i + 2) b.size
        if headerStarts b start i "transfer-encoding:" then return ByteArray.empty
        if headerStarts b start i "content-length:" then
          let mut n := 0
          let mut digits := false
          let mut trailing := false
          for c in b.extract (start + 15) i do
            if c == 32 || c == 9 then
              trailing := digits
            else
              if c < 48 || c > 57 || trailing then return ByteArray.empty
              digits := true
              n := n * 10 + (c - 48).toNat
              if n > httpMaxAnswer then return ByteArray.empty
          if !digits then return ByteArray.empty
          if length <= httpMaxAnswer && length != n then return ByteArray.empty
          length := n
        start := i + 2
  return ByteArray.empty

/-- GET over plain HTTP. Returns the body, or empty. The callers poll on their own loops, so it never
waits long: two seconds to connect (a connect waits by the send timeout) and between reads, and ten for
the whole exchange; an answer that is not complete by then, or is larger than `httpMaxAnswer`, is
given up. -/
def httpGet (ip : UInt32) (port : UInt16) (path : String) : IO ByteArray := do
  let fd ← Sys.tcpSocket
  let deadline := (← Sys.nowUs) + 10000000
  Sys.setTimeout fd 20 2000
  Sys.setTimeout fd 21 2000
  if Sys.isErr (← Sys.connect fd ip port) then
    Sys.close fd
    return ByteArray.empty
  if !(← Sys.sendAllBy fd s!"GET {path} HTTP/1.0\r\nHost: leansol\r\n\r\n".toUTF8 deadline) then
    Sys.close fd
    return ByteArray.empty
  let mut all := ByteArray.emptyWithCapacity 1048576
  repeat
    if (← Sys.nowUs) >= deadline || all.size > httpMaxAnswer then
      Sys.close fd
      return ByteArray.empty
    let chunk := Sys.scratch 65536
    let n ← Sys.syscall 0 fd (Unsafe.addr chunk + 24) 65536 0 0 0
    if Sys.isErr n then
      if Sys.errno n == 4 then continue
      Sys.close fd
      return ByteArray.empty
    if n == 0 then break
    all := all ++ (← Sys.setSize chunk n)
  Sys.close fd
  return httpBody all

/-- Where `needle` first occurs in `b` at or after `from_`, or `b.size`. -/
def findAt (b needle : ByteArray) (from_ : Nat) : Nat := Id.run do
  if h : needle.size ≠ 0 ∧ needle.size ≤ b.size then
    for h2 : i in [from_:b.size - needle.size + 1] do
      have : i < b.size - needle.size + 1 := h2.upper
      if b[i]'(by omega) == needle[0]'(by omega) && Wire.eqAt b i needle 0 needle.size then
        return i
  return b.size

private def jsonSpace (c : UInt8) : Bool :=
  c == 32 || c == 9 || c == 10 || c == 13

private def skipJsonSpace (b : ByteArray) (start : Nat) : Nat := Id.run do
  for h : i in [start:b.size] do
    if !jsonSpace (b[i]'h.upper) then return i
  return b.size

/-- Offsets of the next quoted key and its value, or two end offsets when the field is absent. -/
def findJsonField (b key : ByteArray) (from_ : Nat) : Nat × Nat := Id.run do
  let mut at_ := findAt b key from_
  while at_ < b.size do
    let sep := skipJsonSpace b (at_ + key.size)
    if h : sep < b.size then
      if b[sep] == 58 then return (at_, skipJsonSpace b (sep + 1))
    at_ := findAt b key (at_ + key.size)
  return (b.size, b.size)

/-- The text of a scalar field at or after `from_`, without its surrounding quotes or whitespace. -/
def jsonField (b : ByteArray) (name : String) (from_ : Nat) : String := Id.run do
  let (_, value) := findJsonField b s!"\"{name}\"".toUTF8 from_
  if hv : value < b.size then
    let quoted := b[value] == 34
    let start := if quoted then value + 1 else value
    let mut stop := start
    let mut escaped := false
    for hk : k in [start:b.size] do
      let c := b[k]'hk.upper
      if quoted then
        if !escaped && c == 34 then break
        escaped := !escaped && c == 92
      else if jsonSpace c || c == 44 || c == 125 || c == 93 then break
      stop := k + 1
    return String.fromUTF8! (b.extract start stop)
  return ""

/-- The immediate objects in the exported "nodes" array, or in a bare array listing.
A row's missing fields must never be supplied by a neighboring object. -/
def nodeRows (b : ByteArray) : Array ByteArray := Id.run do
  let root := skipJsonSpace b 0
  let key := "\"nodes\"".toUTF8
  let mut arrayAt := root  -- a bare array starts here
  let mut arrayDepth := 0
  let mut depth := 0
  let mut quoted := false
  let mut escaped := false
  let mut row := b.size
  let mut rows : Array ByteArray := #[]
  for h : i in [root:b.size] do
    let c := b[i]'h.upper
    if quoted then
      if !escaped && c == 34 then quoted := false
      escaped := !escaped && c == 92
    else if c == 34 then
      if arrayDepth == 0 && depth == 1 && Wire.eqAt b i key 0 key.size then
        let colon := skipJsonSpace b (i + key.size)
        if Wire.u8 b colon == 58 then arrayAt := skipJsonSpace b (colon + 1)
      quoted := true
    else if c == 91 || c == 123 then
      if c == 123 && arrayDepth != 0 && depth == arrayDepth then row := i
      depth := depth + 1
      if c == 91 && i == arrayAt then arrayDepth := depth
    else if c == 93 || c == 125 then
      if c == 93 && arrayDepth != 0 && depth == arrayDepth then break
      depth := depth - 1
      if c == 125 && row != b.size && depth == arrayDepth then
        rows := rows.push (b.extract row (i + 1))
        row := b.size
  return rows

def number (s : String) : UInt64 :=
  match RunProgram.number s with
  | some n => n
  | none => 0

/-- Splits `ip:port`. Returns 0 for the address if it does not parse. -/
def parseAddr (s : String) : UInt32 × UInt16 :=
  let f := RunProgram.split s 58
  if h : f.size = 2 then (Ip.parse (f[0]'(by omega)), (number (f[1]'(by omega))).toUInt16) else (0, 0)

/-- State of fetching one slot's data shreds. -/
structure Fetch where
  /-- by index: `Shred.maxData` of them, empty where none is here -/
  shreds : Array ByteArray
  /-- index of the slot's last shred, or `Shred.maxData` (which is none) while unknown -/
  last : Nat
  have_ : UInt64
  requests : UInt64
  pings : UInt64
  /-- the first index asked for, and how many were -/
  first : Nat
  wanted : Nat

/-- Did everything that was asked for arrive? -/
def Fetch.complete (f : Fetch) : Bool := f.last < Shred.maxData && f.have_ >= f.wanted.toUInt64

/-- The slot's data shreds in order, if all of them arrived (none otherwise). -/
def Fetch.block (f : Fetch) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity 0
  if h : f.complete ∧ f.last < f.shreds.size then
    out := Array.emptyWithCapacity (f.last + 1)
    for h2 : i in [0:f.last + 1] do
      have : i < f.last + 1 := h2.upper
      out := out.push (f.shreds[i]'(by omega))
  return out

/-- From the last shreds of a block: its blockhash and the Merkle root of its
last set, which the next block must build on. Empty if they cannot be read. -/
def ending (f : Fetch) : ByteArray × ByteArray := Id.run do
  if h : f.complete ∧ f.last < f.shreds.size then
    -- just after the last "data complete" mark before the end
    let mut from_ := f.first
    for h2 : i in [f.first:f.last] do
      have : i < f.last := h2.upper
      if (Shred.parse (f.shreds[i]'(by omega))).flags &&& Shred.flagDataComplete != 0 then
        from_ := i + 1
    let lastRoot := Block.rootOf (f.shreds[f.last]'h.right)
    if from_ == f.first && f.first != 0 then
      return (ByteArray.empty, lastRoot)
    let mut tail : Array ByteArray := Array.emptyWithCapacity (f.last + 1 - from_)
    for h2 : i in [from_:f.last + 1] do
      have : i < f.last + 1 := h2.upper
      tail := tail.push (f.shreds[i]'(by omega))
    return (Block.lastHash tail, lastRoot)
  else
    return (ByteArray.empty, ByteArray.empty)

/-- Cached positions inside the range being fetched, including both endpoints. -/
private def countRange (shreds : Vector ByteArray Shred.maxData) (first last : Nat) : UInt64 := Id.run do
  let mut count : UInt64 := 0
  for i in [first:last + 1] do
    if h : i < Shred.maxData then
      if (shreds[i]'h).size != 0 then
        count := count + 1
  return count

/-- Requests for one shred, with separate cursors for ordinary retries and for fresh-peer probes. -/
private structure ShredRequest where
  sentAt : UInt64 := 0
  peer : UInt64 := 0
  tries : UInt64 := 0
  probePeer : UInt64 := 0

/-- Fetches the data shreds of `slot` by repair: first asks everyone for the
slot's highest shred, to learn where it ends, then asks for each shred it
lacks, one validator per shred, and asks again only for those still missing
after a while. With `tail` non-zero only the last `tail` shreds are fetched
(enough to read how a block ends). On return `have_ == wanted` if everything
asked for arrived. With the slot's `leader` known (32 bytes), a shred is taken
only if the root of its set is signed by the leader (`Block.fromLeader`): a
peer's wrong shred would otherwise take the place of the right one, or end the
slot where it does not end, and fail the whole block. -/
def fetchFrom (port : Udp.Port) (seed pubkey : ByteArray) (peers0 : Array Peer) (slot : UInt64) (tail : Nat) (budgetMs : UInt64)
    (already : Array ByteArray) (knownLast : Nat) (leader : ByteArray) : IO (Fetch × Array Peer) := do
  let mut peers := peers0
  let mut shreds : Vector ByteArray Shred.maxData := Vector.replicate Shred.maxData ByteArray.empty
  let mut last := knownLast
  let mut first := if knownLast < Shred.maxData && tail != 0 then knownLast + 1 - tail else 0
  let mut wanted := if knownLast >= Shred.maxData then 0 else knownLast + 1 - first
  let mut have_ : UInt64 := 0
  -- shreds in hand before asking: only the others are requested
  for h : i in [0:already.size] do
    let p := already[i]'h.upper
    if h2 : i < Shred.maxData then
      if p.size != 0 && first <= i && i <= knownLast then
        shreds := shreds.set i p h2
        have_ := have_ + 1
  let mut requests : UInt64 := 0
  let mut pings : UInt64 := 0
  -- the roots of sets found signed by the leader
  let mut signed : Array ByteArray := Array.emptyWithCapacity 16
  let mut nonce : UInt64 := 1
  let mut asked : Vector ShredRequest Shred.maxData := Vector.replicate Shred.maxData {}
  let started ← Sys.monoMs
  let deadline := started + budgetMs
  let mut round : UInt64 := 0
  let mut turn : UInt64 := 0
  repeat
    let now ← Sys.monoMs
    -- (a request carries when it was made by the wall clock, which the validator compares with its own)
    let wall ← Sys.nowMs
    if now >= deadline || (last < Shred.maxData && have_ >= wanted.toUInt64) then
      break
    -- ask: while the end is unknown, everyone for the highest shred; then, for each missing shred, the next peer in turn
    -- (each request is signed, which takes a while: no more are sent once the budget is spent)
    if h : last >= Shred.maxData then
      for p in peers do
        if (← Sys.monoMs) >= deadline then
          break
        if p.state != 2 || round % 4 == 0 then
          port.send p.ip p.port (Repair.request Repair.highestWindowIndex seed pubkey p.key wall nonce slot 0)
          nonce := nonce + 1
          requests := requests + 1
    else
      let mut responders : UInt64 := 0
      for p in peers do
        if p.state == 1 then
          responders := responders + 1
      let mut sent := 0
      for h2 : i in [first:last + 1] do
        have hi : i < Shred.maxData := by have : i < last + 1 := h2.upper; omega
        let previous := asked[i]
        if shreds[i].size == 0 && sent < 400 && now - previous.sentAt >= 200 then
          if peers.size == 0 || (← Sys.monoMs) >= deadline then
            break
          -- After a turn through the responders, try one new candidate. Keep a separate
          -- cursor for these probes so the next one can reach past a silent candidate.
          let fresh := previous.tries == 0
          let probe := !fresh && responders >= 2 && responders < peers.size.toUInt64 &&
            previous.tries % responders == 0
          let start := if fresh then turn else if probe then previous.probePeer else previous.peer
          let next := (start + 1) % peers.size.toUInt64
          let mut chosen := next.toNat
          -- With fewer than two responders, continue ordinary round-robin retries.
          let count := if fresh || responders >= 2 then peers.size else 0
          for j in [0:count] do
            let k := ((next + j.toUInt64) % peers.size.toUInt64).toNat
            if hk : k < peers.size then
              if (peers[k].state != 1) == probe then
                chosen := k
                break
          if fresh then turn := chosen.toUInt64
          if h3 : chosen < peers.size then
            let peer := if probe then previous.peer else chosen.toUInt64
            let probePeer := if fresh || probe then chosen.toUInt64 else previous.probePeer
            asked := asked.set i ⟨now, peer, previous.tries + 1, probePeer⟩
            let p := peers[chosen]'h3
            port.send p.ip p.port (Repair.request Repair.windowIndex seed pubkey p.key wall nonce slot i.toUInt64)
            nonce := nonce + 1
            requests := requests + 1
            sent := sent + 1
          else
            break
    round := round + 1
    -- listen for a while once the requests are out, never past the budget: the fetch as a whole takes no
    -- longer than it was given (and the clock is read after every datagram, so however many keep coming
    -- they cannot hold it here). The while is counted from when the sending ended, not from when the round
    -- began: signing 400 requests can take longer than the 100 ms, and then only one answer was read a round.
    -- While the end is unknown, the listening stops as soon as a shred tells it: the shreds can then be asked
    -- for at once, rather than when the 300 ms are up (most of a small block's fetch, on every block).
    let endKnown := last < Shred.maxData
    let listenUntil := min ((← Sys.monoMs) + (if endKnown then 100 else 300)) deadline
    repeat
      let d ← port.recv
      if d.data.size != 0 then
        let mut who := peers.size
        for h : k in [0:peers.size] do
          let q := peers[k]'h.upper
          if q.ip == d.ip && q.port == d.port then
            who := k
        if hw : who < peers.size then
          if d.data.size == 132 then
            -- a stranger's ping: prove we hold our key, then it will answer
            if Repair.isPing d.data then
              port.send d.ip d.port (Repair.pong seed pubkey d.data)
              pings := pings + 1
          else if d.data.size == Shred.dataPayload + 4 then
            let p := d.data.extract 0 Shred.dataPayload
            let h := Shred.parse p
            let (mine, signed1) := Block.fromLeader leader signed p
            signed := signed1
            if hi : (h.ok && h.isData && h.slot == slot && mine) ∧ h.index.toNat < Shred.maxData then
              peers := peers.set who { peers[who]'hw with state := 1 } hw
              if h.flags &&& Shred.flagLastInSlot == Shred.flagLastInSlot && last >= Shred.maxData then
                last := h.index.toNat
                first := if tail != 0 && last + 1 > tail then last + 1 - tail else 0
                wanted := last + 1 - first
                have_ := countRange shreds first last
              if (shreds[h.index.toNat]'(by exact hi.right)).size == 0 && (first <= h.index.toNat && h.index.toNat <= last) then
                shreds := shreds.set h.index.toNat p (by exact hi.right)
                have_ := have_ + 1
      if (← Sys.monoMs) >= listenUntil || (last < Shred.maxData && (have_ >= wanted.toUInt64 || !endKnown)) then
        break
    -- (those that did not answer are silent, unless the listening was cut short by the end being learned)
    if endKnown || last >= Shred.maxData then
      for k in [0:peers.size] do
        if h : k < peers.size then
          if (peers[k]'h).state == 0 then
            peers := peers.set k { peers[k]'h with state := 2 } h
  return (⟨shreds.toArray, last, have_, requests, pings, first, wanted⟩, peers)

/-- `fetchFrom` with nothing in hand. -/
def fetch (port : Udp.Port) (seed pubkey : ByteArray) (peers : Array Peer) (slot : UInt64) (tail : Nat) (budgetMs : UInt64)
    : IO (Fetch × Array Peer) :=
  fetchFrom port seed pubkey peers slot tail budgetMs (Array.emptyWithCapacity 0) Shred.maxData ByteArray.empty

/-- Which of `n` fetchers gets the `attempt`-th request for `slot` (counting from 0): the next one each
time, so that a slot one fetcher cannot get (its validators slow to serve it, or the fetcher stuck) goes
to another, which asks other validators, on the retry. -/
def fetcherFor (slot attempt : UInt64) (n : Nat) : Nat :=
  if n == 0 then 0 else (slot.toNat % n + attempt.toNat % n) % n

def partMagic : ByteArray := "LSPART01".toUTF8

/-- What a fetch that ran out of time got of a slot, for the next attempt to go on from (by
`fetchFrom`'s `already` and `knownLast`) rather than start again: a tag, the index of the slot's last
shred (`Shred.maxData` while unknown), then each shred in hand after its index (4 bytes each). -/
def packPart (f : Fetch) : ByteArray := Id.run do
  let mut b := Fast.push32 partMagic (min f.last Shred.maxData).toUInt64
  for h : i in [0:f.shreds.size] do
    let p := f.shreds[i]'h.upper
    if p.size == Shred.dataPayload then
      b := Fast.push32 b i.toUInt64 ++ p
  return b

/-- The shreds of `slot` saved by `packPart` (by index, empty where none) and the index of its last shred
(`Shred.maxData` while unknown); none if `b` is not that. A shred is kept only if it says it is that
slot's data shred at its index, and the reading stops at the first that does not (two fetchers that
saved at once could leave a file mixed up). -/
def unpackPart (slot : UInt64) (b : ByteArray) : Array ByteArray × Nat := Id.run do
  if b.size < 12 || b.extract 0 8 != partMagic then
    return (Array.emptyWithCapacity 0, Shred.maxData)
  let saidLast := (Fast.le32 b 8).toNat
  let last := if saidLast < Shred.maxData then saidLast else Shred.maxData
  let mut shreds : Array ByteArray := Array.replicate Shred.maxData ByteArray.empty
  let mut any := false
  let mut o := 12
  while o + 4 + Shred.dataPayload <= b.size do
    let i := (Fast.le32 b o).toNat
    let p := b.extract (o + 4) (o + 4 + Shred.dataPayload)
    let h := Shred.parse p
    if !(h.ok && h.isData && h.slot == slot && h.index.toNat == i && (last >= Shred.maxData || i <= last)) then
      break
    if hi : i < shreds.size then
      shreds := shreds.set i p hi
      any := true
    o := o + 4 + Shred.dataPayload
  -- (with no shred of the slot in it, nothing in it is believed, the last index either)
  if !any then
    return (Array.emptyWithCapacity 0, Shred.maxData)
  return (shreds, last)

def magic : ByteArray := "LSBLOCK1".toUTF8

/-- A saved block: a tag, the leader's key, the parent's blockhash and last Merkle root, then the shreds. -/
def pack (r : Block.Report) (previous previousRoot : ByteArray) (shreds : Array ByteArray) : ByteArray := Id.run do
  -- (a parent's blockhash or root not known is written as zeros, which `Block.recorded` reads as not known)
  let mut b := magic ++ r.leader ++ Block.toRecord previous ++ Block.toRecord previousRoot
  for p in shreds do
    b := b ++ p
  return b

/-- `rootChecked`: the first set was checked against the root of the parent's last set; `unlinked`: why the
parent's blockhash is not known, when it is not. -/
def printReport (r : Block.Report) (previous : ByteArray) (elapsedMs : UInt64) (rootChecked : Bool)
    (unlinked : String) : IO Unit := do
  IO.println s!"leader       {Base58.encode r.leader}"
  IO.println s!"parent       slot {r.parentSlot}{if r.linked then s!", blockhash {Base58.encode previous}" else s!" ({unlinked}: the first entry is not checked)"}"
  IO.println s!"shreds       {r.shreds} in {r.sets} sets: every Merkle path valid, every set signed by the leader and chained to the one before{if rootChecked then ", the first to the parent block" else ""}"
  IO.println s!"entries      {r.entries} ({r.ticks} ticks) · {Fmt.thousands r.bytes.toUInt64} bytes"
  IO.println s!"history      {Fmt.thousands r.hashes} hashes recomputed: the chain is unbroken"
  IO.println s!"transactions {Fmt.thousands r.transactions.toUInt64} · {Fmt.thousands r.signatures.toUInt64} signatures, all valid"
  IO.println s!"blockhash    {Base58.encode r.blockhash}"
  if r.bankHash.size == 32 then
    IO.println s!"bank hash    {Base58.encode r.bankHash} (as the leader computed it; not recomputed here)"
  if r.producer != "" then
    IO.println s!"produced by  {r.producer}"
  IO.println s!"verified     in {elapsedMs} ms"

/-- Verifies a block saved with `--save`. -/
def fromFile (path : String) : IO Unit := do
  let b ← Sys.readFile path 0x4000000
  if b.size < 104 + Shred.dataPayload || b.extract 0 8 != magic || (b.size - 104) % Shred.dataPayload != 0 then
    RunProgram.fail s!"{path} is not a saved block"
  let t0 ← Sys.monoMs
  -- (a parent's blockhash or last root saved as zeros was not known when the block was saved, as in the
  -- node's spool or from a replay fetcher: that tie to the parent is not checked, as for `block SLOT`)
  let r := Block.checkSaved b
  let t1 ← Sys.monoMs
  IO.println s!"slot         {r.slot} (from {path})"
  if r.error != "" then
    IO.println s!"result       INVALID: {r.error}"
    Sys.exit 1
  printReport r (Block.recorded (b.extract 40 72)) (t1 - t0) ((Block.recorded (b.extract 72 104)).size == 32) "not recorded with the block"

/-- What a running node (its `--metrics` address) knows: the cluster's newest slot, every identity (a key
the leader might have), a random `want` of the validators that can be asked for blocks, and how many
there are: none, if no node answers there or it knows no such validator yet. -/
def learn (node : String) (want : Nat) : IO (UInt64 × ByteArray × Array Peer × Nat) := do
  let (nodeIp, nodePort) := parseAddr node
  let summary ← httpGet nodeIp nodePort "/summary.json"
  let listing ← httpGet nodeIp nodePort "/nodes.json"
  let shredVersion := jsonField summary "shredVersion" 0
  let mut candidates := ByteArray.emptyWithCapacity (32 * 8192)
  let mut known : Array Peer := Array.emptyWithCapacity 4096
  for row in nodeRows listing do
    let key := Base58.decode (jsonField row "identity" 0)
    let repair := jsonField row "repair" 0
    if key.size == 32 then
      candidates := candidates ++ key
      let (ip, port) := parseAddr repair
      if ip != 0 && port != 0 && jsonField row "shredVersion" 0 == shredVersion then
        known := known.push ⟨key, ip, port, 0⟩
  let count := min want known.size
  let mut peers : Array Peer := Array.emptyWithCapacity count
  if count == known.size then
    peers := known
  else if count != 0 then
    -- Space the sample around the whole list and rotate it by a random offset.
    let random ← IO.getRandomBytes 8
    -- Even one peer per byte of an httpMaxAnswer response fits in this product.
    let total := known.size.toUInt64
    let offset := Wire.u64 random 0 % total
    for j in [0:count] do
      let i := ((offset + j.toUInt64 * total / count.toUInt64) % total).toNat
      if h : i < known.size then
        peers := peers.push (known[i]'h)
  return (number (jsonField summary "tipSlot" 0), candidates, peers, known.size)

def main : IO Unit := do
  let args ← RunProgram.args
  let mut slot : UInt64 := 0
  let mut save := ""
  let mut file : Option String := none
  let mut fetchOption := ""
  let mut node := "127.0.0.1:9184"
  let mut want : UInt64 := 24
  let mut i := 2
  while i < args.size do
    let a := RunProgram.part args i
    if a == "--help" || a == "-h" then
      IO.print usage
      return
    if a == "--node" || a == "--peers" || a == "--save" || a == "--file" then
      if i + 1 >= args.size then
        RunProgram.fail s!"{a} needs a value"
        return
      let v := RunProgram.part args (i + 1)
      if a == "--file" then
        if file.isSome then
          RunProgram.fail "--file may only be specified once"
          return
        file := some v
      else if a == "--node" then
        node := v
        fetchOption := a
      else if a == "--save" then
        save := v
        fetchOption := a
      else
        want := number v
      i := i + 2
    else
      slot := number a
      if slot == 0 then
        RunProgram.fail s!"'{a}' is not a slot number"
      i := i + 1

  match file with
  | some path =>
    if slot != 0 then
      RunProgram.fail "--file cannot be used with a slot"
      return
    if fetchOption != "" then
      RunProgram.fail s!"--file cannot be used with {fetchOption}"
      return
    fromFile path
    return
  | none => pure ()

  let (tip, candidates, peers, known) ← learn node want.toNat
  if peers.size == 0 then
    RunProgram.fail s!"no leansol node answers at {node}, or it knows no validator with a repair address yet (start one with --metrics and give it a minute, or name one with --node)"
  if slot == 0 then
    if tip < 24 then
      RunProgram.fail s!"cannot choose a block 24 slots behind tip {tip}: give an explicit slot or wait for the tip to advance"
      return
    slot := tip - 24
  let seed ← IO.getRandomBytes 32
  let pubkey := Ed25519.publicKey seed
  IO.println s!"slot         {slot} (the cluster is at {tip})"
  IO.println s!"asking       {peers.size} of {known} validators with a repair address; {candidates.size / 32} keys could be the leader"

  let port ← Udp.bind 0 0 20
  Sys.setRecvBuffer port.sock 8388608
  let t0 ← Sys.monoMs
  let (got, asked) ← fetch port seed pubkey peers slot 0 12000
  let t1 ← Sys.monoMs
  let mut answered := 0
  for p in asked do
    if p.state == 1 then
      answered := answered + 1
  if got.last >= Shred.maxData then
    RunProgram.fail s!"nobody returned the end of slot {slot} ({got.requests} requests, {got.pings} pings answered): it may have been skipped, or is too old or too new"
    return
  let shreds := got.block
  if h : shreds.size = 0 then
    RunProgram.fail s!"only {got.have_} of {got.last + 1} shreds arrived in time"
  else
    IO.println s!"fetched      {got.have_} shreds in {t1 - t0} ms · {got.requests} requests · {answered} validators answered · {got.pings} pings answered"

    -- the parent's blockhash, from the end of the parent block: its last batch of entries
    let first := Shred.parse (shreds[0]'(by omega))
    let parent := slot - first.parentOffset
    let (tail, _) ← fetch port seed pubkey asked parent 64 6000
    let (previous, previousRoot) := ending tail
    let t2 ← Sys.monoMs
    let r := Block.verify shreds candidates Wire.bad previous previousRoot
    let t3 ← Sys.monoMs
    if r.error != "" then
      IO.println s!"result       INVALID: {r.error}"
      Sys.exit 1
    printReport r previous (t3 - t2) (previousRoot.size == 32) "could not be fetched"
    if save != "" then
      if !(← Sys.writeFileMode save (pack r previous previousRoot shreds) 0x1a4) then
        RunProgram.fail s!"cannot write {save}"
      IO.println s!"saved        {save}"

end RunBlock
