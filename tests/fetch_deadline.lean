import Sys
import Net.Udp
import RunBlock

/-! Fetching a block by repair (`RunBlock.fetchFrom`), against peers on loopback played by a child process.

On mainnet a fetcher of `leansol replay --live` was asked again and again for a block (slot 477367380)
that validators served slowly: each attempt began from nothing and ran out of time, always on the same
fetcher, and the replay waited on it for good. Here:

- a peer that floods the fetch with datagrams it can do nothing with (shred-sized junk, ping-sized junk,
  and real shreds of another slot) does not keep it past its budget, and neither do more peers to ask
  than there is time to sign requests to;
- a peer that answers every request at once gets a block in one attempt: the answers are read between
  rounds of requests, however long signing those takes; and the shreds are asked for as soon as the
  slot's end is learned;
- a peer that answers only one request in four gets a block over several short attempts when each goes
  on from what the last one got (`packPart`, `unpackPart`), where one attempt alone does not;
- what `unpackPart` will not take, and which fetcher gets each attempt at a slot (`fetcherFor`).

The block is a real one of mainnet (`tests/blocks/mainnet-474319150.block`, its leader and 320 data
shreds). Nothing leaves the machine. -/

def loopback : UInt32 := 0x7f000001

/-- A plain UDP socket on a loopback port of its own, waiting at most 20 ms for a datagram. -/
def socket : IO (UInt64 × UInt16) := do
  let fd ← Sys.udpSocket
  let _ ← Sys.bind fd loopback 0
  Sys.setTimeout fd 20 20
  return (fd, ← Sys.localPort fd)

/-- How many of `a` are not empty. -/
def count (a : Array ByteArray) : Nat := Id.run do
  let mut n := 0
  for b in a do
    if b.size != 0 then
      n := n + 1
  return n

/-- Whether `a` and `b` hold the same byte strings, in order. -/
def same (a b : Array ByteArray) : Bool := Id.run do
  if a.size != b.size then
    return false
  for h : i in [0:a.size] do
    if h2 : i < b.size then
      if a[i]'h.upper != b[i]'h2 then
        return false
  return true

def filled (n : Nat) (v : UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    b := b.push v
  return b

/-- The child: sends `to` datagrams it can do nothing with, as fast as it can, until it is killed. -/
def flood (fd : UInt64) (to : UInt16) (other : Array ByteArray) : IO Unit := do
  let mut n := 0
  repeat
    let _ ← Sys.sendTo fd loopback to (filled (Shred.dataPayload + 4) (n % 251).toUInt8)
    let _ ← Sys.sendTo fd loopback to (filled 132 7)
    let _ ← Sys.sendTo fd loopback to (filled 9 1)
    if h : n % other.size < other.size then
      let _ ← Sys.sendTo fd loopback to ((other[n % other.size]'h) ++ filled 4 0)
    n := n + 1

/-- The child: a repair peer holding `shreds` that answers only every `every`-th request for one of them (and
every request for the highest, with the last), until it is killed. -/
def serve (fd : UInt64) (shreds : Array ByteArray) (every : Nat) : IO Unit := do
  let mut n := 0
  repeat
    let d ← Sys.recvFrom fd 2048
    if d.data.size == 160 then
      let kind := Fast.le32 d.data 0
      let nonce := d.data.extract 140 144
      let index := (Fast.le64 d.data 152).toNat
      if kind == Repair.highestWindowIndex then
        if h : shreds.size - 1 < shreds.size then
          let _ ← Sys.sendTo fd d.ip d.port ((shreds[shreds.size - 1]'h) ++ nonce)
      else if kind == Repair.windowIndex then
        if h : index < shreds.size then
          if n % every == 0 then
            let _ ← Sys.sendTo fd d.ip d.port ((shreds[index]'h) ++ nonce)
          n := n + 1

def main : IO Unit := do
  let file ← IO.FS.readBinFile "tests/blocks/mainnet-474319150.block"
  let leader := file.extract 8 40
  let mut shreds : Array ByteArray := Array.emptyWithCapacity 512
  for i in [0:(file.size - 104) / Shred.dataPayload] do
    shreds := shreds.push (file.extract (104 + Shred.dataPayload * i) (104 + Shred.dataPayload * (i + 1)))
  let slot := (Shred.parse (shreds[0]!)).slot
  let seed := Sha256.hash "fetch_deadline".toUTF8
  let pubkey := Ed25519.publicKey seed

  -- 1. a flood of datagrams that are no use, and more peers to ask than there is time to sign requests to
  -- (each request is signed, and the old code sent them all before it looked at the clock. 6,000 used to take
  -- seconds, but since Ed25519's field arithmetic got faster (#136) a GitHub runner signs them all within the
  -- budget, and the check failed with the code right; 60,000 leave ten times the room)
  let port ← Udp.bind loopback 0 20
  let (peerFd, peerPort) ← socket
  let to ← Sys.localPort port.sock
  let pid ← Sys.fork
  if pid == 0 then
    Sys.dieWithParent
    flood peerFd to shreds
    Sys.exit 0
  let mut peers : Array RunBlock.Peer := Array.emptyWithCapacity 60000
  for _ in [0:60000] do
    peers := peers.push { key := filled 32 3, ip := loopback, port := peerPort, state := 0 }
  -- (timed on the clock the budget is on, `monoMs`, read before fetchFrom reads its start: a fetch that ran to
  -- its deadline then reads at least 1000 ms. The deadline is whole milliseconds on that clock, so it can come
  -- up to 1 ms less than 1000 ms after the start; read on the wall clock, which is a fixed fraction of a
  -- millisecond off it, that can read 999 ms, often on some machines)
  let t0 ← Sys.monoMs
  let (got, _) ← RunBlock.fetchFrom port seed pubkey peers (slot + 1) 0 1000 (Array.emptyWithCapacity 0) Shred.maxData leader
  let took := (← Sys.monoMs) - t0
  Sys.kill pid 9
  IO.println s!"a peer floods the fetch with junk and another slot's shreds, and 60000 peers are to be asked: nothing taken: {got.have_ == 0}"
  IO.println s!"  the sending stopped at the budget (fewer than 60000 requests): {got.requests < 60000}"
  IO.println s!"  the budget of 1000 ms used up: {took >= 1000}; returned within 1500 ms: {took < 1500}"

  -- 2. a peer that answers every request at once: the answers are read while more requests are being signed
  let port ← Udp.bind loopback 0 20
  Sys.setRecvBuffer port.sock 8388608
  let (peerFd, peerPort) ← socket
  let pid ← Sys.fork
  if pid == 0 then
    Sys.dieWithParent
    serve peerFd shreds 1
    Sys.exit 0
  let peers : Array RunBlock.Peer := #[{ key := filled 32 5, ip := loopback, port := peerPort, state := 0 }]
  let (prompt, _) ← RunBlock.fetchFrom port seed pubkey peers slot 0 10000 (Array.emptyWithCapacity 0) Shred.maxData leader
  IO.println s!"a peer that answers every request: one attempt of 10 s gets the block: {prompt.complete && same prompt.block shreds}"
  -- (the shreds are asked for as soon as the end is learned, not once the 300 ms of listening for it are up:
  -- an attempt of 250 ms at the last 8 shreds gets them, where it used to spend all of it listening)
  let port8 ← Udp.bind loopback 0 20
  let t0 ← Sys.monoMs
  let (ending8, _) ← RunBlock.fetchFrom port8 seed pubkey peers slot 8 250 (Array.emptyWithCapacity 0) Shred.maxData leader
  let took := (← Sys.monoMs) - t0
  Sys.kill pid 9
  IO.println s!"  an attempt of 250 ms at the last 8 shreds gets them: {ending8.complete && ending8.have_ == 8}, before the 250 ms are up: {took < 250}"

  -- 3. a peer that answers one request in four
  let port ← Udp.bind loopback 0 20
  Sys.setRecvBuffer port.sock 8388608
  let (peerFd, peerPort) ← socket
  let pid ← Sys.fork
  if pid == 0 then
    Sys.dieWithParent
    serve peerFd shreds 4
    Sys.exit 0
  let peers : Array RunBlock.Peer := #[{ key := filled 32 4, ip := loopback, port := peerPort, state := 0 }]
  let (alone, _) ← RunBlock.fetch port seed pubkey peers slot 0 300
  IO.println s!"a slow peer: one attempt of 300 ms gets the block: {alone.complete}"
  let mut part := ByteArray.empty
  let mut attempts := 0
  let mut block : Array ByteArray := Array.emptyWithCapacity 0
  let mut grew := true
  while attempts < 100 && block.size == 0 do
    let (already, knownLast) := RunBlock.unpackPart slot part
    let (got, _) ← RunBlock.fetchFrom port seed pubkey peers slot 0 300 already knownLast leader
    attempts := attempts + 1
    if got.complete then
      block := got.block
    else
      let next := RunBlock.packPart got
      if next.size < part.size then
        grew := false
      part := next
  Sys.kill pid 9
  IO.println s!"  attempts of 300 ms, each going on from the last: the block got: {block.size == shreds.size}, in more than one: {attempts > 1}, what was saved only grew: {grew}"
  IO.println s!"  the shreds are the block's: {same block shreds}; it verifies: {(Block.verify block leader 0 ByteArray.empty ByteArray.empty).error == ""}"

  -- 4. what unpackPart takes
  let full : RunBlock.Fetch := ⟨(Array.replicate Shred.maxData ByteArray.empty).set! 0 (shreds[0]!) |>.set! 5 (shreds[5]!), 319, 2, 0, 0, 0, 320⟩
  let saved := RunBlock.packPart full
  let (back, last) := RunBlock.unpackPart slot saved
  let kept := count back
  IO.println s!"saved shreds 0 and 5, the last 319: back {kept} shreds, 0 and 5 the same: {back[0]! == shreds[0]! && back[5]! == shreds[5]!}, last {last}"
  IO.println s!"  read as another slot's: {(RunBlock.unpackPart (slot + 1) saved).1.size} shreds, last unknown: {(RunBlock.unpackPart (slot + 1) saved).2 == Shred.maxData}"
  IO.println s!"  cut short in the second shred: {count (RunBlock.unpackPart slot (saved.extract 0 (saved.size - 10))).1} shred"
  let swapped := saved.extract 0 12 ++ Fast.push32 ByteArray.empty 7 ++ saved.extract 16 saved.size
  IO.println s!"  the first shred filed under the wrong index: {(RunBlock.unpackPart slot swapped).1.size} shreds"
  IO.println s!"  not a saved fetch: {(RunBlock.unpackPart slot (file.extract 0 4096)).1.size} shreds; nothing: {(RunBlock.unpackPart slot ByteArray.empty).1.size}"

  -- 5. which fetcher gets each attempt
  let mut order := ""
  for a in [0:5] do
    order := order ++ s!" {RunBlock.fetcherFor 477367380 a.toUInt64 24}"
  IO.println s!"slot 477367380, 24 fetchers, attempts 0 to 4:{order}"
  let mut differ := true
  for s in [0:300] do
    for a in [0:30] do
      for n in [2:30] do
        if RunBlock.fetcherFor s.toUInt64 a.toUInt64 n == RunBlock.fetcherFor s.toUInt64 (a + 1).toUInt64 n
            || RunBlock.fetcherFor s.toUInt64 a.toUInt64 n >= n then
          differ := false
  IO.println s!"  for any slot and 2 to 29 fetchers, one attempt and the next go to different ones, each in range: {differ}"
  IO.println s!"  one fetcher: {RunBlock.fetcherFor 477367380 3 1}; none: {RunBlock.fetcherFor 477367380 3 0}"
