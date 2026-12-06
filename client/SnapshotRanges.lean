import SnapshotHttp
import Crypto.Sha256
import Encoding.Base64

/-! Read independent HTTP ranges in parallel, in the order the compressed archive is unpacked. -/
namespace SnapshotRanges

abbrev Endpoint := UInt32 × UInt16 × String

structure Plan where
  sources : Array Endpoint
  total : UInt64
  /-- The canonical RFC 9530 Repr-Digest field for the full compressed archive, including on a 206. -/
  digest : String
  deriving Inhabited

/-- Accept a SHA-256 digest of exactly 32 bytes, with canonical Base64 and delimiters. -/
def validDigest (field : String) : Bool := Id.run do
  let b := field.toUTF8
  if b.size != 54 then return false
  let digest := Base64.decode (String.fromUTF8! (b.extract 9 53))
  return digest.size == 32 && field == s!"sha-256=:{Base64.encode digest}:"

/-- A 206 is usable only when its range, length and representation describe these exact bytes. -/
def matchesRange (r : RunSnapshot.Response) (p : Plan) (start len : UInt64) : Bool :=
  r.status == 206 && r.coding == "" && (r.encoding == "" || r.encoding == "identity") &&
  r.length == len && r.range == s!"bytes {start}-{start + len - 1}/{p.total}" &&
  r.digest == p.digest && r.body.size.toUInt64 <= len

/-- Read the exact body of one bounded range before any of it is passed to the unpacker. Both an
idle socket and a peer sending a trickle have a time limit. A short read can be retried elsewhere. -/
def readBody (r : RunSnapshot.Response) (len deadline : UInt64) : IO ByteArray := do
  let mut got := r.body.size.toUInt64
  if got > len then return ByteArray.empty
  let buf := Sys.scratch len.toNat
  let addr := Unsafe.addr buf + 24
  Mem.copy addr (Unsafe.addr r.body + 24) got
  while got < len do
    let now ← Sys.monoMs
    if now >= deadline then return ByteArray.empty
    Sys.setTimeout r.fd 20 (deadline - now)
    let n ← Sys.syscall 0 r.fd (addr + got) (len - got) 0 0 0
    if n == 0 then return ByteArray.empty
    if Sys.isErr n then
      if Sys.errno n != 4 then return ByteArray.empty
    else
      got := got + n
  return ← Sys.setSize buf got

def probe (source : Endpoint) : IO (Option Plan) := do
  let (ip, port, path) := source
  let deadline := (← Sys.monoMs) + 3000
  let r ← RunSnapshot.httpRange ip port path 0 0 3000
  if r.status == 0 && r.fd == 0 then return none
  let value := r.range.toUTF8
  let total := RunBlock.number (String.fromUTF8! (value.extract 10 value.size))
  let p : Plan := ⟨#[source], total, r.digest⟩
  let mut ok := total > 0 && total <= 0x1FFFFFFFFFFFFFFF && validDigest r.digest && matchesRange r p 0 1
  if ok then
    let body ← readBody r 1 deadline
    ok := body.size == 1
  Sys.close r.fd
  return if ok then some p else none

/-- The first ranked source identifies the requested representation. Other sources join only if
both the digest and the range total match. One usable source needs no parallel workers. -/
def select (sources : Array Endpoint) : IO (Option Plan) := do
  if h : 0 < sources.size then
    if sources.size < 2 then return none
    match ← probe (sources[0]'h) with
    | none => return none
    | some primary =>
      let mut peers := primary.sources
      for hk : i in [1:min sources.size 4] do
        let peer := sources[i]'(Nat.lt_of_lt_of_le hk.upper (Nat.min_le_left _ _))
        let (ip, port, path) := peer
        let mut duplicate := false
        for entry in peers do
          let (host, service, file) := entry
          if host == ip && service == port && file == path then duplicate := true
        if !duplicate then
          match ← probe peer with
          | some other =>
            if other.total == primary.total && other.digest == primary.digest then
              peers := peers.push peer
          | none => pure ()
      return if peers.size >= 2 then some { primary with sources := peers } else none
  else
    return none

/-- An integral number of SHA-256 blocks. Each lane needs at most one range plus its pipe buffer. -/
def rangeBytes : UInt64 := 1048576

/-- Reads the range starting at `start`. If a source disconnects or changes its headers, the next
peer starts again at the same offset. A lane sticks with the peer that last completed a range. -/
def lane (p : Plan) (first lanes out : UInt64) : IO Unit := do
  let mut offset := first * rangeBytes
  let mut preferred := first.toNat
  while offset < p.total do
    let len := min rangeBytes (p.total - offset)
    let mut complete := false
    for k in [0:p.sources.size] do
      let i := (preferred + k) % p.sources.size
      if hi : i < p.sources.size then
        let (ip, port, path) := p.sources[i]
        let deadline := (← Sys.monoMs) + 30000
        let r ← RunSnapshot.httpRange ip port path offset (offset + len - 1) 30000
        if r.status != 0 || r.fd != 0 then
          let body ← if matchesRange r p offset len then readBody r len deadline else pure ByteArray.empty
          Sys.close r.fd
          if body.size.toUInt64 == len then
            if !(← Sys.writeFully out body) then return
            preferred := i
            complete := true
            break
    if !complete then return
    offset := offset + lanes * rangeBytes

structure Lane where
  fd : UInt64
  pid : UInt64
  deriving Inhabited

structure Stream where
  plan : Plan
  lanes : Array Lane
  received : UInt64
  hashState : ByteArray
  error : String
  deriving Inhabited

/-- Reap only our own range processes. The caller can have live shard workers of its own. -/
def Stream.close (s : Stream) : IO Unit := do
  for l in s.lanes do
    Sys.close l.fd
    Sys.kill l.pid 9
  for l in s.lanes do
    while Sys.errno (← Sys.syscall 61 l.pid 0 0 0 0 0) == 4 do
      pure ()

/-- Each child owns one pipe and handles every n-th range. Pipe back pressure bounds lookahead
when an earlier range takes longer or when the unpacker is busy. -/
def openStream (p : Plan) : IO Stream := do
  let mut s : Stream := ⟨p, #[], 0, Sha256.init, ""⟩
  let count := min p.sources.size ((p.total + rangeBytes - 1) / rangeBytes).toNat
  let parent ← Sys.getpid
  for i in [0:count] do
    let (reading, writing) ← Sys.pipe
    Sys.setPipeSize writing rangeBytes
    let pid ← Sys.fork
    if pid == 0 then
      Sys.dieWithParent
      if (← Sys.syscall 110 0 0 0 0 0 0) == parent then
        Sys.close reading
        for l in s.lanes do
          Sys.close l.fd
        lane p i.toUInt64 count.toUInt64 writing
      Sys.exit 0
    Sys.close writing
    if Sys.isErr pid then
      Sys.close reading
      s.close
      return { s with lanes := #[], error := "could not start a snapshot range worker" }
    s := { s with lanes := s.lanes.push ⟨reading, pid⟩ }
  return s

/-- Take the next contiguous range; a failed range or a final digest mismatch ends the stream with
an error. Read through the last range before publishing a full store. -/
def Stream.next (s : Stream) : IO (Stream × ByteArray) := do
  if s.error != "" || s.received >= s.plan.total then return (s, ByteArray.empty)
  let index := (s.received / rangeBytes).toNat % s.lanes.size
  if h : index < s.lanes.size then
    let len := min rangeBytes (s.plan.total - s.received)
    let (why, data) ← Sys.readAllFrom (s.lanes[index].fd) len.toNat len.toNat
    if why != 0 || data.size.toUInt64 != len then
      return ({ s with error := s!"could not fetch snapshot range at byte {s.received} from any matching source" }, ByteArray.empty)
    let received := s.received + len
    let full := data.size / 64
    let state := Sha256.blocks s.hashState data 0 full
    if received == s.plan.total then
      let digest := Sha256.finish state (data.extract (full * 64) data.size) received
      if s.plan.digest != s!"sha-256=:{Base64.encode digest}:" then
        return ({ s with error := "compressed snapshot SHA-256 does not match Repr-Digest" }, ByteArray.empty)
    return ({ s with received := received, hashState := state }, data)
  else
    return ({ s with error := "no snapshot range workers" }, ByteArray.empty)

end SnapshotRanges
