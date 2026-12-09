import Sys
import Fmt
import Net.Ip
import Encoding.Zstd
import Encoding.Tar
import Encoding.Base58
import Encoding.Hex
import Solana.Snapshot
import Solana.Accounts
import Solana.SnapshotCheck
import Solana.StatusCache
import RunBlock
import SnapshotFrames

/-!
# `leansol snapshot` and `leansol account`

Loads a snapshot, the whole state of the chain at one slot, from a file or
straight from a validator, without ever holding the archive:

    bytes → Zstandard → tar → accounts → one of several processes, by address

Each of those processes keeps one shard of the accounts store: it files
every account it is sent, keeps only the newest version of each, and adds
that version's lattice hash to a running sum. When the stream ends the sums
are added together, and the result has to be the lattice hash the manifest
records and the hash the snapshot is named after, the one validators
announce. An account altered, missing or added changes it.
-/

namespace RunSnapshot

def usage : String :=
  "usage: leansol snapshot (--file ARCHIVE | --from HOST:PORT | --url URL) [options]\n" ++
  "       leansol snapshot (--incremental-file ARCHIVE | --incremental-url URL) [--accounts DIR] [--expect HASH]\n" ++
  "       leansol snapshot --find [--base SLOT] [--private] [--nodes HOST:PORT]\n" ++
  "       leansol account ADDRESS [--accounts DIR] [--data FILE]\n" ++
  "\n" ++
  "  snapshot            load a snapshot into an accounts store, verifying every account against\n" ++
  "                      the snapshot's lattice hash\n" ++
  "    --file ARCHIVE    a snapshot archive on disk (snapshot-<slot>-<hash>.tar.zst)\n" ++
  "    --from HOST:PORT  a validator's RPC port: asks it for its newest full snapshot\n" ++
  "    --url URL         http://HOST:PORT/snapshot-<slot>-<hash>.tar.zst\n" ++
  "    --accounts DIR    where the store goes (default: accounts)\n" ++
  "    --workers N       processes filing accounts, and shards in the store (default 16)\n" ++
  "    --expect HASH     the snapshot hash to insist on (default: the one in the archive's name)\n" ++
  "    --replace         load a full snapshot beside the existing store and replace it once verified\n" ++
  "                      (needs room for both stores during the load). A publication failure that leaves\n" ++
  "                      no store returns exit status 2.\n" ++
  "    --peek            read the manifest, say what the snapshot holds and needs, and stop\n" ++
  "    --one-process     unpack the archive in the process that reads the tar, as before the\n" ++
  "                      unpacking had a process of its own (slower; the result is the same)\n" ++
  "    --decoders K      decode the archive's Zstandard frames in K processes at once (2 to 64; default:\n" ++
  "                      one stream). Agave 4.4 and later write archives as frames of 32 MiB of tar each\n" ++
  "      --frame-limit B a frame not whole after B bytes (default 64 MiB) is decoded as it comes, in one\n" ++
  "                      stream, as an archive of a single frame is\n" ++
  "    --zstd libzstd    undo the Zstandard with libzstd's decoder, as machine code (lib/Encoding/ZstdCode.lean),\n" ++
  "                      instead of the one in Lean (--zstd lean, the default): the same output, faster\n" ++
  "    --nodes HOST:PORT a running leansol node (default 127.0.0.1:9184): its view of gossip says\n" ++
  "                      how many validators announce the snapshot being loaded\n" ++
  "    --find            list the full snapshots validators announce in gossip, each with the newest\n" ++
  "                      incremental snapshot on it, and who serves them (up to 4; of two or more, each\n" ++
  "                      is read from for 3 s, all at once, and the fastest is listed first)\n" ++
  "      --base SLOT     only the full snapshot of SLOT (an incremental for a store loaded from it)\n" ++
  "      --private       ask sources at private addresses too (a test cluster)\n" ++
  "    --incremental-file ARCHIVE, --incremental-url URL\n" ++
  "                      apply an incremental snapshot to the store in DIR, which must hold the full\n" ++
  "                      snapshot it is built on (incremental-snapshot-<base>-<slot>-<hash>.tar.zst;\n" ++
  "                      a URL of only http://HOST:PORT asks the validator for its newest). The store\n" ++
  "                      becomes that of the incremental's slot, verified as a full load is; if anything\n" ++
  "                      does not check out it is put back as it was (exit status 1). One that fails\n" ++
  "                      and cannot be put back leaves DIR with no store, and exits with status 2\n" ++
  "  account ADDRESS     look an account up in a store\n"

def fail (message : String) : IO Unit := do
  IO.eprintln s!"leansol: {message}"
  Sys.exit 1

-- ------------------------------------------------------------------- sources

/-- A response's status, length and redirect target, and the start of its body; and the transfer coding the body
is sent in ("" if none: the bytes are the file's). -/
structure Response where
  fd : UInt64
  status : Nat
  length : UInt64
  location : String
  body : ByteArray
  coding : String
  deriving Inhabited

def noResponse : Response := ⟨0, 0, 0, "", ByteArray.empty, ""⟩

/-- The value of header `name` (lower case) in the header block `head`, or "". (HTTP allows spaces and tabs
around a value, which are not part of it.) -/
def headerValue (head : ByteArray) (name : String) : String := Id.run do
  let mut lower := ByteArray.emptyWithCapacity head.size
  for c in head do
    lower := lower.push (if c >= 65 && c <= 90 then c + 32 else c)
  let key := s!"\r\n{name}:".toUTF8
  let at_ := RunBlock.findAt lower key 0
  if at_ == lower.size then
    return ""
  let mut start := at_ + key.size
  for h : k in [start:head.size] do
    if head[k]'h.upper != 32 && head[k]'h.upper != 9 then
      break
    start := k + 1
  -- (the value ends at the line's end, and before the spaces and tabs that end it)
  let mut stop := start
  for h : k in [start:head.size] do
    let c := head[k]'h.upper
    if c == 13 then
      break
    if c != 32 && c != 9 then
      stop := k + 1
  return String.fromUTF8! (head.extract start stop)

/-- Whether `c` is an ASCII digit. -/
def digit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

/-- The status of the response that starts with `head`: its status line must start "HTTP/1.", then a digit,
a space, three digits and a space or the line's end ("HTTP/1.1 200 OK", "HTTP/1.0 206 Partial Content",
"HTTP/1.1 200\r\n"); 0 for anything else. (Each byte below '0' once counted as a 0: "HTTP/1.1 2  OK" was
a 200.) -/
def statusOf (head : ByteArray) : Nat :=
  if h : 13 ≤ head.size then
    let a := head[9]'(by omega)
    let b := head[10]'(by omega)
    let c := head[11]'(by omega)
    let after := head[12]'(by omega)
    if head.extract 0 7 == "HTTP/1.".toUTF8 && digit (head[7]'(by omega)) && head[8]'(by omega) == 32 &&
        digit a && digit b && digit c && (after == 32 || after == 13) then
      (a.toNat - 48) * 100 + (b.toNat - 48) * 10 + (c.toNat - 48)
    else
      0
  else
    0

/-- Sends a request (`GET`, or `HEAD` for the headers alone) and reads the response headers. `from_` asks for the body from that byte on. -/
def httpOpen (method : String) (ip : UInt32) (port : UInt16) (path : String) (from_ timeoutMs : UInt64) : IO Response := do
  let fd ← Sys.tcpSocket
  Sys.setTimeout fd 20 timeoutMs
  Sys.setTimeout fd 21 timeoutMs
  if Sys.isErr (← Sys.connect fd ip port) then
    Sys.close fd
    return noResponse
  let range := if from_ == 0 then "" else s!"Range: bytes={from_}-\r\n"
  let request := s!"{method} {path} HTTP/1.1\r\nHost: {Ip.toString ip}:{port}\r\nAccept: */*\r\nConnection: close\r\n{range}\r\n"
  if !(← Sys.sendAll fd request.toUTF8) then
    Sys.close fd
    return noResponse
  let mut head := ByteArray.emptyWithCapacity 65536
  let stop := "\r\n\r\n".toUTF8
  let mut at_ := 0
  repeat
    let chunk ← Sys.read fd 16384
    if chunk.size == 0 then
      Sys.close fd
      return noResponse
    head := head ++ chunk
    at_ := RunBlock.findAt head stop 0
    if at_ != head.size || head.size > 60000 then
      break
  let status := statusOf head
  if at_ != head.size && status != 0 then
    let headers := head.extract 0 (at_ + 2)
    return ⟨fd, status, RunBlock.number (headerValue headers "content-length"), headerValue headers "location", head.extract (at_ + 4) head.size,
      headerValue headers "transfer-encoding"⟩
  else
    Sys.close fd
    return noResponse

/-- The downloader expects the archive bytes as stored, on the initial response and each restart. -/
def codingError (host path coding : String) : String :=
  s!"{host} sends {path} with Transfer-Encoding: {coding}, which this client does not undo"

/-- Where the bytes of the archive come from. -/
structure Source where
  http : Bool
  fd : UInt64
  ip : UInt32
  port : UInt16
  path : String
  /-- the archive's size, 0 if not known -/
  total : UInt64
  received : UInt64
  /-- bytes of the body that came with the headers -/
  early : ByteArray
  failures : UInt64
  reconnects : UInt64
  /-- after reconnecting to a server that starts the file over: bytes still to drop -/
  discard : UInt64
  error : String
  deriving Inhabited

/-- The next bytes of the archive; none when it has ended (or `error` is set).

A connection that drops is taken up again where it stopped. Some servers
honour a request for the rest of a file; a validator's does not and sends
the file from its start, so then what was already received is read again
and dropped. -/
def Source.next (s0 : Source) : IO (Source × ByteArray) := do
  let mut s := s0
  repeat
    let mut chunk := s.early
    if chunk.size != 0 then
      s := { s with early := ByteArray.empty }
    else
      chunk ← Sys.read s.fd 1048576
    if chunk.size != 0 then
      if s.discard == 0 then
        return ({ s with received := s.received + chunk.size.toUInt64, failures := 0 }, chunk)
      -- still catching up with where the last connection stopped
      if chunk.size.toUInt64 <= s.discard then
        s := { s with discard := s.discard - chunk.size.toUInt64 }
      else
        let fresh := chunk.extract s.discard.toNat chunk.size
        return ({ s with discard := 0, received := s.received + fresh.size.toUInt64, failures := 0 }, fresh)
    else
      if !s.http || s.total == 0 || s.received >= s.total then
        return (s, chunk)
      -- the connection ended early
      Sys.close s.fd
      if s.failures >= 10 then
        break
      IO.sleep 3000
      let r ← httpOpen "GET" s.ip s.port s.path s.received 30000
      if (r.status == 206 || r.status == 200) && r.coding != "" then
        Sys.close r.fd
        let why := codingError s!"{Ip.toString s.ip}:{s.port}" s.path r.coding
        return ({ s with error := why }, ByteArray.empty)
      if r.status == 206 && r.length == s.total - s.received then
        s := { s with fd := r.fd, early := r.body, discard := 0, failures := s.failures + 1, reconnects := s.reconnects + 1 }
      else if r.status == 200 && r.length == s.total then
        s := { s with fd := r.fd, early := r.body, discard := s.received, failures := s.failures + 1, reconnects := s.reconnects + 1 }
      else
        if r.fd != 0 then
          Sys.close r.fd
        -- (no descriptor: the next read fails, and another attempt follows)
        s := { s with fd := 0xFFFFFFFF, failures := s.failures + 1 }
  return ({ s with error := s!"the connection was lost at byte {s.received} of {s.total} and could not be resumed" }, ByteArray.empty)

/-- The last component of a path. -/
def baseName (path : String) : String := Id.run do
  let b := path.toUTF8
  let mut start := 0
  for h : i in [0:b.size] do
    if b[i] == 47 then
      start := i + 1
  return String.fromUTF8! (b.extract start b.size)

/-- The name of the archive the path of a URL asks for: its last component, without the query that may follow
(`/incremental-snapshot-<base>-<slot>-<hash>.tar.zst?source=/beta` asks for the archive so named, not `beta`). -/
def archiveName (path : String) : String :=
  let b := path.toUTF8
  baseName (String.fromUTF8! (b.extract 0 (RunBlock.findAt b "?".toUTF8 0)))

/-- A count that may have gone below zero, wrapping around, as a signed number. -/
def signed (d : UInt64) : String :=
  if d >= 0x8000000000000000 then s!"-{Fmt.thousands (0 - d)}" else s!"+{Fmt.thousands d}"

def sol (lamports : UInt64) : String := Id.run do
  let mut fraction := toString (lamports % 1000000000)
  while fraction.length < 9 do
    fraction := "0" ++ fraction
  return s!"{Fmt.thousands (lamports / 1000000000)}.{fraction}"

def size (bytes : UInt64) : String :=
  if bytes >= 10737418240 then s!"{Fmt.tenths (bytes * 10 / 1073741824)} GiB"
  else if bytes >= 10485760 then s!"{Fmt.tenths (bytes * 10 / 1048576)} MiB"
  else s!"{Fmt.thousands bytes} bytes"

-- -------------------------------------------------------------------- gossip

/-- How many times `needle` occurs in `b`. -/
def occurrences (b needle : ByteArray) : UInt64 := Id.run do
  let mut n : UInt64 := 0
  let mut o := RunBlock.findAt b needle 0
  while o < b.size do
    n := n + 1
    o := RunBlock.findAt b needle (o + needle.size)
  return n

/-- The node list of a running leansol node, or empty. -/
def nodeList (nodes : String) : IO ByteArray := do
  let (ip, port) := RunBlock.parseAddr nodes
  if ip == 0 then
    return ByteArray.empty
  RunBlock.httpGet ip port "/nodes.json"

/-- A full snapshot announced in gossip: its name, by how many, and the RPC addresses of those that have one;
and the newest incremental snapshot announced on it (`<slot>-<hash>`, "" if none), by how many. -/
structure Announced where
  name : String
  count : UInt64
  sources : String
  incr : String
  incrSlot : UInt64
  incrCount : UInt64
  deriving Inhabited

/-- Whether a redirect status: Agave's RPC answers the generic name with 303; a server in front of it may use
any of the others, 308 (permanent, as 301, the method kept) among them. -/
def redirected (status : Nat) : Bool :=
  status == 303 || status == 302 || status == 301 || status == 307 || status == 308

/-- Empty when the Location value is suitable for a request target. -/
def locationError (location : String) : String := Id.run do
  if location == "" then
    return "redirect has an empty Location"
  for c in location.toUTF8 do
    if c <= 32 || c == 127 then
      return "redirect Location contains a space or control character"
  if Wire.u8 location.toUTF8 0 == 35 then
    return "redirect Location names only a fragment"
  return ""

/-- A path from the root without its `.` and `..` segments, as RFC 3986 (5.2.4) resolves them: `/a/b/../c` is
`/a/c`, `/a/./` is `/a/`, `/..` is `/`. -/
def withoutDots (path : String) : String := Id.run do
  let b := path.toUTF8
  if b.size <= 1 then
    return "/"
  -- the segments kept, each after a slash
  let mut kept : Array String := #[]
  let mut i := 1
  let mut last := false
  while !last do
    let e := RunBlock.findAt b "/".toUTF8 i
    let segment := String.fromUTF8! (b.extract i e)
    last := e >= b.size
    if segment == ".." then
      kept := kept.pop
      if last then
        kept := kept.push ""
    else if segment == "." then
      if last then
        kept := kept.push ""
    else
      kept := kept.push segment
    i := e + 1
  let mut out := ""
  for segment in kept do
    out := out ++ "/" ++ segment
  return if out == "" then "/" else out

/-- A request target from the root: its path without dot segments (`withoutDots`), its query as it is. -/
def dotless (target : String) : String :=
  let b := target.toUTF8
  let q := RunBlock.findAt b "?".toUTF8 0
  withoutDots (String.fromUTF8! (b.extract 0 q)) ++ String.fromUTF8! (b.extract q b.size)

/-- The path a redirect from `path` on the server at `ip`:`port` sends the request to, on the same server, as
RFC 3986 (5.2.2) resolves the reference `location` against it: a path from the root (as Agave's RPC sends:
`/snapshot-<slot>-<hash>.tar.zst`), a URL of the same server, a path relative to `path`, or a query alone
(`?download=1`: the same path, with that query). "" if it names another server, another scheme, or nothing. -/
def redirectPath (ip : UInt32) (port : UInt16) (path location : String) : String := Id.run do
  if locationError location != "" then
    return ""
  let raw := location.toUTF8
  let fragment := RunBlock.findAt raw "#".toUTF8 0
  let b := raw.extract 0 fragment
  -- (where its path ends: at its query, if it has one)
  let q := RunBlock.findAt b "?".toUTF8 0
  -- a scheme is named before a ":" that comes before any "/" or "?" (a path relative to another cannot have
  -- one in its first segment): http, then the server, or nothing that can be asked for here
  let colon := RunBlock.findAt b ":".toUTF8 0
  let scheme := colon < q && colon < RunBlock.findAt b "/".toUTF8 0
  let http := colon == 4 && (Wire.u8 b 0 ||| 32) == 104 && (Wire.u8 b 1 ||| 32) == 116 &&
    (Wire.u8 b 2 ||| 32) == 116 && (Wire.u8 b 3 ||| 32) == 112 && Wire.eqAt b 4 "://".toUTF8 0 3
  if scheme && !http then
    return ""
  -- a URL (or a reference that starts with the server, `//HOST:PORT/...`): the same server, or none
  let hostAt := if scheme then 7 else if Wire.eqAt b 0 "//".toUTF8 0 2 then 2 else 0
  if hostAt != 0 then
    -- (the server ends where the path starts, or the query: `http://HOST:PORT?x` asks for `/?x`)
    let serverEnd := min (RunBlock.findAt b "/".toUTF8 hostAt) q
    let (toIp, toPort) := RunBlock.parseAddr (String.fromUTF8! (b.extract hostAt serverEnd))
    if toIp != ip || toPort != port then
      return ""
    let rest := String.fromUTF8! (b.extract serverEnd b.size)
    return dotless (if serverEnd == q then "/" ++ rest else rest)
  -- the path asked for, its query aside
  let p := path.toUTF8
  let pathEnd := RunBlock.findAt p "?".toUTF8 0
  -- a query alone: that same path, with this query in place of its own
  if q == 0 then
    return (if pathEnd == 0 then "/" else String.fromUTF8! (p.extract 0 pathEnd)) ++ String.fromUTF8! b
  if Wire.u8 b 0 == 47 then
    return dotless (String.fromUTF8! b)
  -- relative to the last slash of the path asked for
  let mut dirEnd := 0
  for i in [0:pathEnd] do
    if Wire.u8 p i == 47 then
      dirEnd := i + 1
  return dotless ((if dirEnd == 0 then "/" else String.fromUTF8! (p.extract 0 dirEnd)) ++ String.fromUTF8! b)

/-- A HEAD request for `path` on the server at `ip`:`port`, its redirects on that server followed as the
download follows them (three at most): the last answer, and the path that gave it ("" if a redirect leads to
another server, or nowhere). -/
def headFollowing (ip : UInt32) (port : UInt16) (path0 : String) : IO (Response × String) := do
  let mut path := path0
  let mut r ← httpOpen "HEAD" ip port path 0 3000
  let mut hops := 0
  while redirected r.status && hops < 3 do
    if r.fd != 0 then
      Sys.close r.fd
    let to := redirectPath ip port path r.location
    if to == "" then
      return ({ r with fd := 0 }, "")
    path := to
    r ← httpOpen "HEAD" ip port path 0 3000
    hops := hops + 1
  if r.fd != 0 then
    Sys.close r.fd
  return ({ r with fd := 0 }, path)

/-- How long each source of a snapshot is read from, to find the fastest. -/
def probeMs : UInt64 := 3000

/-- What a source sent when read from for `probeMs`: its answer, the bytes of the archive, in how many
microseconds from asking. -/
structure Probe where
  status : UInt64
  bytes : UInt64
  us : UInt64
  deriving Inhabited

/-- Bytes a second. -/
def Probe.rate (p : Probe) : UInt64 := p.bytes * 1000000 / max p.us 1

/-- Asks each source (address, port, path of the archive) for the archive, all at once, each in a process
of its own, and reads what comes for `probeMs`. The server sets the pace, as on mainnet, where one sent
20 MiB/s and another serving the same snapshot three times that: the load takes the time the archive
takes to arrive. A source that does not answer in time is stopped, and is counted as having sent nothing. -/
def probe (sources : Array (UInt32 × UInt16 × String)) : IO (Array Probe) := do
  -- (for each source: its answer, the bytes, the time)
  let page ← Sys.mmapShared 4096
  let mut pids : Array UInt64 := #[]
  for h : k in [0:min sources.size 128] do
    let (ip, port, path) := sources[k]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_left _ _))
    let at_ := page + 32 * k.toUInt64
    let pid ← Sys.fork
    if pid == 0 then
      Sys.dieWithParent
      let started ← Sys.nowUs
      let r ← httpOpen "GET" ip port path 0 probeMs
      Mem.store64 at_ r.status.toUInt64
      if r.status == 200 then
        -- (each read waits half a second at most, so that the time is kept to)
        Sys.setTimeout r.fd 20 500
        let mut bytes := r.body.size.toUInt64
        repeat
          if (← Sys.nowUs) - started >= probeMs * 1000 then
            break
          let chunk ← Sys.read r.fd 1048576
          if chunk.size == 0 then
            break
          bytes := bytes + chunk.size.toUInt64
        Mem.store64 (at_ + 16) ((← Sys.nowUs) - started)
        Mem.store64 (at_ + 8) bytes
      if r.fd != 0 then
        Sys.close r.fd
      Sys.exit 0
    pids := pids.push pid
  -- each has had its time, and a second more; one still going then is stopped
  let deadline := (← Sys.monoMs) + probeMs + 1000
  -- (the processes not yet ended: those that started, until each is reaped)
  let mut running : Array UInt64 := #[]
  for pid in pids do
    if !(Sys.isErr pid) then
      running := running.push pid
  while running.size != 0 && (← Sys.monoMs) < deadline do
    let pid ← Sys.reapChild
    if pid == 0 then
      IO.sleep 20
    else
      let mut still : Array UInt64 := #[]
      for other in running do
        if other != pid then
          still := still.push other
      running := still
  for pid in running do
    Sys.kill pid 9
  for _ in running do
    let _ ← Sys.waitChild
  let mut probes : Array Probe := #[]
  for h : k in [0:pids.size] do
    let at_ := page + 32 * k.toUInt64
    let status ← Mem.load64 at_
    let bytes ← Mem.load64 (at_ + 8)
    let us ← Mem.load64 (at_ + 16)
    probes := probes.push (if Sys.isErr (pids[k]'h.upper) then ⟨0, 0, 0⟩ else ⟨status, bytes, us⟩)
  Sys.unmap page 4096
  return probes

/-- `leansol snapshot --find`: which full snapshots validators announce, with the newest incremental snapshot on
each, and who serves them. With `base`, only the full snapshot of that slot (to find an incremental for a store
loaded from it). Sources at addresses that are not public are asked only with `allowPrivate`. -/
def find (nodes : String) (base : UInt64) (allowPrivate : Bool) : IO Unit := do
  let list ← nodeList nodes
  if list.size == 0 then
    fail s!"no leansol node answers at {nodes} (start one, or name another with --nodes)"
  let tip := RunBlock.number (RunBlock.jsonField list "tipSlot" 0)
  -- every node is one line of the list
  let mut seen : Array Announced := #[]
  let mut announcing : UInt64 := 0
  let key := "\"fullSnapshot\": \"".toUTF8
  let mut o := RunBlock.findAt list key 0
  while o < list.size do
    let name := RunBlock.jsonField list "fullSnapshot" o
    -- the node's RPC address comes just before, on the same line, and its incremental snapshot just after
    let mut lineStart := o
    while lineStart > 0 && Wire.u8 list (lineStart - 1) != 10 do
      lineStart := lineStart - 1
    let lineEnd := RunBlock.findAt list "\n".toUTF8 o
    let rpcAt := RunBlock.findAt list "\"rpc\": \"".toUTF8 lineStart
    let rpc := if rpcAt < o then RunBlock.jsonField list "rpc" lineStart else ""
    let incrAt := RunBlock.findAt list "\"incrementalSnapshot\": \"".toUTF8 o
    let incrName := if incrAt < lineEnd then RunBlock.jsonField list "incrementalSnapshot" o else ""
    -- (named as its archive is: the full snapshot's slot, then its own slot and hash)
    let (incrBase, incrSlot, incrHash) := Snapshot.incrementalParts s!"incremental-snapshot-{incrName}.tar.zst"
    let (fullSlot, _) := Snapshot.nameParts s!"snapshot-{name}.tar.zst"
    let incr := if incrSlot != 0 && incrBase == fullSlot then s!"{incrSlot}-{incrHash}" else ""
    announcing := announcing + 1
    let mut found := seen.size
    for h : i in [0:seen.size] do
      if (seen[i]'h.upper).name == name then
        found := i
    if h : found < seen.size then
      let e := seen[found]'h
      let sources := if rpc == "" then e.sources else if e.sources == "" then rpc else e.sources ++ " " ++ rpc
      -- the newest incremental on it that any validator announces, and how many announce that one
      let newer := incr != "" && incrSlot > e.incrSlot
      let same := incr != "" && incr == e.incr
      let newest := if newer then incr else e.incr
      let newestSlot := if newer then incrSlot else e.incrSlot
      let newestCount := if newer then 1 else if same then e.incrCount + 1 else e.incrCount
      seen := seen.set found ⟨e.name, e.count + 1, sources, newest, newestSlot, newestCount⟩
    else
      seen := seen.push ⟨name, 1, rpc, incr, if incr == "" then 0 else incrSlot, if incr == "" then 0 else 1⟩
    o := RunBlock.findAt list key (o + key.size)
  IO.println s!"{announcing} validators announce a full snapshot in gossip: {seen.size} different ones. The chain is at slot {tip}."
  let which := if base != 0 then s!"The one of slot {base}, if" else "Those that"
  IO.println s!"{which} some validator offers over HTTP, newest first, each with the newest incremental snapshot on it:\n"
  -- newest first, among those with a source (of two hashes announced for one slot, each is listed: which of
  -- them is the chain's is not for gossip to say), until six are listed that a source serves: one that no source
  -- may be asked for, or none of those asked serves, does not take the place of an older one that is served.
  -- (No more sources are asked in all than six snapshots of twelve each were: each may take 3 s to give up on.)
  let mut shown := 0
  let mut listed : Array Nat := #[]
  let mut askedAll : UInt64 := 0
  while shown < 6 && askedAll < 72 do
    let mut best := seen.size
    let mut bestSlot : UInt64 := 0
    let mut e : Announced := ⟨"", 0, "", "", 0, 0⟩
    for h : i in [0:seen.size] do
      let entry := seen[i]'h.upper
      let (slot, _) := Snapshot.nameParts s!"snapshot-{entry.name}.tar.zst"
      let mut taken := false
      for j in listed do
        if j == i then
          taken := true
      let preferred := best == seen.size || slot > bestSlot || (slot == bestSlot && entry.count > e.count)
      if entry.sources != "" && !taken && preferred && (base == 0 || slot == base) then
        best := i
        bestSlot := slot
        e := entry
    if best >= seen.size then
      break
    listed := listed.push best
    let (_, hash) := Snapshot.nameParts s!"snapshot-{e.name}.tar.zst"
    IO.println s!"slot {bestSlot} ({Fmt.slotsAgo tip bestSlot}) · hash {hash} · announced by {e.count} validators"
    if e.incrSlot != 0 then
      let (_, incrHash) := Snapshot.nameParts s!"snapshot-{e.incr}.tar.zst"
      IO.println s!"  incremental on it: slot {e.incrSlot} ({Fmt.slotsAgo tip e.incrSlot}) · hash {incrHash} · announced by {e.incrCount} validators"
    else
      IO.println "  incremental on it: none announced"
    -- ask a few of its sources what they would send (the headers only)
    let mut asked := 0
    let mut serving := 0
    let mut silent : UInt64 := 0
    let mut hidden : UInt64 := 0
    -- what is said of each source, in the order asked, and whether it serves the snapshot; and of those
    -- that do, where, and what is said of them
    let mut notes : Array (Bool × String) := #[]
    let mut servers : Array (UInt32 × UInt16 × String) := #[]
    let mut servingNotes : Array String := #[]
    -- the incrementals on it that those serve: slot, archive, URL, size
    let mut incrementals : Array (UInt64 × String × String × UInt64) := #[]
    for source in RunProgram.split e.sources 32 do
      let (ip, port) := RunBlock.parseAddr source
      let mut note := ""
      let mut serves := false
      if ip != 0 && !(Ip.isPublic ip) && !allowPrivate then
        hidden := hidden + 1
      if ip != 0 && (Ip.isPublic ip || allowPrivate) && asked < 12 && serving < 4 then
        asked := asked + 1
        let r ← httpOpen "HEAD" ip port "/snapshot.tar.bz2" 0 3000
        if r.fd != 0 then
          Sys.close r.fd
        if redirected r.status then
          -- (where it sends the request, on the same server: asked for as such, its own redirects followed as
          -- the download follows them, and shown as the path that answers; the archive is named by the path,
          -- a query after it aside: `archiveName`)
          let to := redirectPath ip port "/snapshot.tar.bz2" r.location
          if to != "" && archiveName to == s!"snapshot-{e.name}.tar.zst" then
            let (file, fileAt) ← headFollowing ip port to
            if file.status == 200 && archiveName fileAt == archiveName to then
              serving := serving + 1
              serves := true
              servers := servers.push (ip, port, fileAt)
              note := s!"serves it, {size file.length}:\n      leansol snapshot --url http://{source}{fileAt}"
              -- and the newest incremental it has on it (Agave's RPC: on its newest full snapshot, this one)
              let ri ← httpOpen "HEAD" ip port "/incremental-snapshot.tar.bz2" 0 3000
              if ri.fd != 0 then
                Sys.close ri.fd
              let incrTo := redirectPath ip port "/incremental-snapshot.tar.bz2" ri.location
              let incrName := archiveName incrTo
              let (incrBase, incrSlot, _) := Snapshot.incrementalParts incrName
              if redirected ri.status && incrBase == bestSlot && incrSlot != 0 then
                let (fi, incrAt) ← headFollowing ip port incrTo
                if fi.status == 200 && archiveName incrAt == incrName then
                  -- (its URL is listed below with the others', the newest first)
                  note := note ++ s!"\n    and the incremental of slot {incrSlot} on it ({Fmt.slotsAgo tip incrSlot}), {size fi.length}"
                  incrementals := incrementals.push (incrSlot, incrName, s!"http://{source}{incrAt}", fi.length)
                else if fi.status == 200 then
                  note := note ++ s!"\n    (its incremental {incrName}: now serves another ({archiveName incrAt}))"
                else
                  note := note ++ s!"\n    (its incremental {incrName}: answers {fi.status})"
              else
                let why := locationError ri.location
                let redirect := if why == "" then archiveName ri.location else why
                note := note ++ s!"\n    (no incremental on it: {if ri.status == 0 then "no answer" else if redirected ri.status then redirect else s!"answers {ri.status}"})"
            else if file.status == 200 then
              note := s!"now serves another ({archiveName fileAt})"
            else
              note := s!"answers {file.status}"
          else
            let why := locationError r.location
            note := if why != "" then why else if to == "" then s!"redirects to another server ({r.location})" else s!"now serves another ({archiveName to})"
        else if r.status != 0 then
          note := s!"answers {r.status}"
        else
          silent := silent + 1
      if note != "" then
        notes := notes.push (serves, s!"    {source} {note}")
        if serves then
          servingNotes := servingNotes.push s!"    {source} {note}"
    askedAll := askedAll + asked.toUInt64
    if serving != 0 then
      shown := shown + 1
    -- Of two or more that serve it, the fastest first: the load takes the first. (Not with --base: that is
    -- asked while a full snapshot loads, whose download a probe would slow, for an incremental snapshot.)
    let mut fastest : Array String := #[]
    if base == 0 && servers.size > 1 then
      let probes ← probe servers
      -- each that serves it: where, what is said of it, what it sent
      let mut offers : Array (String × String × Probe) := #[]
      let mut k := 0
      for server in servers do
        let (ip, port, _) := server
        let sent : Probe := if h : k < probes.size then probes[k] else ⟨0, 0, 0⟩
        let line := if h : k < servingNotes.size then servingNotes[k] else ""
        offers := offers.push (s!"{Ip.toString ip}:{port}", line, sent)
        k := k + 1
      -- the fastest first (of equal speeds, and of those that sent nothing, the one asked first)
      let mut rest := offers
      IO.println s!"    read from each that serves it for {probeMs / 1000} s, all at once, the fastest first:"
      for _ in [0:offers.size] do
        let mut fastestAt := 0
        let mut fastestRate : UInt64 := 0
        let mut i := 0
        for offer in rest do
          let (_, _, sent) := offer
          if i == 0 || sent.rate > fastestRate then
            fastestAt := i
            fastestRate := sent.rate
          i := i + 1
        let mut others : Array (String × String × Probe) := #[]
        i := 0
        for offer in rest do
          if i == fastestAt then
            let (at_, line, p) := offer
            let what := if p.bytes != 0 then s!"{size p.bytes} in {Fmt.tenths (p.us / 100000)} s, {size p.rate}/s"
              else if p.status == 0 then s!"no answer in {probeMs / 1000} s"
              else if p.status != 200 then s!"answers {p.status}"
              else s!"sent nothing in {probeMs / 1000} s"
            IO.println s!"      {at_} {what}"
            fastest := fastest.push line
          else
            others := others.push offer
          i := i + 1
        rest := others
    -- (the n-th line of one that serves it is that of the n-th fastest, when they were read from)
    let mut n := 0
    for entry in notes do
      let (serves, line) := entry
      if serves then
        IO.println (if h : n < fastest.size then fastest[n] else line)
        n := n + 1
      else
        IO.println line
    if silent != 0 then
      IO.println s!"    ({silent} more advertise an RPC port that does not answer from here)"
    if hidden != 0 then
      IO.println s!"    ({hidden} advertise an RPC port at an address that is not public, not asked: --private asks those too)"
    -- The incrementals they serve on it, the newest first, each with every source that serves it, in the order
    -- asked: the load (and the copy kept while a full snapshot loads, deploy/ec2/step2-follow.sh) takes the
    -- first that works. In the order the sources were asked, an older one could hide a newer one for good.
    if incrementals.size != 0 then
      IO.println "    incremental snapshots on it that these serve, the newest first, each from every source that serves it:"
    let mut rest := incrementals
    while rest.size != 0 do
      -- the newest left (of two equally new, the one asked first)
      let mut newest : UInt64 := 0
      let mut newestName := ""
      for offer in rest do
        let (slot, name, _, _) := offer
        if newestName == "" || slot > newest then
          newest := slot
          newestName := name
      let mut others : Array (UInt64 × String × String × UInt64) := #[]
      let mut first := true
      for offer in rest do
        let (slot, name, url, bytes) := offer
        if name == newestName then
          if first then
            let (_, _, hash) := Snapshot.incrementalParts name
            IO.println s!"    slot {slot} ({Fmt.slotsAgo tip slot}) · hash {hash} · {size bytes}:"
            first := false
          IO.println s!"      leansol snapshot --incremental-url {url}"
        else
          others := others.push offer
      rest := others
  if listed.size == 0 then
    let what := if base != 0 then s!"the full snapshot of slot {base}" else "a full snapshot"
    IO.println s!"  (none: no validator announcing {what} advertises an RPC port{if allowPrivate then "" else " at a public address"})"

-- ------------------------------------------------------------------- workers

/-- Where the data of an account `Snapshot.stored` has read ends (worked out in 64 bits: it is within
the buffer it was read from). -/
def dataEnd (a : Snapshot.Stored) : Nat := (a.data.toUInt64 + a.dataLen.toUInt64).toNat

-- What each worker reports, in its own 4096 bytes of a shared page:
--   +0 accounts received   +8 distinct addresses   +16 holding lamports   +24 older versions replaced
--   +32 older versions that arrived late   +40 lamports   +48 bytes of data   +56 bytes in the log
--   +64 failed   +72 finished   +80 closed accounts (their newest version holds nothing)
--   +2048 the lattice hash of its accounts

/-- Where an update writes a shard's new index, until the update is known to be good. -/
def newIndex (dir : String) (id : Nat) : String :=
  s!"{dir}/index-{if id < 10 then "0" else ""}{id}.new"

/-- Files the accounts sent down `fd` into shard `id`, keeping the newest version of each and the lattice hash of what it keeps.
With `update`, the shard is one a snapshot filled, and these accounts are an incremental snapshot's on top of it. -/
def worker (dir : String) (id : Nat) (seed fd page : UInt64) (update : Bool) : IO Unit := do
  -- (updating, the shard has its accounts already, and what is reported is what changed: the counts below
  -- wrap around below zero, and come right when added to what the store held)
  let mut shard ← if update then Accounts.Shard.openUpdate dir id seed else Accounts.Shard.create dir id seed
  -- the end of the shard's log, not yet written to disk
  let mut pending := ByteArray.emptyWithCapacity 4300000
  let mut sum := LtHash.zero
  let mut rest := ByteArray.empty
  let mut received : UInt64 := 0
  let mut live : UInt64 := 0
  let mut closed : UInt64 := 0
  let mut replaced : UInt64 := 0
  let mut late : UInt64 := 0
  let mut lamports : UInt64 := 0
  let mut dataBytes : UInt64 := 0
  repeat
    let chunk ← Sys.read fd 1048576
    if chunk.size == 0 then
      break
    let buf := if rest.size == 0 then chunk else rest ++ chunk
    let mut o := 0
    while o < buf.size do
      -- each account arrives as the slot of its file, then the record as the file had it
      let a := Snapshot.stored buf (o + 8) buf.size
      if !a.ok then
        break
      let slot := Wire.u64 buf o
      received := received + 1
      let (entry, loc) ← shard.locate pending buf a.pubkey
      if entry == 0 then
        Mem.store64 (page + 64) 1
        Sys.exit 1
      let mut keep := true
      if loc != Accounts.none_ then
        let old ← shard.recordAt pending loc
        let oldData := Accounts.recData old
        if old.size < Accounts.headerSize || oldData.size != Accounts.recDataLen old then
          Mem.store64 (page + 64) 1
          Sys.exit 1
        if slot >= Accounts.recSlot old then
          -- a newer version: what the old one contributed is taken back
          replaced := replaced + 1
          let had := Accounts.recLamports old
          if had != 0 then
            live := live - 1
            lamports := lamports - had
            dataBytes := dataBytes - (Accounts.recDataLen old).toUInt64
            sum := LtHash.mixAccount sum had oldData (Accounts.recExecutable old) (old.extract 32 64) (old.extract 0 32) true
          else
            closed := closed - 1
        else
          late := late + 1
          keep := false
      if keep then
        let r := Accounts.record buf a.pubkey a.owner a.lamports a.rentEpoch slot a.executable a.data a.dataLen
        shard ← shard.point entry (loc == Accounts.none_) (Accounts.Shard.keyOf r 0) (shard.flushed + pending.size.toUInt64)
        pending := pending ++ r
        if pending.size >= 4194304 then
          shard ← shard.flush pending
          pending := ByteArray.emptyWithCapacity 4300000
        if a.lamports != 0 then
          live := live + 1
          lamports := lamports + a.lamports
          dataBytes := dataBytes + a.dataLen.toUInt64
          sum := LtHash.mixStored sum buf a.lamports a.data a.dataLen a.executable a.owner a.pubkey false
        else
          closed := closed + 1
      o := dataEnd a
    rest := buf.extract o buf.size
    Mem.store64 page received
    Mem.store64 (page + 8) shard.used.toUInt64
    Mem.store64 (page + 16) live
    Mem.store64 (page + 56) (shard.flushed + pending.size.toUInt64)
    if shard.failed then
      Mem.store64 (page + 64) 1
  shard ← shard.closeTo pending (if update then newIndex dir id else Accounts.Shard.path dir "index" id)
  Mem.store64 page received
  Mem.store64 (page + 8) shard.used.toUInt64
  Mem.store64 (page + 16) live
  Mem.store64 (page + 24) replaced
  Mem.store64 (page + 32) late
  Mem.store64 (page + 40) lamports
  Mem.store64 (page + 48) dataBytes
  Mem.store64 (page + 56) shard.flushed
  Mem.store64 (page + 80) closed
  for h : i in [0:min 256 sum.size] do
    have : i < min 256 sum.size := h.upper
    Mem.store64 (page + 2048 + 8 * i.toUInt64) (sum[i]'(by omega))
  if shard.failed || rest.size != 0 then
    Mem.store64 (page + 64) 1
  Mem.store64 (page + 72) 1

/-- The data of account `key` in the store a load leaves (an update's new index while it is not yet in place),
or empty if the store holds no such account with lamports. -/
def storedData (dir : String) (shards : Nat) (seed : UInt64) (update : Bool) (key : ByteArray) : IO ByteArray := do
  let id := Accounts.shardOf key 0 shards
  let shard ← Accounts.Shard.openReadFrom dir id seed (if update then newIndex dir id else Accounts.Shard.path dir "index" id)
  if shard.failed then
    shard.release
    return ByteArray.empty
  let (entry, loc) ← shard.locate ByteArray.empty key 0
  let mut data := ByteArray.empty
  if entry != 0 && loc != Accounts.none_ then
    let r ← shard.recordAt ByteArray.empty loc
    let d := Accounts.recData r
    if r.size >= Accounts.headerSize && d.size == Accounts.recDataLen r && Accounts.recLamports r != 0 then
      data := d
  shard.release
  return data

/-- What is wrong with the manifest beyond its accounts ("" if nothing), once the accounts are known to be the
ones its lattice hash describes (`SnapshotCheck`): the bank hash from its parts, the blockhash queue on its own
and against the RecentBlockhashes sysvar, the status cache against the SlotHistory sysvar, the epoch stakes.
The sysvars are read from the store as the load leaves it. -/
def manifestWrong (dir : String) (shards : Nat) (seed : UInt64) (update : Bool) (m : Snapshot.Manifest) : IO String := do
  let bank := SnapshotCheck.checkBankHash m
  if bank != "" then
    return bank
  IO.println s!"bank hash    {Base58.encode m.hash} = the one the manifest's parent hash, signature count, last blockhash and lattice hash give"
  let queue := SnapshotCheck.checkQueue m
  if queue != "" then
    return queue
  let recentData ← storedData dir shards seed update (Base58.decode "SysvarRecentB1ockHashes11111111111111111111")
  let recent := SnapshotCheck.checkRecent m recentData
  if recent != "" then
    return recent
  let n := SnapshotCheck.entries m
  IO.println s!"blockhashes  {n} in the queue, the newest the last blockhash; the newest {min n 150} = the RecentBlockhashes sysvar's"
  let (why, file) ← Sys.readFileOrWhy s!"{dir}/status_cache.{if update then "new" else "bin"}" 0x10000000
  if why != 0 then
    return "the archive's status cache cannot be read back"
  let history ← storedData dir shards seed update (Base58.decode "SysvarS1otHistory11111111111111111111111111")
  let status := SnapshotCheck.checkStatusCache m file history
  if status != "" then
    return status
  IO.println s!"status cache {(StatusCache.slotsIn file).size} rooted slots = the newest the SlotHistory sysvar has"
  let stakes := SnapshotCheck.checkEpochStakes m
  if stakes != "" then
    return stakes
  IO.println s!"epoch stakes for epochs {m.epoch} to {SnapshotCheck.leaderScheduleEpoch m}, as the bank needs"
  return ""

/-- An update that fails puts the store back: each log cut back to its old length (the old index points into no
more of it), the new files dropped, and state.json as it was. A regular log already at its old length needs
no write access. If a log needs cutting back and cannot be restored, state.json is not written back, and the store is no store. Exits with
status 2 when the store is not back as it was, so that whoever ran the update knows the directory holds no store. -/
def putBack (dir : String) (logLengths : Array UInt64) (existing : ByteArray) : IO Unit := do
  let mut lost := ""
  for h : id in [0:logLengths.size] do
    let path := Accounts.Shard.path dir "accounts" id
    let original := logLengths[id]'h.upper
    if !(← Sys.regularFileOfSize path original) then
      let fd ← Sys.openFile path 2
      let mut restored := false
      if !(Sys.isErr fd) then
        restored ← Sys.cutTo fd original
        -- (on the disk before state.json is put back, as a load's files are)
        if restored then
          restored ← Sys.sync fd
        Sys.close fd
      if !restored then
        lost := if lost == "" then toString id else s!"{lost}, {id}"
    Sys.unlink (newIndex dir id)
  Sys.unlink s!"{dir}/manifest.new"
  Sys.unlink s!"{dir}/status_cache.new"
  if lost != "" then
    IO.println s!"store        {dir}: cannot cut the log of shard {lost} back: load the full snapshot again"
    Sys.exit 2
  else if (← Sys.syncDir dir) && (← Sys.writeFileDurable s!"{dir}/state.json" dir existing) then
    IO.println s!"store        {dir} is back as it was"
  else
    IO.println s!"store        {dir}: cannot write state.json back: load the full snapshot again"
    Sys.exit 2

/-- Removes the directory `path` if it is empty. -/
def removeDir (path : String) : IO Unit := do
  let cpath := path.toUTF8.push 0
  let _ ← Sys.syscall 84 (Unsafe.addr cpath + 24) 0 0 0 0 0
  pure ()

/-- The directory that holds directory `dir` (`.` for a name alone). -/
def above (dir : String) : String := Id.run do
  let b := dir.toUTF8
  -- (a slash at the end names the same directory)
  let mut n := b.size
  while n > 1 && Wire.u8 b (n - 1) == 47 do
    n := n - 1
  let mut cut := n
  for i in [0:n] do
    if Wire.u8 b i == 47 then
      cut := i
  return if cut == n then "." else if cut == 0 then "/" else String.fromUTF8! (b.extract 0 cut)

/-- Where a full load over a store puts the snapshot, beside the store, until it is known to be good. -/
def beside (dir : String) : String := s!"{dir}/replacing"

/-- Removes what a full load beside a store wrote there (`beside`), and the directory. -/
def discard (load : String) : IO Unit := do
  for id in [0:64] do
    Sys.unlink (Accounts.Shard.path load "accounts" id)
    Sys.unlink (Accounts.Shard.path load "index" id)
  Sys.unlink s!"{load}/manifest.bin"
  Sys.unlink s!"{load}/status_cache.bin"
  removeDir load

/-- Holds the store in `dir` until the process and its children have ended. Competing imports must not
change files while another reads or rolls them back. A missing directory has no store to lock; the caller
handles it. Any other open failure must stop the load before it touches the store. -/
def holdStore (dir : String) : IO Unit := do
  -- (O_RDONLY | O_DIRECTORY)
  let fd ← Sys.openFile dir 0x10000
  if Sys.isErr fd then
    let why := Sys.errno fd
    if why != 2 then
      fail s!"cannot open {dir} to lock the store (errno {why})"
    return
  -- flock(fd, LOCK_EX | LOCK_NB); the descriptor stays open, as long as the process
  if Sys.isErr (← Sys.syscall 73 fd 6 0 0 0 0) then
    fail s!"another leansol snapshot is loading or updating the store in {dir}: wait for it to end"

/-- Says what went wrong and stops; an update (`updating`) puts the store back first, and a full load beside a
store (in `load`, not `dir`) removes what it wrote, leaving the store as it was. -/
def failLoad (updating : Bool) (dir load : String) (logLengths : Array UInt64) (existing : ByteArray) (message : String) : IO Unit := do
  IO.println message
  if updating then
    putBack dir logLengths existing
  else if load != dir then
    discard load
    IO.println s!"store        {dir} is as it was"
  Sys.exit 1

-- ------------------------------------------------------------------ unpacker

-- What the unpacker reports, in the 4096 bytes of the shared page after the workers':
--   +0 bytes of the archive read   +8 bytes unpacked   +16 reconnections   +24 finished
--   +32 why it stopped early: 0 = it did not, 1 = the archive is not valid Zstandard, 2 = the source failed
--   +40 the length of the reason   +64 the reason, up to 4000 bytes
--   +4072 Zstandard frames decoded   +4080 the most output of one of them

/-- Writes `text` (up to 4000 bytes of it) at `at_`, its length at `at_ - 24`. -/
def putReason (at_ : UInt64) (text : String) : IO Unit := do
  let b := text.toUTF8
  let n := min b.size 4000
  for h : i in [0:n] do
    have : i < b.size := Nat.lt_of_lt_of_le h.upper (Nat.min_le_left _ _)
    Mem.store8 (at_ + i.toUInt64) b[i].toUInt64
  Mem.store64 (at_ - 24) n.toUInt64

def getReason (at_ : UInt64) : IO String := do
  let n ← Mem.load64 (at_ - 24)
  let mut b := ByteArray.emptyWithCapacity 4000
  for i in [0:(min n 4000).toNat] do
    b := b.push (← Mem.load8 (at_ + i.toUInt64)).toUInt8
  return String.fromUTF8! b

/-- Says on `page` how far the unpacker is. -/
def unpackerSays (page received unpacked reconnects frames largest : UInt64) : IO Unit := do
  Mem.store64 page received
  Mem.store64 (page + 8) unpacked
  Mem.store64 (page + 16) reconnects
  Mem.store64 (page + 4072) frames
  Mem.store64 (page + 4080) largest

/-- `unpack` with the archive's frames decoded in `decoders` processes at once (`SnapshotFrames`): the same
output, the same reports on `page`. -/
def unpackApart (s0 : Source) (out page : UInt64) (decoders limit : Nat) (fresh : Zstd.Decoder) : IO Unit := do
  let mut src := s0
  let mut f ← SnapshotFrames.Frames.start decoders out limit #[src.fd] fresh
  while f.ok do
    let (nextSrc, chunk) ← src.next
    src := nextSrc
    if chunk.size == 0 then
      break
    f ← f.feed chunk
    unpackerSays page src.received f.written src.reconnects f.allFrames f.mostOfOne
  -- (after a failure the decoders only stop: their pipes close)
  f ← f.finish
  unpackerSays page src.received f.written src.reconnects f.allFrames f.mostOfOne
  if f.error != "" then
    putReason (page + 64) f.error
    Mem.store64 (page + 32) 1
  else if f.failed != "" then
    putReason (page + 64) f.failed
    Mem.store64 (page + 32) 2
  else if src.error != "" then
    putReason (page + 64) src.error
    Mem.store64 (page + 32) 2
  Mem.store64 (page + 24) 1

/-- Reads the archive and undoes its Zstandard, writing what comes out to `out`: the slowest part of a
load, so it has a process of its own, beside the one that walks the tar and hands accounts out. Stops
when the archive ends, when it is not valid (saying why on `page`), or when nobody reads `out` any more.
`fresh`: the decoder to start with (`Zstd.Decoder.create`, or `createNative`). -/
def unpack (s0 : Source) (out page : UInt64) (fresh : Zstd.Decoder) : IO Unit := do
  let mut src := s0
  let mut d := fresh
  repeat
    let (nextSrc, chunk) ← src.next
    src := nextSrc
    if chunk.size == 0 then
      break
    let (nextD, bytes) := d.feed chunk
    d := nextD
    if d.error != "" then
      -- (as the load in one process does, nothing of the piece that was not valid is passed on)
      putReason (page + 64) d.error
      Mem.store64 (page + 32) 1
      break
    Mem.store64 page src.received
    Mem.store64 (page + 8) d.total.toUInt64
    Mem.store64 (page + 16) src.reconnects
    Mem.store64 (page + 4072) d.frames
    Mem.store64 (page + 4080) d.largest
    if bytes.size != 0 then
      if !(← Sys.writeFully out bytes) then
        break
  Mem.store64 page src.received
  Mem.store64 (page + 8) d.total.toUInt64
  Mem.store64 (page + 16) src.reconnects
  Mem.store64 (page + 4072) d.frames
  Mem.store64 (page + 4080) d.largest
  if d.error == "" && src.error != "" then
    putReason (page + 64) src.error
    Mem.store64 (page + 32) 2
  Mem.store64 (page + 24) 1

-- -------------------------------------------------------------------- report

def printManifest (m : Snapshot.Manifest) : IO Unit := do
  IO.println s!"slot         {m.slot} · block height {Fmt.thousands m.blockHeight} · epoch {m.epoch}"
  IO.println s!"bank hash    {Base58.encode m.hash}"
  IO.println s!"blockhash    {Base58.encode m.blockhash} ({m.blockhashes} recent ones kept)"
  IO.println s!"supply       {sol m.capitalization} SOL"
  IO.println s!"account data {size m.accountsDataLen}"
  let mut epochs := ""
  let mut voters := 0
  let mut staked : UInt64 := 0
  for e in m.epochStakes do
    epochs := if epochs == "" then toString e.epoch else s!"{epochs}, {e.epoch}"
    if e.epoch == m.epoch then
      voters := e.voters.size
      staked := e.total
  IO.println s!"stakes       {Fmt.thousands m.voteAccounts.toUInt64} vote accounts, {Fmt.thousands m.delegations.toUInt64} delegations · recorded for epochs {epochs}"
  if voters != 0 then
    IO.println s!"             this epoch: {Fmt.thousands voters.toUInt64} validators with stake, {sol staked} SOL in all"

/-- Writes one line over the last when the output is a terminal, a new line otherwise. -/
def progress (tty : Bool) (line : String) : IO Unit := do
  if tty then
    let _ ← Sys.write 2 s!"\r{line}   ".toUTF8
  else
    IO.eprintln line

-- ---------------------------------------------------------------------- main

/-- The largest a file of the archive other than an account file can be. -/
def smallFile : Nat := 0x100000000

def main : IO Unit := do
  let args ← RunProgram.args
  let mut file := ""
  let mut from_ := ""
  let mut url := ""
  let mut dir := "accounts"
  let mut workers := 16
  let mut expect := ""
  let mut replace := false
  let mut peek := false
  let mut oneProcess := false
  let mut decoders := 0
  let mut frameLimit := 67108864
  let mut zstd := "lean"
  let mut nodes := "127.0.0.1:9184"
  let mut finding := false
  let mut findBase : UInt64 := 0
  let mut allowPrivate := false
  let mut incrFile := ""
  let mut incrUrl := ""
  let mut i := 2
  while i < args.size do
    let a := RunProgram.part args i
    if a == "--replace" then
      replace := true
      i := i + 1
    else if a == "--peek" then
      peek := true
      i := i + 1
    else if a == "--find" then
      finding := true
      i := i + 1
    else if a == "--private" then
      allowPrivate := true
      i := i + 1
    else if a == "--one-process" then
      oneProcess := true
      i := i + 1
    else if a == "--help" || a == "-h" then
      IO.print usage
      return
    else if i + 1 >= args.size then
      fail s!"{a} needs a value\n{usage}"
      return
    else
      let v := RunProgram.part args (i + 1)
      if a == "--file" then
        file := v
      else if a == "--from" then
        from_ := v
      else if a == "--url" then
        url := v
      else if a == "--incremental-file" then
        incrFile := v
      else if a == "--incremental-url" then
        incrUrl := v
      else if a == "--accounts" then
        dir := v
      else if a == "--expect" then
        expect := v
      else if a == "--nodes" then
        nodes := v
      else if a == "--base" then
        match RunProgram.number v with
        | some slot =>
          if slot == 0 then
            fail s!"--base needs a positive slot, got '{v}'"
          findBase := slot
        | none => fail s!"--base needs a decimal slot, got '{v}'"
      else if a == "--workers" then
        workers := (RunBlock.number v).toNat
      else if a == "--decoders" then
        decoders := (RunBlock.number v).toNat
        if decoders < 2 || decoders > 64 then
          fail "--decoders must be between 2 and 64"
      else if a == "--frame-limit" then
        frameLimit := (RunBlock.number v).toNat
        if frameLimit == 0 then
          fail "--frame-limit must be a positive number of bytes"
      else if a == "--zstd" then
        zstd := v
        if zstd != "lean" && zstd != "libzstd" then
          fail s!"--zstd is lean or libzstd, not '{v}'"
      else
        fail s!"unknown option {a}\n{usage}"
      i := i + 2
  if finding then
    find nodes findBase allowPrivate
    return
  let incremental := incrFile != "" || incrUrl != ""
  if (if file == "" then 0 else 1) + (if from_ == "" then 0 else 1) + (if url == "" then 0 else 1) +
      (if incrFile == "" then 0 else 1) + (if incrUrl == "" then 0 else 1) != 1 then
    fail s!"give one of --file, --from, --url, --incremental-file and --incremental-url\n{usage}"
  if incremental then
    file := incrFile
    url := incrUrl
  -- what a validator answers with the name of its newest (Agave's `rpc_service`)
  let generic := if incremental then "/incremental-snapshot.tar.bz2" else "/snapshot.tar.bz2"
  if workers == 0 || workers > 64 then
    fail "--workers must be between 1 and 64"
    return
  if decoders != 0 && oneProcess then
    fail "--decoders runs in the process that unpacks the archive, which --one-process does without"
  -- (libzstd's decoder where it can be run; under the official toolchain, the one in Lean either way)
  let fresh := if zstd == "libzstd" then Zstd.Decoder.createNative else Zstd.Decoder.create
  -- ---- open the source
  let mut src : Source := ⟨false, 0, 0, 0, "", 0, 0, ByteArray.empty, 0, 0, 0, ""⟩
  let mut name := ""
  if file != "" then
    let fd ← Sys.openFile file 0
    if Sys.isErr fd then
      fail s!"cannot open {file}"
    src := { src with fd := fd, total := ← Sys.fileSize fd }
    name := baseName file
  else
    let mut hostPort := from_
    let mut path := generic
    if url != "" then
      let u := url.toUTF8
      if u.size < 8 || !(Wire.eqAt u 0 "http://".toUTF8 0 7) then
        fail "--url must start with http://"
      let slash := RunBlock.findAt u "/".toUTF8 7
      hostPort := String.fromUTF8! (u.extract 7 slash)
      -- (a fragment, #..., is the client's alone: it is not part of what is asked of the server)
      let fragment := RunBlock.findAt u "#".toUTF8 slash
      path := if slash == u.size then generic else String.fromUTF8! (u.extract slash fragment)
    let (ip, port) := RunBlock.parseAddr hostPort
    if ip == 0 || port == 0 then
      fail s!"'{hostPort}' is not an address and port (a numeric address is needed)"
    let mut r ← httpOpen "GET" ip port path 0 30000
    -- a validator answers the generic name with the name of its newest snapshot
    let mut hops := 0
    while redirected r.status && hops < 3 do
      Sys.close r.fd
      -- (a path from the root, as Agave's RPC sends; one relative to the path asked for; or a URL of this server)
      let to := redirectPath ip port path r.location
      if to == "" then
        let why := locationError r.location
        if why != "" then
          fail s!"{hostPort}: {why}"
        fail s!"{hostPort} redirects to another host ({r.location}); pass that with --url if it is wanted"
      path := to
      r ← httpOpen "GET" ip port path 0 30000
      hops := hops + 1
    if r.status != 200 then
      fail (if r.status == 0 then s!"{hostPort} does not answer" else s!"{hostPort} answers {r.status} for {path}")
    -- (Agave's RPC sends the archive as it is, its length said; the bytes of one sent in chunks, or otherwise
    -- encoded, are not the archive's, and would reach Zstandard with the chunks' lengths among them)
    if r.coding != "" then
      fail (codingError hostPort path r.coding)
    src := { src with http := true, fd := r.fd, ip := ip, port := port, path := path, total := r.length, early := r.body }
    name := archiveName path
  let (fullNamedSlot, fullNamedHash) := Snapshot.nameParts name
  let (namedBase, incrNamedSlot, incrNamedHash) := Snapshot.incrementalParts name
  let namedSlot := if incremental then incrNamedSlot else fullNamedSlot
  let namedHash := if incremental then incrNamedHash else fullNamedHash
  if !incremental && incrNamedSlot != 0 then
    fail s!"{name} is an incremental snapshot: apply it to the store of its full snapshot with --incremental-file or --incremental-url"
  if incremental && namedSlot == 0 then
    -- (the archive does not say what it is built on: its name does)
    fail s!"{name} is not named as an incremental snapshot is (incremental-snapshot-<base>-<slot>-<hash>.tar.zst)"
  if expect == "" then
    expect := namedHash
  -- what gossip says about this snapshot, if a node of ours is listening
  let mut announced := ""
  if namedSlot != 0 && !incremental then
    let list ← nodeList nodes
    if list.size != 0 then
      let same := occurrences list s!"\"fullSnapshot\": \"{namedSlot}-{expect}\"".toUTF8
      let slotOnly := occurrences list s!"\"fullSnapshot\": \"{namedSlot}-".toUTF8
      announced := if slotOnly == 0 then s!"no validator in gossip announces a full snapshot at slot {namedSlot} (node at {nodes})"
        else if same == slotOnly then s!"{same} validators in gossip announce this snapshot, slot and hash; none announces another for the slot"
        else s!"{same} validators in gossip announce this snapshot; {slotOnly - same} ANNOUNCE ANOTHER HASH FOR THE SAME SLOT"
  if namedSlot != 0 && incremental then
    let list ← nodeList nodes
    if list.size != 0 then
      -- (a validator announces only its newest incremental: one that has made a newer one no longer counts)
      let same := occurrences list s!"\"incrementalSnapshot\": \"{namedBase}-{namedSlot}-{expect}\"".toUTF8
      let slotOnly := occurrences list s!"\"incrementalSnapshot\": \"{namedBase}-{namedSlot}-".toUTF8
      announced := if slotOnly == 0 then s!"no validator in gossip announces this incremental snapshot as its newest (node at {nodes})"
        else if same == slotOnly then s!"{same} validators in gossip announce this incremental snapshot as their newest, slot and hash"
        else s!"{same} validators in gossip announce this incremental snapshot; {slotOnly - same} ANNOUNCE ANOTHER HASH FOR THE SAME SLOTS"
  IO.println s!"snapshot     {name}{if src.total != 0 then s!" · {size src.total}" else ""}{if src.http then s!" · from {Ip.toString src.ip}:{src.port}" else ""}"
  if announced != "" then
    IO.println s!"announced    {announced}"
  -- ---- the store and the processes that fill it
  if !peek then
    if !incremental then
      Sys.mkdir dir
    holdStore dir
  -- (a state.json that is there, empty or unreadable, is a store's all the same: only its absence, ENOENT, says
  -- there is none)
  let (markerWhy, existing) ← if peek then pure ((2 : UInt64), ByteArray.empty) else Sys.readFileOrWhy s!"{dir}/state.json" 65536
  let mut seedBytes ← IO.getRandomBytes 8
  -- updating: what the store holds, to which the changes are added
  let mut fullSlot : UInt64 := 0
  let mut storeSlot : UInt64 := 0
  let mut sum0 := LtHash.zero
  let mut live0 : UInt64 := 0
  let mut lamports0 : UInt64 := 0
  let mut data0 : UInt64 := 0
  -- and each shard's log as it was, to go back to
  let mut logLengths : Array UInt64 := #[]
  -- where the accounts go: into the store, or, a full load over a store, beside it until they are known to be
  -- good (a load that does not check out leaves the store as it was)
  let mut load := dir
  if !peek && !incremental then
    if markerWhy != 2 && !replace then
      let what := if existing.size != 0 then s!"slot {RunBlock.jsonField existing "slot" 0}" else "its state.json is empty or cannot be read"
      fail s!"{dir} already holds a store ({what}); pass --replace to overwrite it"
    -- a run that saved its state there would go on from it over the new store: as for an update, it is moved
    -- aside first
    let (bankWhy, _) ← Sys.sizeOrWhy s!"{dir}/live/bank.bin"
    if bankWhy != 2 then
      fail s!"{dir}/live holds the saved state of a run, which is built on the store as it is: move {dir}/live aside to load another snapshot there"
    Sys.mkdir dir
    -- An interrupted replacement may have removed the marker before it moved every file.
    discard (beside dir)
    if existing.size != 0 then
      load := beside dir
      Sys.mkdir load
    else
      Sys.unlink s!"{dir}/state.json"
  if !peek && incremental then
    if existing.size == 0 then
      fail s!"{dir} holds no store: load the full snapshot of slot {namedBase} first (leansol snapshot --url ...)"
    let shards := (RunBlock.number (RunBlock.jsonField existing "shards" 0)).toNat
    seedBytes := Hex.decode (RunBlock.jsonField existing "seed" 0)
    if RunBlock.jsonField existing "format" 0 != "2" || shards == 0 || shards > 64 || seedBytes.size != 8 then
      fail s!"{dir}/state.json is not a store this version can update"
    workers := shards
    storeSlot := RunBlock.number (RunBlock.jsonField existing "slot" 0)
    -- (a store written before the field was: one of a full snapshot)
    let fullField := RunBlock.jsonField existing "fullSlot" 0
    fullSlot := if fullField == "" then storeSlot else RunBlock.number fullField
    -- Agave loads an incremental only on the full snapshot it is built on (`check_are_snapshots_compatible`);
    -- every incremental built on it holds all that changed since, so it may follow another
    if namedBase != fullSlot then
      fail s!"{name} is built on the full snapshot of slot {namedBase}; the store in {dir} is built on that of slot {fullSlot}"
    if namedSlot <= storeSlot then
      fail s!"the store in {dir} is at slot {storeSlot} already, not before {namedSlot}"
    -- a run that saved its state there goes on from the store as it is
    let (bankWhy, _) ← Sys.sizeOrWhy s!"{dir}/live/bank.bin"
    if bankWhy != 2 then
      fail s!"{dir}/live holds the saved state of a run, which goes on from the store as it is: move {dir}/live aside to update the store"
    -- the store's lattice hash: the manifest's, which the accounts were checked against when it was loaded
    let (mWhy, mFile) ← Sys.readFileOrWhy s!"{dir}/manifest.bin" 0x40000000
    let old := Snapshot.parse mFile
    if mWhy != 0 || old.error != "" || old.ltHash.size != 2048 || old.slot != storeSlot then
      fail s!"{dir}/manifest.bin is not the manifest of the store's slot {storeSlot}"
    if Base58.encode (Blake3.hash old.ltHash) != RunBlock.jsonField existing "hash" 0 then
      fail s!"{dir}/manifest.bin does not have the lattice hash {dir}/state.json records"
    sum0 := LtHash.ofBytes old.ltHash
    live0 := RunBlock.number (RunBlock.jsonField existing "accounts" 0)
    lamports0 := RunBlock.number (RunBlock.jsonField existing "lamports" 0)
    let dataField := RunBlock.jsonField existing "dataBytes" 0
    data0 := if dataField == "" then old.accountsDataLen else RunBlock.number dataField
    for id in [0:workers] do
      let (why, length) ← Sys.sizeOrWhy (Accounts.Shard.path dir "accounts" id)
      if why != 0 then
        fail s!"cannot read shard {id} of {dir}"
      logLengths := logLengths.push length
    IO.println s!"store        {dir}: slot {storeSlot}, built on the full snapshot of slot {fullSlot}, {workers} shards"
  -- (one page more, for the unpacker)
  let page ← Sys.mmapShared (4096 * (workers.toUInt64 + 1))
  let unpacking := page + 4096 * workers.toUInt64
  let seed := Wire.u64 seedBytes 0
  -- (for each worker, the pipe to it and what is gathered to go down it)
  let mut pipes : Vector UInt64 workers := Vector.replicate workers 0
  let mut outbox : Vector ByteArray workers := Vector.replicate workers ByteArray.empty
  if !peek then
    Sys.ignoreBrokenPipes
    let mut readEnds : Vector UInt64 workers := Vector.replicate workers 0
    for h : w in [0:workers] do
      let (reading, writing) ← Sys.pipe
      Sys.setPipeSize writing 1048576
      readEnds := readEnds.set w reading h.upper
      pipes := pipes.set w writing h.upper
      outbox := outbox.set w (ByteArray.emptyWithCapacity 1200000) h.upper
    for h : w in [0:workers] do
      let pid ← Sys.fork
      if pid == 0 then
        Sys.dieWithParent
        -- a worker keeps only its own pipe's reading end: while any writing end is open, no pipe ever ends
        for hk : k in [0:workers] do
          Sys.close (pipes[k]'hk.upper)
          if k != w then
            Sys.close (readEnds[k]'hk.upper)
        Sys.close src.fd
        worker load w seed (readEnds[w]'h.upper) (page + 4096 * w.toUInt64) incremental
        Sys.exit 0
      if Sys.isErr pid then
        failLoad (incremental && !peek) dir load logLengths existing "result       FAILED: cannot start a worker process"
    for fd in readEnds do
      Sys.close fd
  -- ---- the unpacker: reads the archive and undoes its Zstandard, in a process of its own
  let mut fromUnpacker : UInt64 := 0
  let mut unpacker : UInt64 := 0
  if !oneProcess then
    let (reading, writing) ← Sys.pipe
    Sys.setPipeSize writing 1048576
    let pid ← Sys.fork
    if pid == 0 then
      Sys.dieWithParent
      Sys.close reading
      -- (only the workers may hold their pipes' writing ends, so that each pipe ends when this process lets go of it)
      if !peek then
        for fd in pipes do
          Sys.close fd
      if decoders != 0 then
        unpackApart src writing unpacking decoders frameLimit fresh
      else
        unpack src writing unpacking fresh
      Sys.exit 0
    if Sys.isErr pid then
      failLoad (incremental && !peek) dir load logLengths existing "result       FAILED: cannot start the process that unpacks the archive"
    Sys.close writing
    Sys.close src.fd
    fromUnpacker := reading
    unpacker := pid
  -- An update: not a store until it is through (and put back if it fails). Not before the processes are
  -- started: a pipe or a process that cannot be had stops the load, and the store, untouched, is still one.
  if incremental && !peek then
    Sys.unlink s!"{dir}/state.json"
  -- ---- the stream: bytes → Zstandard → tar → accounts
  let tty ← Sys.isTty 2
  -- (on the clock that only moves forward: the wall clock, set back during a load, made the time it took
  -- come out below zero, printed as 18446744073709551.5 s)
  let started ← Sys.monoMs
  let mut lastShown := started
  let mut d := fresh
  let mut buf := ByteArray.empty
  let mut o := 0
  -- 0 = at a header, 1 = inside an account file, 2 = waiting for all of a small file, 3 = skipping
  let mut mode := 0
  let mut slot : UInt64 := 0
  -- (the newest slot of an account file)
  let mut newest : UInt64 := 0
  let mut remaining := 0
  let mut skip := 0
  let mut entryName := ""
  let mut entrySize := 0
  let mut files : UInt64 := 0
  let mut routed : UInt64 := 0
  let mut trailing : UInt64 := 0
  let mut manifest := Snapshot.Manifest.failed "the archive has no manifest"
  let mut version := ""
  let mut pendingManifest := ByteArray.empty
  let mut statusCache := false
  let mut finished := false
  let mut error := ""
  let mut pipeBroken := false
  while !finished && error == "" do
    let mut out := ByteArray.empty
    if oneProcess then
      let (nextSrc, chunk) ← src.next
      src := nextSrc
      if chunk.size == 0 then
        break
      let (nextD, bytes) := d.feed chunk
      d := nextD
      if d.error != "" then
        error := s!"not a valid Zstandard stream: {d.error}"
        break
      out := bytes
    else
      out ← Sys.read fromUnpacker 1048576
      if out.size == 0 then
        break
    -- what is left of the last round, then the new bytes
    if o >= buf.size then
      -- (a place past the end is in an account's padding, which the bytes arrived so far ended inside:
      -- what is left of it is at the start of the new ones)
      o := o - buf.size
      buf := out
    else
      buf := (if o == 0 then buf else buf.extract o buf.size) ++ out
      o := 0
    let mut waiting := false
    -- (the place reached is in what has arrived, or no further past it than an account's padding)
    while !waiting && !finished && error == "" && o <= buf.size + 8 do
      if mode == 0 then
        if o + 512 > buf.size then
          waiting := true
        else
          let h := Tar.header buf o
          o := o + 512
          if h.kind == 0 then
            error := "the archive is damaged: a file header does not check out"
          else if h.kind == 3 then
            finished := true
          else if h.kind == 2 then
            mode := 3
            skip := Tar.padded h.size
          else
            match Snapshot.fileSlot h.name with
            | some s =>
              mode := 1
              slot := s
              newest := max newest s
              remaining := h.size
              skip := Tar.padded h.size - h.size
              files := files + 1
            | none =>
              if h.size > smallFile then
                error := s!"{h.name} is too large to be what it should be"
              mode := 2
              entryName := h.name
              entrySize := h.size
      else if mode == 1 then
        -- accounts, for as long as whole ones are here (of a file that ends far past what has arrived, it
        -- matters only that it does)
        let fileEnd := o + min remaining (buf.size + 8)
        let limit := if fileEnd < buf.size then fileEnd else buf.size
        let a := Snapshot.stored buf o limit
        if a.ok then
          let w := Accounts.shardOf buf a.pubkey workers
          if hw : !peek ∧ w < workers then
            let pending := outbox[w]'hw.right
            outbox := outbox.set w ByteArray.empty hw.right
            let mut grown := Wire.putU64 pending slot
            grown := buf.copySlice o grown grown.size (dataEnd a - o)
            if grown.size >= 1048576 then
              if !(← Sys.writeFully (pipes[w]'hw.right) grown) then
                pipeBroken := true
              grown := ByteArray.emptyWithCapacity 1200000
            outbox := outbox.set w grown hw.right
          routed := routed + 1
          let stop := if a.next < fileEnd then a.next else fileEnd
          remaining := remaining - (stop - o)
          o := stop
        else if a.dataLen == Wire.bad then
          error := s!"an account in the file of slot {slot} is larger than any account can be"
        else if limit == fileEnd then
          -- what is left of the file is less than an account
          trailing := trailing + remaining.toUInt64
          o := fileEnd
          remaining := 0
        else
          waiting := true
        if remaining == 0 && !waiting then
          mode := 3
      else if mode == 2 then
        let length := min entrySize smallFile
        let padded := Tar.padded length
        if padded > buf.size - o then
          waiting := true
        else
          let content := buf.extract o (o + length)
          o := o + padded
          mode := 0
          if entryName == "version" then
            version := String.fromUTF8! content
            if version != "1.2.0" then
              error := s!"snapshot format {version} is not one this client knows (1.2.0)"
          else if entryName == "snapshots/status_cache" then
            statusCache := true
            if !peek then
              if !(← Sys.writeFileDurable s!"{load}/status_cache.{if incremental then "new" else "bin"}" load content) then
                error := s!"cannot write {dir}/status_cache.bin"
          else if entrySize >= 1024 && manifest.error != "" && pendingManifest.size == 0 then
            pendingManifest := content
          -- Agave normally writes the version first, but the tar may put it after the manifest.
          if error == "" && version != "" && pendingManifest.size != 0 then
            let bytes := pendingManifest
            pendingManifest := ByteArray.empty
            manifest := Snapshot.parse bytes
            if manifest.error != "" then
              error := manifest.error
            else
              printManifest manifest
              if namedSlot != 0 && namedSlot != manifest.slot then
                error := s!"the archive is named for slot {namedSlot} but holds slot {manifest.slot}"
              if !peek then
                if !(← Sys.writeFileDurable s!"{load}/manifest.{if incremental then "new" else "bin"}" load bytes) then
                  error := s!"cannot write {dir}/manifest.bin"
                -- the log needs the accounts' data and 96 bytes for each account
                let free ← Sys.freeSpace dir
                IO.println s!"disk         {size free} free in {dir} (the store takes 88 bytes per account and its data with the zeros squeezed out)"
              if peek then
                finished := true
      else
        let step := if buf.size - o < skip then buf.size - o else skip
        o := o + step
        skip := skip - step
        if skip == 0 then
          mode := 0
        else
          waiting := true
    -- how it is going
    let now ← Sys.monoMs
    if now - lastShown >= 2000 && error == "" then
      lastShown := now
      let mut failed := pipeBroken
      for w in [0:workers] do
        if (← Mem.load64 (page + 4096 * w.toUInt64 + 64)) != 0 then
          failed := true
      if failed then
        error := s!"a worker could not write to {dir} (is the disk full?)"
      -- (the rate over the milliseconds gone by: whole seconds rounded up made it a third low at two seconds)
      let ms := now - started
      let received ← if oneProcess then pure src.received else Mem.load64 unpacking
      let unpacked ← if oneProcess then pure d.total.toUInt64 else Mem.load64 (unpacking + 8)
      let share := if src.total != 0 then s!" of {size src.total} ({received * 100 / src.total}%)" else ""
      progress tty s!"read {size received}{share} · {size (received * 1000 / max ms 1)}/s · unpacked {size unpacked} · {Fmt.thousands routed} accounts from {Fmt.thousands files} files"
  if tty then
    let _ ← Sys.write 2 "\r".toUTF8
  if !oneProcess then
    -- an unpacker still writing finds nobody reading, and stops
    Sys.close fromUnpacker
    -- Why its output ended, if the tar had not: what the unpacker saw, which the load in one process sees
    -- at the same place. (When the tar has ended, what comes after it is not looked at, there as here.)
    -- The error goes the way of every other below: through failLoad, which puts an update back.
    if error == "" && !finished then
      let why ← Mem.load64 (unpacking + 32)
      if why == 1 then
        error := s!"not a valid Zstandard stream: {← getReason (unpacking + 64)}"
      else if why == 2 then
        error ← getReason (unpacking + 64)
  if error == "" && src.error != "" then
    error := src.error
  -- (--peek too: it stops at the manifest, so an archive that ended first ended early; it said "manifest
  -- read" and exited 0, on no manifest)
  if error == "" && !finished then
    error := "the archive ends early"
  -- (Agave writes the version file first, before the manifest, and loads no archive without one: the format
  -- it names is what says how the rest is to be read)
  if error == "" && version == "" then
    error := "the archive has no version file"
  -- (and a tar that ends with no manifest in it has none to show)
  if error == "" && peek && manifest.error != "" then
    error := manifest.error
  -- (an incremental's status cache replaces the store's: without one, the store's would be of another slot)
  if error == "" && incremental && !peek && !statusCache then
    error := "the archive has no status cache"
  -- (an account file is named after the slot its accounts were last written in, which decides which of two
  -- versions of an account is the newer, there and in a later update: none can be after the bank's own slot,
  -- and the lattice hash, which covers no slot, would not tell)
  if error == "" && !peek && manifest.error == "" && newest > manifest.slot then
    error := s!"an account file is of slot {newest}, after the snapshot's slot {manifest.slot}"
  -- ---- let the workers finish
  if !peek then
    for h : w in [0:workers] do
      let pending := outbox[w]'h.upper
      let pipe := pipes[w]'h.upper
      if pending.size != 0 && error == "" then
        if !(← Sys.writeFully pipe pending) then
          error := s!"a worker stopped early"
      Sys.close pipe
    let mut left := if oneProcess then workers else workers + 1
    while left > 0 do
      let (pid, status) ← Sys.waitChild
      if pid == 0 then
        break
      left := left - 1
      if status != 0 && error == "" then
        error := if pid == unpacker then s!"the process that unpacks the archive ended abnormally (status {status})"
          else s!"a worker process ended abnormally (status {status})"
  if error != "" then
    failLoad (incremental && !peek) dir load logLengths existing s!"result       FAILED: {error}"
  if peek then
    -- (the hash the manifest's lattice hash gives, which a load would hold the accounts to: one that is not the
    -- hash insisted on fails here as the load would)
    let recorded := Base58.encode (Blake3.hash manifest.ltHash)
    let which := if expect == namedHash then "the snapshot is named after" else "expected"
    if expect != "" && recorded != expect then
      IO.println s!"lattice hash {recorded} ≠ the hash {which} ({expect})"
      failLoad false dir load logLengths existing "result       INVALID: this is not the snapshot expected"
    IO.println s!"lattice hash {recorded}{if expect != "" then s!" = the hash {which}" else ""}"
    IO.println "result       manifest read; accounts not loaded (--peek)"
    return
  -- ---- add up what the workers found
  let mut sum := LtHash.zero
  let mut received : UInt64 := 0
  let mut distinct : UInt64 := 0
  let mut live : UInt64 := 0
  let mut replaced : UInt64 := 0
  let mut late : UInt64 := 0
  let mut lamports : UInt64 := 0
  let mut dataBytes : UInt64 := 0
  let mut logBytes : UInt64 := 0
  let mut closed : UInt64 := 0
  for w in [0:workers] do
    let p := page + 4096 * w.toUInt64
    if (← Mem.load64 (p + 64)) != 0 || (← Mem.load64 (p + 72)) != 1 then
      failLoad (incremental && !peek) dir load logLengths existing s!"result       FAILED: worker {w} did not finish its shard (is the disk full?)"
    received := received + (← Mem.load64 p)
    distinct := distinct + (← Mem.load64 (p + 8))
    live := live + (← Mem.load64 (p + 16))
    replaced := replaced + (← Mem.load64 (p + 24))
    late := late + (← Mem.load64 (p + 32))
    lamports := lamports + (← Mem.load64 (p + 40))
    dataBytes := dataBytes + (← Mem.load64 (p + 48))
    logBytes := logBytes + (← Mem.load64 (p + 56))
    closed := closed + (← Mem.load64 (p + 80))
    let mut part : Array UInt64 := Array.emptyWithCapacity 256
    for k in [0:256] do
      part := part.push (← Mem.load64 (p + 2048 + 8 * k.toUInt64))
    sum := LtHash.combine sum part false
  let finishedAt ← Sys.monoMs
  if incremental then
    -- what changed, added to what the store held
    IO.println s!"accounts     {Fmt.thousands received} in {Fmt.thousands files} files · {Fmt.thousands replaced} replaced a version held before · {Fmt.thousands late} were older than one held and were dropped"
    IO.println s!"             holding lamports {signed live}, closed {signed closed}, lamports {signed lamports}, bytes of data {signed dataBytes}"
    sum := LtHash.combine sum0 sum false
    live := live0 + live
    lamports := lamports0 + lamports
    dataBytes := data0 + dataBytes
    IO.println s!"store now    {Fmt.thousands distinct} addresses · {Fmt.thousands live} hold lamports"
  else
    IO.println s!"accounts     {Fmt.thousands received} in {Fmt.thousands files} files · {Fmt.thousands distinct} addresses · {Fmt.thousands live} hold lamports, {Fmt.thousands closed} are closed"
    IO.println s!"             {Fmt.thousands (replaced + late)} were older versions of an account that appears again, and were dropped"
  let checksum := Base58.encode (LtHash.checksum sum)
  if trailing != 0 then
    IO.println s!"             {trailing} bytes at the ends of files were not accounts"
  IO.println s!"lattice hash {checksum}, from every account{if incremental then s!" (the store's at slot {storeSlot}, and what changed)" else ""}"
  -- every comparison is reported; the first that fails is the verdict
  let mut wrong := ""
  if manifest.ltHash.size != 2048 then
    wrong := "the manifest records no lattice hash to compare with"
  else if LtHash.bytes sum != manifest.ltHash then
    wrong := "the accounts are not the ones the manifest describes"
    IO.println s!"             ≠ the manifest's ({Base58.encode (Blake3.hash manifest.ltHash)})"
  else
    IO.println "             = the manifest's, all 2048 bytes"
  if expect != "" then
    if checksum != expect then
      IO.println s!"             ≠ the hash {if expect == namedHash then "the snapshot is named after" else "expected"} ({expect})"
      if wrong == "" then
        wrong := "this is not the snapshot expected"
    else
      IO.println s!"             = the hash {if expect == namedHash then "the snapshot is named after" else "expected"}"
  if lamports != manifest.capitalization then
    IO.println s!"lamports     {sol lamports} SOL in the accounts ≠ the supply the manifest records, {sol manifest.capitalization}"
    if wrong == "" then
      wrong := "the accounts do not hold the supply the manifest records"
  else
    IO.println s!"lamports     {sol lamports} SOL in the accounts = the supply the manifest records"
  -- (an update adds what changed to the count of accounts holding lamports that state.json held, which nothing
  -- else vouches for: more of them than the store has addresses is a count that cannot be, not to be passed on)
  if incremental && live > distinct then
    IO.println s!"accounts     {Fmt.thousands live} would hold lamports, of {Fmt.thousands distinct} addresses in the store"
    if wrong == "" then
      wrong := s!"{dir}/state.json counts more accounts holding lamports than the store has addresses"
  if dataBytes != manifest.accountsDataLen then
    IO.println s!"data         {Fmt.thousands dataBytes} bytes (the manifest counts {Fmt.thousands manifest.accountsDataLen})"
  else
    IO.println s!"data         {Fmt.thousands dataBytes} bytes = the manifest's count"
  -- the rest of the manifest, and the status cache, against what the accounts now vouch for
  if wrong == "" then
    let why ← manifestWrong load workers seed incremental manifest
    if why != "" then
      wrong := why
  if wrong != "" then
    failLoad (incremental && !peek) dir load logLengths existing s!"result       INVALID: {wrong}"
  -- a full load beside a store is through: its files take the store's places (a stop between leaves no
  -- state.json, so no store)
  if load != dir then
    Sys.unlink s!"{dir}/state.json"
    let mut moved := true
    for id in [0:workers] do
      moved := moved && (← Sys.rename (Accounts.Shard.path load "accounts" id) (Accounts.Shard.path dir "accounts" id))
      moved := moved && (← Sys.rename (Accounts.Shard.path load "index" id) (Accounts.Shard.path dir "index" id))
    moved := moved && (← Sys.rename s!"{load}/manifest.bin" s!"{dir}/manifest.bin")
    moved := moved && (← Sys.rename s!"{load}/status_cache.bin" s!"{dir}/status_cache.bin")
    if !moved then
      IO.println s!"result       FAILED: cannot rename the files of {load} into {dir}: load the snapshot again"
      Sys.exit 2
    removeDir load
  -- (a full load: the shards beyond its own number of them are a store's it replaced, and none of this one's)
  if !incremental then
    for id in [workers:64] do
      Sys.unlink (Accounts.Shard.path dir "accounts" id)
      Sys.unlink (Accounts.Shard.path dir "index" id)
  -- an update is through: the new index, manifest and status cache take the old ones' places (a stop
  -- between leaves no state.json, so no store)
  if incremental then
    let mut moved := true
    for id in [0:workers] do
      moved := moved && (← Sys.rename (newIndex dir id) (Accounts.Shard.path dir "index" id))
    moved := moved && (← Sys.rename s!"{dir}/manifest.new" s!"{dir}/manifest.bin")
    moved := moved && (← Sys.rename s!"{dir}/status_cache.new" s!"{dir}/status_cache.bin")
    if !moved then
      IO.println s!"result       FAILED: cannot rename the new files of {dir} into place: load the full snapshot again"
      -- (state.json was removed when the update started, and the store is part old, part new: no store, which
      -- the exit status says)
      Sys.exit 2
  let state := "{\n" ++ s!"  \"slot\": {manifest.slot},\n  \"hash\": \"{checksum}\",\n  \"bankHash\": \"{Base58.encode manifest.hash}\",\n" ++
    s!"  \"fullSlot\": {if incremental then fullSlot else manifest.slot},\n" ++
    s!"  \"format\": 2,\n  \"shards\": {workers},\n  \"seed\": \"{Hex.encode seedBytes}\",\n  \"accounts\": {live},\n  \"lamports\": {lamports},\n" ++
    s!"  \"dataBytes\": {dataBytes},\n  \"logBytes\": {logBytes}\n" ++ "}\n"
  -- (the shards' logs and indexes, the manifest and the status cache are on the disk already, each synced as it
  -- was finished: their names in the store's directory, created, moved in or removed, are made so too, and the
  -- marker last, so that a store marked loaded survives the machine stopping at any moment after; a full load
  -- may have made the store's directory, whose own name, in the directory above it, is made so first)
  if !incremental && !(← Sys.syncDir (above dir)) then
    IO.println s!"result       FAILED: cannot sync the directory {above dir} to the disk"
    Sys.exit (if load != dir then 2 else 1)
  if !(← Sys.syncDir dir) then
    IO.println s!"result       FAILED: cannot sync the directory {dir} to the disk"
    Sys.exit (if incremental || load != dir then 2 else 1)
  if !(← Sys.writeFileDurable s!"{dir}/state.json" dir state.toUTF8) then
    IO.println s!"result       FAILED: cannot write {dir}/state.json"
    -- An update or staged replacement removed the old marker before publishing its files.
    Sys.exit (if incremental || load != dir then 2 else 1)
  -- (Agave 4.4 and later write an archive as Zstandard frames of 32 MiB of tar each, which can be decoded apart)
  let frames ← if oneProcess then pure d.frames else Mem.load64 (unpacking + 4072)
  let largest ← if oneProcess then pure d.largest else Mem.load64 (unpacking + 4080)
  IO.println s!"frames       {Fmt.thousands frames} Zstandard frame{if frames == 1 then "" else "s"}, the largest unpacked to {size largest}"
  IO.println s!"store        {dir}: {workers} shards, {size logBytes}"
  let reconnects ← if oneProcess then pure src.reconnects else Mem.load64 (unpacking + 16)
  IO.println s!"result       {if incremental then "applied, " else ""}verified and stored in {Fmt.tenths ((finishedAt - started) / 100)} s{if reconnects != 0 then s!" ({reconnects} reconnections)" else ""}"

/-- `leansol account ADDRESS`: looks an account up in a store. -/
def account : IO Unit := do
  let args ← RunProgram.args
  let mut dir := "accounts"
  let mut address := ""
  let mut dataFile := ""
  let mut i := 2
  while i < args.size do
    let a := RunProgram.part args i
    if a == "--accounts" && i + 1 < args.size then
      dir := RunProgram.part args (i + 1)
      i := i + 2
    else if a == "--data" && i + 1 < args.size then
      dataFile := RunProgram.part args (i + 1)
      i := i + 2
    -- (an option not known, or a second address, is refused: taken for the address, a misspelled --data was
    -- dropped, with its file, by the address after it)
    else if a == "--accounts" || a == "--data" then
      fail s!"{a} needs a value\n{usage}"
      return
    else if Wire.u8 a.toUTF8 0 == 45 then
      fail s!"unknown option {a}\n{usage}"
      return
    else if address != "" then
      fail s!"give one address ('{address}', then '{a}')\n{usage}"
      return
    else
      address := a
      i := i + 1
  let key := Base58.decode address
  if key.size != 32 then
    fail s!"'{address}' is not an address\n{usage}"
  -- A load or update may replace the store while it is read: between reading state.json and opening the shard,
  -- the shard can be the new store's while state.json said the old one's slot. So state.json is read again
  -- after the account, and the account looked up again if it changed (a few times at most).
  let mut state := ByteArray.empty
  let mut id := 0
  let mut found := false
  let mut r := ByteArray.empty
  let mut settled := false
  let mut tries := 0
  while !settled && tries < 3 do
    tries := tries + 1
    state ← Sys.readFile s!"{dir}/state.json" 65536
    if state.size == 0 then
      fail s!"{dir} holds no store (load one with: leansol snapshot)"
    let shards := (RunBlock.number (RunBlock.jsonField state "shards" 0)).toNat
    -- (the seed is kept as sixteen hexadecimal digits: as a decimal number it may not fit what the number reader accepts)
    let seedBytes := Hex.decode (RunBlock.jsonField state "seed" 0)
    let seed := Wire.u64 seedBytes 0
    if shards == 0 || seedBytes.size != 8 then
      fail s!"{dir}/state.json is not readable"
    if RunBlock.jsonField state "format" 0 != "2" then
      fail s!"{dir} was written in another format of the store; load the snapshot again"
    id := Accounts.shardOf key 0 shards
    let shard ← Accounts.Shard.openRead dir id seed
    if shard.failed then
      fail s!"cannot open shard {id} of {dir}"
    let (entry, loc) ← shard.locate ByteArray.empty key 0
    if entry == 0 then
      fail s!"shard {id} of {dir} cannot be read: {← shard.fault ByteArray.empty loc}"
    found := loc != Accounts.none_
    if found then
      r ← shard.recordAt ByteArray.empty loc
      if r.size == 0 then
        fail s!"shard {id} of {dir} cannot be read: {← shard.fault ByteArray.empty loc}"
    shard.release
    settled := (← Sys.readFile s!"{dir}/state.json" 65536) == state
  if !settled then
    fail s!"the store in {dir} kept changing while the account was read: try again"
  if !found then
    IO.println s!"{address}: no such account at slot {RunBlock.jsonField state "slot" 0}"
    Sys.exit 1
  let data := Accounts.recData r
  let dataLen := Accounts.recDataLen r
  if r.size < Accounts.headerSize || data.size != dataLen then
    fail s!"the record of {address} in shard {id} is damaged"
  IO.println s!"address      {address}"
  IO.println s!"lamports     {Accounts.recLamports r} ({sol (Accounts.recLamports r)} SOL)"
  IO.println s!"owner        {Base58.encode (r.extract 32 64)}"
  IO.println s!"executable   {Accounts.recExecutable r}"
  IO.println s!"rent epoch   {Accounts.recRentEpoch r}"
  IO.println s!"data         {Fmt.thousands dataLen.toUInt64} bytes{if dataLen != 0 then s!" · sha256 {Hex.encode (Sha256.hash data)}" else ""}"
  if dataFile != "" then
    if !(← Sys.writeFileAtomic dataFile data) then
      fail s!"cannot write the data to {dataFile}"
  IO.println s!"last written slot {Accounts.recSlot r} (store of slot {RunBlock.jsonField state "slot" 0})"

end RunSnapshot
