import RunBlock

namespace RunSnapshot

/-- A response's status, length and redirect target, and the start of its body; and the transfer coding the body
is sent in ("" if none: the bytes are the file's). -/
structure Response where
  fd : UInt64
  status : Nat
  length : UInt64
  location : String
  body : ByteArray
  coding : String
  range : String := ""
  digest : String := ""
  encoding : String := ""
  deriving Inhabited

def noResponse : Response := { fd := 0, status := 0, length := 0, location := "", body := ByteArray.empty, coding := "" }

def lowerHeaders (head : ByteArray) : ByteArray := Id.run do
  let mut lower := ByteArray.emptyWithCapacity head.size
  for c in head do
    lower := lower.push (if c >= 65 && c <= 90 then c + 32 else c)
  return lower

/-- Look up a field case-insensitively, retaining its original value. Ambiguous range
metadata is unusable, even when the first occurrence would have matched. -/
def fieldValue (head lower : ByteArray) (name : String) (unique : Bool) : String := Id.run do
  let key := s!"\r\n{name}:".toUTF8
  let at_ := RunBlock.findAt lower key 0
  if unique && at_ < lower.size && RunBlock.findAt lower key (at_ + key.size) < lower.size then
    return "(duplicate)"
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

def headerValue (head : ByteArray) (name : String) : String :=
  fieldValue head (lowerHeaders head) name false

/-- Sends a request (`GET`, or `HEAD` for the headers alone) and reads the response headers. `from_` asks for the body from that byte on. -/
def request (method : String) (ip : UInt32) (port : UInt16) (path : String) (from_ timeoutMs : UInt64) (rangeEnd : Option UInt64) : IO Response := do
  let deadline := (← Sys.monoMs) + timeoutMs
  let fd ← Sys.tcpSocket
  Sys.setTimeout fd 20 timeoutMs
  Sys.setTimeout fd 21 timeoutMs
  if Sys.isErr (← Sys.connect fd ip port) then
    Sys.close fd
    return noResponse
  let range := match rangeEnd with
    | some last => s!"Range: bytes={from_}-{last}\r\nWant-Repr-Digest: sha-256=10\r\nAccept-Encoding: identity\r\n"
    | none => if from_ == 0 then "" else s!"Range: bytes={from_}-\r\n"
  let request := s!"{method} {path} HTTP/1.1\r\nHost: {Ip.toString ip}:{port}\r\nAccept: */*\r\nConnection: close\r\n{range}\r\n"
  if !(← Sys.sendAll fd request.toUTF8) then
    Sys.close fd
    return noResponse
  let mut head := ByteArray.emptyWithCapacity 65536
  let stop := "\r\n\r\n".toUTF8
  let mut at_ := 0
  repeat
    if rangeEnd.isSome then
      let now ← Sys.monoMs
      if now >= deadline then
        Sys.close fd
        return noResponse
      Sys.setTimeout fd 20 (deadline - now)
    let chunk ← Sys.read fd 16384
    if chunk.size == 0 then
      Sys.close fd
      return noResponse
    head := head ++ chunk
    at_ := RunBlock.findAt head stop 0
    if at_ != head.size || head.size > 60000 then
      break
  if h : at_ ≠ head.size ∧ 12 ≤ head.size then
    -- "HTTP/1.1 200 OK"
    let status := ((head[9]'(by omega)).toNat - 48) * 100 + ((head[10]'(by omega)).toNat - 48) * 10 + ((head[11]'(by omega)).toNat - 48)
    let headers := head.extract 0 (at_ + 2)
    let lower := lowerHeaders headers
    let length := fieldValue headers lower "content-length" rangeEnd.isSome
    return {
      fd := fd,
      status := status,
      length := RunBlock.number length,
      location := fieldValue headers lower "location" false,
      body := head.extract (at_ + 4) head.size,
      coding := fieldValue headers lower "transfer-encoding" rangeEnd.isSome,
      range := fieldValue headers lower "content-range" true,
      digest := fieldValue headers lower "repr-digest" true,
      encoding := fieldValue headers lower "content-encoding" true
    }
  else
    Sys.close fd
    return noResponse

def httpOpen (method : String) (ip : UInt32) (port : UInt16) (path : String) (from_ timeoutMs : UInt64) : IO Response :=
  request method ip port path from_ timeoutMs none

def httpRange (ip : UInt32) (port : UInt16) (path : String) (first last timeoutMs : UInt64) : IO Response :=
  request "GET" ip port path first timeoutMs (some last)

end RunSnapshot
