import RunSnapshot

/-! The status line of a response to a snapshot's download (`RunSnapshot.httpOpen`), from a local server. Each
byte of the status was taken as its value less '0', a byte below '0' giving 0, and the line's start was not
looked at: "HTTP/1.1 2  OK" read as a 200, as did "XTTP/1.1 200 OK" and a line cut short after "20". Such a
line is now no response; good ones are read as before. -/

def answer (response : String) : IO RunSnapshot.Response := do
  let ip : UInt32 := 0x7f000001
  let listener ← Sys.listenTcp ip 0
  if Sys.isErr listener then
    return RunSnapshot.noResponse
  let port ← Sys.localPort listener
  let pid ← Sys.fork
  if pid == 0 then
    Sys.dieWithParent
    let fd ← Sys.accept listener
    let _ ← Sys.read fd 4096
    let _ ← Sys.sendAll fd response.toUTF8
    Sys.close fd
    Sys.exit 0
  let r ← RunSnapshot.httpOpen "GET" ip port "/snapshot.tar.zst" 0 5000
  Sys.close listener
  let _ ← Sys.waitChild
  return r

def check (label response : String) : IO Unit := do
  let r ← answer response
  let what := if r.fd == 0 then "no response" else s!"status {r.status}, length {r.length}, location [{r.location}], body [{String.fromUTF8! r.body}]"
  if r.fd != 0 then
    Sys.close r.fd
  IO.println s!"{label}: {what}"

def main : IO Unit := do
  check "a space for a digit" "HTTP/1.1 2  OK\r\nContent-Length: 5\r\n\r\nready"
  check "a letter for a digit" "HTTP/1.1 2x6 OK\r\nContent-Length: 5\r\n\r\nready"
  check "not HTTP" "XTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nready"
  check "HTTP/2 as a version" "HTTP/2.0 200 OK\r\nContent-Length: 5\r\n\r\nready"
  check "a status of two digits" "HTTP/1.1 20\r\n\r\n"
  check "a status of four digits" "HTTP/1.1 2000 OK\r\n\r\n"
  check "the line cut short" "HTTP/1.1 20"
  check "200" "HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nready"
  check "200 without a reason" "HTTP/1.1 200\r\nContent-Length: 5\r\n\r\nready"
  check "206 over HTTP/1.0" "HTTP/1.0 206 Partial Content\r\nContent-Length: 3\r\n\r\nady"
  check "301" "HTTP/1.1 301 Moved Permanently\r\nLocation: /snapshot-1200.tar.zst\r\nContent-Length: 0\r\n\r\n"
  check "404" "HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\n\r\n"
