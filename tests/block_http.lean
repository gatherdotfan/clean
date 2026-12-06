import RunBlock
import Net.Http

/-! A complete HTTP reply carrying a success or error status, from a local node. -/
def bodyFor (response : ByteArray) : IO ByteArray := do
  let ip : UInt32 := 0x7f000001
  let listener ← Sys.listenTcp ip 0
  if Sys.isErr listener then return ByteArray.empty
  let port ← Sys.localPort listener
  let pid ← Sys.fork
  if pid == 0 then
    Sys.dieWithParent
    let fd ← Sys.accept listener
    let _ ← Sys.read fd 4096
    let _ ← Sys.sendAll fd response
    Sys.close fd
    Sys.exit 0
  let result ← RunBlock.httpGet ip port "/"
  Sys.close listener
  let _ ← Sys.waitChild
  return result

def main : IO Unit := do
  let ok ← bodyFor (Http.response "200 OK" "text/plain" 0 "answer".toUTF8)
  let missing ← bodyFor (Http.response "404 Not Found" "text/plain" 0 "unavailable".toUTF8)
  let closeDelimited ← bodyFor "HTTP/1.0 200 OK\r\n\r\ntext".toUTF8
  IO.println s!"success: {ok == "answer".toUTF8}, missing: {missing.size == 0}, close-delimited: {closeDelimited == "text".toUTF8}"
