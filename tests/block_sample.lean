import RunBlock
import Net.Http

/-! A local discovery service lists 47 eligible repair peers. Asking for 24 must sample
throughout the listing, even when the ratio is less than two. -/
def main : IO Unit := do
  let ip : UInt32 := 0x7f000001
  let fd ← Sys.listenTcp ip 0
  if Sys.isErr fd then
    IO.println "could not bind loopback"
    return
  let port ← Sys.localPort fd
  let pid ← Sys.fork
  if pid == 0 then
    Sys.dieWithParent
    let mut listing := "["
    for i in [1:48] do
      let key := Base58.encode ((Sbpf.zeros ByteArray.empty 31).push i.toUInt8)
      if i > 1 then listing := listing ++ ","
      listing := listing ++ "{\"identity\": \"" ++ key ++ "\", \"repair\": \"127.0.0.1:" ++ toString (50000 + i) ++ "\", \"shredVersion\": 42}"
    for body in #["{\"shredVersion\": 42}", listing ++ "]"] do
      let conn ← Sys.accept fd
      let _ ← Sys.read conn 4096
      let _ ← Sys.sendAll conn (Http.response "200 OK" "application/json" 0 body.toUTF8)
      Sys.close conn
    Sys.exit 0
  let (_, _, peers, known) ← RunBlock.learn s!"127.0.0.1:{port}" 24
  let mut later := false
  let mut distinct := true
  for i in [0:peers.size] do
    if h : i < peers.size then
      if peers[i].port > 50024 then later := true
      for j in [0:i] do
        if prev : j < peers.size then
          if peers[j].port == peers[i].port then distinct := false
  IO.println s!"{peers.size}/{known}, distinct {distinct}, includes later peers {later}"
  Sys.close fd
  let _ ← Sys.waitChild
  pure ()
