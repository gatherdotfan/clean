import RunVote
import Net.Http

def peerId (i : Nat) : ByteArray := (Sbpf.zeros ByteArray.empty 31).push i.toUInt8

def peerRow (i : Nat) (separator : String) : String :=
  "{\"label\":\"identity\",\"identity\"" ++ separator ++ "\"" ++ Base58.encode (peerId i) ++
  "\",\"repair\":\"127.0.0.1:" ++ toString (5000 + i) ++ "\",\"votes\":\"127.0.0.1:" ++
  toString (6000 + i) ++ "\",\"shredVersion\":42}"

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
    let sparse := "{\"identity\":\"" ++ Base58.encode (peerId 4) ++ "\",\"label\":\"row } ]\"}"
    let list := "{\"identity\":\"" ++ Base58.encode (peerId 99) ++ "\",\"nodes\" : [" ++ sparse ++ "," ++
      peerRow 1 ": " ++ "," ++ peerRow 2 ":" ++ "," ++ peerRow 3 " \t:\r\n" ++ "],\"other\":" ++ peerRow 90 ":" ++ "}"
    for body in #["{\"shredVersion\":42}", list, list] do
      let conn ← Sys.accept fd
      let _ ← Sys.read conn 4096
      let _ ← Sys.sendAll conn (Http.response "200 OK" "application/json" 0 body.toUTF8)
      Sys.close conn
    Sys.exit 0
  let (_, candidates, peers, known) ← RunBlock.learn s!"127.0.0.1:{port}" 3
  let book ← RunVote.listing ip port 42
  IO.println s!"candidates belong to node rows: {candidates == peerId 4 ++ peerId 1 ++ peerId 2 ++ peerId 3}"
  let mut repairOk := true
  for h : i in [0:peers.size] do
    let p := peers[i]'h.upper
    if p.key != peerId (i + 1) || p.ip != ip || p.port != (5001 + i).toUInt16 then repairOk := false
  let mut votesOk := true
  for h : i in [0:book.size] do
    let entry := book[i]'h.upper
    if entry.1 != peerId (i + 1) || entry.2 != packAddr ip (6001 + i).toUInt16 then votesOk := false
  IO.println s!"block identities {candidates.size / 32}, peers {known}, matching addresses {repairOk}"
  IO.println s!"vote entries {book.size}, matching addresses {votesOk}"
  Sys.close fd
  let _ ← Sys.waitChild
  pure ()
