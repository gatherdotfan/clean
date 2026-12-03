import Net.Quic
import Encoding.Hex

/-! A server proving a client's address before it opens a connection (RFC 9000 §8.1.2), as the TPU tile
does: a client's first packet is answered with a Retry, a token the client must show again with its
hello; only then does the server do a key exchange or keep anything. The token is the server's own (a
code over the client's address, the time and the id the client first used), so the server keeps nothing
between the two packets.

First the tag that ends a Retry, on RFC 9001's example (Appendix A.4). Then the token: what it holds, and
the ways it does not hold. Then a client and a server, talking in memory with fixed randomness, through
a Retry to a completed handshake and a transaction on a stream; and a Retry the client must not follow. -/

def h (s : String) : ByteArray := Hex.decode s
def key (name : String) : ByteArray := Sha256.hash name.toUTF8

/-- Gives each datagram of `mail` to `to`, and collects what it sends back. -/
def deliver (to : Quic.Conn) (mail : Array ByteArray) : Quic.Conn × Array ByteArray := Id.run do
  let mut c := to
  let mut back : Array ByteArray := Array.emptyWithCapacity 2
  for d in mail do
    let (after, answers) := c.receive d
    c := after
    for a in answers do
      back := back.push a
  return (c, back)

/-- A STREAM frame: stream `id`, `bytes` from `offset`, the stream ending with them if `fin`. -/
def streamFrame (id offset : UInt64) (bytes : ByteArray) (fin : Bool) : ByteArray :=
  Quic.putVar (Quic.putVar (Quic.putVar (ByteArray.empty.push (0x0e ||| (if fin then 1 else 0))) id) offset) bytes.size.toUInt64 ++ bytes

def ip : UInt32 := 0x0a000002
def port : UInt16 := 8009

def secret : ByteArray := key "the server's secret"
def first : ByteArray := (key "the id the client first used").extract 0 8

/-- What the server makes of token `t` from `i`:`p` at `now`. -/
def says (t : ByteArray) (i : UInt32) (p : UInt16) (now : UInt64) : String :=
  match Quic.tokenFirst secret i p now 10000 t with
  | none => "does not hold"
  | some o => if o == first then "holds" else "holds, with another id"

def main : IO Unit := do
  -- RFC 9001 A.4: a Retry to a client that first used the id 8394c8f03e515708
  let tag := Quic.retryTag (h "8394c8f03e515708") (h "ff000000010008f067a5502a4262b5746f6b656e")
  IO.println s!"the tag of RFC 9001's Retry: {Hex.encode tag}, as published: {tag == h "04a265ba2eff4d829058fb3f0f2496ba"}"

  -- tokens
  let token := Quic.retryToken secret ip port 1000 first
  IO.println s!"a token of {token.size} bytes: from its address {says token ip port 1500}; 10 s later {says token ip port 11000}; 10 s and 1 ms later {says token ip port 11001}"
  IO.println s!"  from another port {says token ip 8010 1500}; from another address {says token 0x0a000003 port 1500}; before it was made {says token ip port 999}"
  IO.println s!"  with a byte of its time changed {says (token.set! 7 (token[7]! ^^^ 1)) ip port 1500}; of its id {says (token.set! 9 (token[9]! ^^^ 1)) ip port 1500}; of its code {says (token.set! (token.size - 1) (token[token.size - 1]! ^^^ 1)) ip port 1500}"
  IO.println s!"  made under another secret {match Quic.tokenFirst (key "another secret") ip port 1500 10000 token with | none => "does not hold" | some _ => "holds"}; cut short {says (token.extract 0 (token.size - 1)) ip port 1500}"

  -- a client and a server, through a Retry
  let clientSeed := key "a wallet"
  let serverSeed := key "a validator"
  let (c0, hello) := Quic.connect (key "r5") (key "r6") ((key "id5").extract 0 8) ((key "id6").extract 0 8) clientSeed
    (Ed25519.publicKey clientSeed) "10.0.0.2.8009.sol" "solana-tpu"
  let (to, from_, shown) := Quic.initialIds hello
  IO.println s!"the client's hello: {hello.size} bytes, to {Hex.encode to}, from {Hex.encode from_}, showing a token of {shown.size} bytes"
  let retryId := (key "the server's new id").extract 0 8
  let retry := Quic.retry from_ retryId (Quic.retryToken secret ip port 1000 to) to
  IO.println s!"the server's Retry: {retry.size} bytes, and nothing kept"
  -- a Retry whose tag does not hold is not followed
  let (_, ignored) := c0.receive (retry.set! (retry.size - 1) (retry[retry.size - 1]! ^^^ 1))
  IO.println s!"a Retry with its tag changed: {ignored.size} datagrams in answer"
  let (c1, again) := c0.receive retry
  if again.size == 0 then
    IO.println "the client did not answer the Retry"
  else
    let hello2 := again[0]!
    let (to2, from2, shown2) := Quic.initialIds hello2
    IO.println s!"the client's hello again: {hello2.size} bytes, to the new id {to2 == retryId}, from the same id {from2 == from_}, showing the token {shown2 == Quic.retryToken secret ip port 1000 to}"
    match Quic.tokenFirst secret ip port 1200 10000 shown2 with
    | none => IO.println "its token does not hold"
    | some original =>
      IO.println s!"its token holds, naming the id the client first used: {original == to}"
      match Quic.acceptAfter hello2 (key "r7") (key "r8") ((key "id7").extract 0 8) serverSeed (Ed25519.publicKey serverSeed) "solana-tpu" true original with
      | none => IO.println "the server refused the hello"
      | some s0 =>
        let (s1, m1) := deliver s0 #[hello2]
        let (c2, m2) := deliver c1 m1
        let (s2, m3) := deliver s1 m2
        let (c3, m4) := deliver c2 m3
        let (s3, _) := deliver s2 m4
        IO.println s!"handshake: client established {c3.established}, server established {s3.established}; the server knows the client as {c3.identity == s3.tls.peer}"
        let tx := key "a transaction"
        let (_, p) := c3.packet 2 (streamFrame 2 0 tx true)
        let (s4, _) := deliver s3 #[p]
        IO.println s!"a transaction on a stream: {s4.whole.size} taken, as sent: {s4.whole.size == 1 && s4.whole[0]! == tx}"
