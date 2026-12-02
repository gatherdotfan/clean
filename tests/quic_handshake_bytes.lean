import Net.Quic

/-! How much of the handshake one peer can make the other keep. Each level takes at most
`Quic.cryptoMost` bytes; past them the connection is closed, before the bytes are kept. TLS takes each
of the other side's messages once and in order: a second certificate or signature ends the handshake,
since each would be kept in the transcript again. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

/-- A CRYPTO frame: `size` bytes of the handshake from `offset`, then padding to fill a first packet. -/
def crypto (offset : UInt64) (size : Nat) : ByteArray :=
  let frame := Fast.pushZeros (Quic.putVar (Quic.putVar (ByteArray.empty.push 6) offset) size.toUInt64) size
  Fast.pushZeros frame (if frame.size < 1200 then 1200 - frame.size else 0)

/-- A certificate message around `cert`, as either side sends one. -/
def certificateOf (cert : ByteArray) : ByteArray :=
  Tls.message 11 ((ByteArray.empty.push 0) ++ Tls.framed 3 (Tls.framed 3 cert ++ Tls.framed 2 ByteArray.empty))

def stageOf (s : Tls.Session) : String :=
  if s.stage == 9 then s!"failed ({s.error})" else s!"stage {s.stage}, {s.transcript.size} bytes of transcript"

/-- What a server makes of a CRYPTO frame sent in the client's first packet after its hello. -/
def serverTakes (frame : ByteArray) : String := Id.run do
  let clientSeed := key "a client"
  let (c0, hello) := Quic.connect (key "r1") (key "r2") ((key "id1").extract 0 8) ((key "id2").extract 0 8) clientSeed
    (Ed25519.publicKey clientSeed) "10.0.0.2.8009.sol" "solana-tpu"
  let serverSeed := key "a server"
  match Quic.acceptWith hello (key "r3") (key "r4") ((key "id3").extract 0 8) serverSeed (Ed25519.publicKey serverSeed) "solana-tpu" true with
  | none => return "not taken"
  | some s0 =>
    let (s1, _) := s0.receive hello
    let (_, d) := c0.packet 0 frame
    let (s2, _) := s1.receive d
    return if s2.closed then s!"closed: {s2.error}" else "open"

def main : IO Unit := do
  -- TLS: a server after the client's hello; then the client's certificate, twice
  let clientSeed := key "a client"
  let client := Ed25519.publicKey clientSeed
  let serverSeed := key "a server"
  let (_, hello) := Tls.hello (key "r1") (key "r2") "10.0.0.2.8009.sol" "solana-tpu" ByteArray.empty
  let s0 := Tls.session true (key "r3") (key "r4") "solana-tpu" ByteArray.empty
  let (s1, _, _) := s0.take hello serverSeed (Ed25519.publicKey serverSeed)
  IO.println s!"after the hello: {stageOf s1}"
  let (s2, _, _) := s1.take (certificateOf (Tls.certificate client)) serverSeed (Ed25519.publicKey serverSeed)
  IO.println s!"a certificate: {stageOf s2}, the key is the client's: {s2.peer == client}"
  let (s3, _, _) := s2.take (certificateOf (Tls.certificate client)) serverSeed (Ed25519.publicKey serverSeed)
  IO.println s!"the same again: {stageOf s3}"
  let (s4, _, _) := s1.take (certificateOf (Fast.pushZeros ByteArray.empty 100)) serverSeed (Ed25519.publicKey serverSeed)
  IO.println s!"a certificate with no key: {stageOf s4}"
  -- QUIC: handshake bytes up to the limit at a level, and past it
  IO.println s!"100 bytes after the hello: {serverTakes (crypto 400 100)}"
  IO.println s!"bytes ending at {Quic.cryptoMost}: {serverTakes (crypto (Quic.cryptoMost - 100) 100)}"
  IO.println s!"bytes ending one past it: {serverTakes (crypto (Quic.cryptoMost - 99) 100)}"
  IO.println s!"bytes at the largest offset: {serverTakes (crypto 4611686018427387903 1)}"
