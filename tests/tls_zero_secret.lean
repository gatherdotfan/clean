import Net.Tls

/-! A key share of low order (here the point 0) makes the X25519 shared secret all zeros, from which
anyone could derive the handshake's keys: RFC 8446 7.4.2 says the handshake must end. On both sides. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

/-- `m` with the 32 bytes of `old` (found in it) replaced by zeros. -/
def zeroed (m old : ByteArray) : ByteArray := Id.run do
  for o in [0:m.size] do
    if o + 32 <= m.size && Fast.sameAt m o old 0 32 then
      return m.extract 0 o ++ Fast.pushZeros ByteArray.empty 32 ++ m.extract (o + 32) m.size
  return m

/-- A server's hello choosing X25519, with `share` as its key share. -/
def serverHello (share : ByteArray) : ByteArray :=
  Tls.message 2 (Tls.be16 ByteArray.empty 0x0303 ++ key "server random" ++ (ByteArray.empty.push 0)
    ++ Tls.be16 ByteArray.empty 0x1301 ++ (ByteArray.empty.push 0)
    ++ Tls.framed 2 (Tls.extension 51 (Tls.be16 ByteArray.empty 0x001d ++ Tls.framed 2 share)))

def stageOf (s : Tls.Session) : String := if s.stage == 9 then s!"failed ({s.error})" else s!"stage {s.stage}"

def main : IO Unit := do
  let seed := key "the server"
  let (client, hello) := Tls.hello (key "r1") (key "r2") "10.0.0.2.8009.sol" "solana-tpu" ByteArray.empty
  -- the server: a client's hello as it is, and with its key share made 0
  let server := Tls.session true (key "r3") (key "r4") "solana-tpu" ByteArray.empty
  let (s1, _, _) := server.take hello seed (Ed25519.publicKey seed)
  let (s2, _, _) := server.take (zeroed hello (X25519.public_ (key "r2"))) seed (Ed25519.publicKey seed)
  IO.println s!"server, a client's share: {stageOf s1}; a share of 0: {stageOf s2}"
  -- the client: a server's hello with a share of its own, and with 0
  let (c1, _, _) := client.take (serverHello (X25519.public_ (key "server secret"))) seed (Ed25519.publicKey seed)
  let (c2, _, _) := client.take (serverHello (Fast.pushZeros ByteArray.empty 32)) seed (Ed25519.publicKey seed)
  IO.println s!"client, a server's share: {stageOf c1}; a share of 0: {stageOf c2}"
