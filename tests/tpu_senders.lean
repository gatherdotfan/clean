import Net.Senders

/-! Where the TPU puts a new connection (`Senders.place`) and which it keeps (`Senders.keeps`): one still
without its handshake gives way, the earliest first, and is dropped after two seconds; one whose
handshake is done keeps its place. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def deliver (to : Quic.Conn) (mail : Array ByteArray) : Quic.Conn × Array ByteArray := Id.run do
  let mut c := to
  let mut back : Array ByteArray := Array.emptyWithCapacity 2
  for d in mail do
    let (after, answers) := c.receive d
    c := after
    for a in answers do
      back := back.push a
  return (c, back)

/-- A server's end of a connection: after the client's hello only, and with the handshake done. -/
def ends : Option (Quic.Conn × Quic.Conn) := Id.run do
  let clientSeed := key "a client"
  let serverSeed := key "the server"
  let (c0, hello) := Quic.connect (key "r1") (key "r2") ((key "id1").extract 0 8) ((key "id2").extract 0 8) clientSeed
    (Ed25519.publicKey clientSeed) "10.0.0.2.8009.sol" "solana-tpu"
  match Quic.acceptWith hello (key "r3") (key "r4") ((key "id3").extract 0 8) serverSeed (Ed25519.publicKey serverSeed) "solana-tpu" true with
  | none => return none
  | some s0 =>
    let (s1, m1) := deliver s0 #[hello]
    let (c1, m2) := deliver c0 m1
    let (s2, m3) := deliver s1 m2
    let (_, m4) := deliver c1 m3
    let (s3, _) := deliver s2 m4
    return some (s1, s3)

def where_ (p : Option Nat) : String :=
  match p with
  | none => "not taken"
  | some k => s!"at {k}"

def main : IO Unit := do
  match ends with
  | none => IO.println "no connection"
  | some (half, done) =>
    IO.println s!"handshake done: {half.established} after the hello, {done.established} at the end"
    let mut t : Array Sender := Array.emptyWithCapacity 8
    for k in [0:3] do
      t := t.push ⟨done, (k + 1).toUInt32, 8000, 0, 0⟩
    IO.println s!"three from other addresses, one from a new address: {where_ (Senders.place t 99)}"
    -- eight from one address: one of them still without its handshake gives way
    let mut a : Array Sender := Array.emptyWithCapacity 8
    for k in [0:8] do
      a := a.push ⟨if k == 5 then half else done, 7, (8000 + k).toUInt16, 0, k.toUInt64⟩
    IO.println s!"eight from one address, the sixth without its handshake; a ninth: {where_ (Senders.place a 7)}; from another address: {where_ (Senders.place a 8)}"
    let mut b : Array Sender := Array.emptyWithCapacity 8
    for k in [0:8] do
      b := b.push ⟨done, 7, (8000 + k).toUInt16, 0, 0⟩
    IO.println s!"eight from one address, all with their handshake; a ninth: {where_ (Senders.place b 7)}"
    -- a full table: the earliest opened of those without a handshake gives way
    let mut f : Array Sender := Array.emptyWithCapacity Senders.most
    for k in [0:Senders.most] do
      let opened : UInt64 := if k == 100 then 40 else if k == 700 then 30 else if k == 900 then 50 else 0
      f := f.push ⟨if k == 100 || k == 700 || k == 900 then half else done, (k + 1000).toUInt32, 8000, 60, opened⟩
    IO.println s!"{f.size} taken, three without their handshake (opened at 40, 30, 50); a new one: {where_ (Senders.place f 5)}"
    let mut g : Array Sender := Array.emptyWithCapacity Senders.most
    for k in [0:Senders.most] do
      g := g.push ⟨done, (k + 1000).toUInt32, 8000, 0, 0⟩
    IO.println s!"{g.size} taken, all with their handshake; a new one: {where_ (Senders.place g 5)}"
    -- which are kept
    let h0 : Sender := ⟨half, 1, 8000, 1000, 1000⟩
    let d0 : Sender := ⟨done, 1, 8000, 1000, 1000⟩
    IO.println s!"without its handshake, kept 1999 ms after it opened: {Senders.keeps h0 2999}; 2000 ms after: {Senders.keeps h0 3000}"
    IO.println s!"with its handshake, kept 29999 ms after last heard: {Senders.keeps d0 30999}; 30000 ms after: {Senders.keeps d0 31000}"
    IO.println s!"closed: {Senders.keeps { d0 with conn := { done with closed := true } } 1000}"
