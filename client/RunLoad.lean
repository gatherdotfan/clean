import Net.Quic
import Solana.Transaction
import RunBlock

/-!
# `leansol load`: transactions at a steady rate, on loopback only

A load for the private cluster of `deploy/local/cluster.sh`, to see what this client does with transactions
as a leader. It makes `--accounts` payers from the key `--payer` gives (the cluster's faucet), funds each
through the validator's RPC, then sends transfers among them at `--rate` a second for `--seconds`: each one
to this node's TPU (`--tpu`, over QUIC, one transaction a stream, as wallets send them) and, with `--rpc`,
the same one to the validator's RPC (`sendTransaction`), which passes it to the leaders as Agave does. Each
transfer sets its compute-unit limit (1,000) and a price drawn at random (up to `--price` micro-lamports a
unit), so blocks are ranked by fee. Every address it talks to must be 127.x.x.x: it refuses any other.

Nothing it sends is sent again if lost, so it is for loopback, where nothing is lost unless a socket
overflows; the TPU tile's counters say how many came.
-/

namespace RunLoad

def usage : String :=
  "usage: leansol load --payer FILE --tpu 127.0.0.1:PORT [--rpc 127.0.0.1:PORT] [options]\n" ++
  "  --payer FILE      the 32-byte key that funds the payers (the local cluster's faucet)\n" ++
  "  --tpu IP:PORT     this node's TPU (QUIC, solana-tpu); loopback only\n" ++
  "  --rpc IP:PORT     a validator's JSON-RPC: blockhashes, funding, and each transaction sent there too\n" ++
  "  --accounts N      payers (default 64), each funded with --fund lamports (default 1,000,000,000)\n" ++
  "  --rate N          transactions a second (default 1000)\n" ++
  "  --seconds N       how long (default 60)\n" ++
  "  --price N         the most micro-lamports a unit offered (default 10000)\n" ++
  "  --streams N       the streams the TPU grants at first (default 128, the TPU tile's)\n" ++
  "  --rpc-send 0      with --rpc: blockhashes and funding only, each transaction to the TPU alone\n"

def loopback (ip : UInt32) : Bool := ip >>> 24 == 127

/-- A JSON-RPC call over plain HTTP: the body of the answer, or empty. -/
def post (ip : UInt32) (port : UInt16) (body : String) : IO ByteArray := do
  let fd ← Sys.tcpSocket
  let deadline := (← Sys.nowUs) + 5000000
  Sys.setTimeout fd 20 2000
  Sys.setTimeout fd 21 2000
  if Sys.isErr (← Sys.connect fd ip port) then
    Sys.close fd
    return ByteArray.empty
  let b := body.toUTF8
  let head := s!"POST / HTTP/1.0\r\nHost: leansol\r\nContent-Type: application/json\r\nContent-Length: {b.size}\r\n\r\n".toUTF8
  if !(← Sys.sendAllBy fd (head ++ b) deadline) then
    Sys.close fd
    return ByteArray.empty
  let mut all := ByteArray.emptyWithCapacity 65536
  repeat
    if (← Sys.nowUs) >= deadline || all.size > 16777216 then
      Sys.close fd
      return ByteArray.empty
    let chunk := Sys.scratch 65536
    let n ← Sys.syscall 0 fd (Unsafe.addr chunk + 24) 65536 0 0 0
    if Sys.isErr n then
      if Sys.errno n == 4 then continue
      Sys.close fd
      return ByteArray.empty
    if n == 0 then break
    all := all ++ (← Sys.setSize chunk n)
  Sys.close fd
  return RunBlock.httpBody all

def blockhash (ip : UInt32) (port : UInt16) : IO ByteArray := do
  let b ← post ip port "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"getLatestBlockhash\",\"params\":[{\"commitment\":\"processed\"}]}"
  let h := Base58.decode (RunBlock.jsonField b "blockhash" 0)
  return if h.size == 32 then h else ByteArray.empty

def balance (ip : UInt32) (port : UInt16) (key : ByteArray) : IO UInt64 := do
  let b ← post ip port s!"\{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"getBalance\",\"params\":[\"{Base58.encode key}\",\{\"commitment\":\"processed\"}]}"
  let at_ := RunBlock.findAt b "\"value\"".toUTF8 0
  return RunBlock.number (RunBlock.jsonField b "value" at_)

/-- `sendTransaction` for each, in one batch; how many the validator took. -/
def sendAll (ip : UInt32) (port : UInt16) (txs : Array ByteArray) : IO Nat := do
  if txs.size == 0 then
    return 0
  let mut body := "["
  let mut k := 0
  for tx in txs do
    body := body ++ (if k == 0 then "" else ",") ++ s!"\{\"jsonrpc\":\"2.0\",\"id\":{k},\"method\":\"sendTransaction\",\"params\":[\"{Base64.encode tx}\",\{\"encoding\":\"base64\",\"skipPreflight\":true}]}"
    k := k + 1
  let b ← post ip port (body ++ "]")
  let mut n := 0
  let mut at_ := RunBlock.findAt b "\"result\"".toUTF8 0
  while at_ < b.size do
    n := n + 1
    at_ := RunBlock.findAt b "\"result\"".toUTF8 (at_ + 8)
  return n

def u32le (v : UInt64) : ByteArray := ((((ByteArray.emptyWithCapacity 4).push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8
def u64le (v : UInt64) : ByteArray := u32le v ++ u32le (v >>> 32)

/-- A transfer of `lamports` from `seed` (public key `from_`) to `to`, with a limit of 1,000 units at `price`:
a legacy message written out (one signer; `from_` and `to` written, the system and compute-budget programs
read), and signed. -/
def transfer (seed from_ to blockhash : ByteArray) (lamports price : UInt64) : ByteArray :=
  let header := ((((ByteArray.emptyWithCapacity 300).push 1).push 0).push 2).push 4
  let keys := header ++ from_ ++ to ++ Sbpf.systemProgram ++ Sbpf.computeBudgetProgram ++ blockhash
  let limit := (((((ByteArray.emptyWithCapacity 8).push 3).push 0).push 5).push 2) ++ u32le 1000
  let fee := (((((ByteArray.emptyWithCapacity 12).push 3).push 0).push 9).push 3) ++ u64le price
  let move := (((((((ByteArray.emptyWithCapacity 16).push 2).push 2).push 0).push 1).push 12) ++ u32le 2) ++ u64le lamports
  let message := (keys.push 3) ++ limit ++ fee ++ move
  ((ByteArray.emptyWithCapacity 400).push 1) ++ Ed25519.sign seed from_ message ++ message

def main : IO Unit := do
  let args ← RunProgram.args
  let mut payerFile := ""
  let mut tpu := ""
  let mut rpc := ""
  let mut accounts : UInt64 := 64
  let mut fund : UInt64 := 1000000000
  let mut rate : UInt64 := 1000
  let mut seconds : UInt64 := 60
  let mut priceMost : UInt64 := 10000
  let mut streams : UInt64 := 128
  let mut rpcSend := true
  let mut i := 2
  while i < args.size do
    let a := RunProgram.part args i
    let v := RunProgram.part args (i + 1)
    i := i + 2
    if a == "--payer" then payerFile := v
    else if a == "--tpu" then tpu := v
    else if a == "--rpc" then rpc := v
    else if a == "--accounts" then accounts := RunBlock.number v
    else if a == "--fund" then fund := RunBlock.number v
    else if a == "--rate" then rate := RunBlock.number v
    else if a == "--seconds" then seconds := RunBlock.number v
    else if a == "--price" then priceMost := RunBlock.number v
    else if a == "--streams" then streams := RunBlock.number v
    else if a == "--rpc-send" then rpcSend := v != "0"
    else
      IO.eprint usage
      return
  let seed ← Sys.readFile payerFile 64
  let (tip, tport) := RunBlock.parseAddr tpu
  let (rip, rport) := RunBlock.parseAddr rpc
  if seed.size != 32 || tport == 0 || accounts < 2 || rate == 0 then
    IO.eprint usage
    return
  if !loopback tip || (rport != 0 && !loopback rip) then
    IO.eprintln "leansol load: every address must be 127.x.x.x (loopback): refusing"
    return
  let faucet := Ed25519.publicKey seed
  -- the payers, from the faucet's key: the same ones every run
  let mut seeds : Array ByteArray := Array.emptyWithCapacity accounts.toNat
  let mut keys : Array ByteArray := Array.emptyWithCapacity accounts.toNat
  for k in [0:accounts.toNat] do
    let s := Sha256.hash (seed ++ s!"leansol load {k}".toUTF8)
    seeds := seeds.push s
    keys := keys.push (Ed25519.publicKey s)
  let mut hash ← if rport != 0 then blockhash rip rport else pure ByteArray.empty
  if hash.size != 32 then
    IO.eprintln s!"leansol load: no blockhash from {rpc}"
    return
  -- funded through the RPC, those not funded yet
  let mut funding : Array ByteArray := Array.emptyWithCapacity accounts.toNat
  for hk : k in [0:keys.size] do
    if (← balance rip rport keys[k]) < fund / 2 then
      funding := funding.push (transfer seed faucet keys[k] hash fund 0)
  if funding.size != 0 then
    -- (in batches of 50: Agave's RPC takes requests of at most 50 KiB)
    let mut took : UInt64 := 0
    let mut batch : Array ByteArray := Array.emptyWithCapacity 50
    for tx in funding do
      batch := batch.push tx
      if batch.size >= 50 then
        took := took + (← sendAll rip rport batch).toUInt64
        batch := Array.emptyWithCapacity 50
    took := took + (← sendAll rip rport batch).toUInt64
    IO.println s!"funding {funding.size} payers ({took} taken by the RPC)"
    let mut waited := 0
    let last := if h : 0 < keys.size then keys[keys.size - 1] else ByteArray.empty
    while waited < 60 && (← balance rip rport last) < fund / 2 do
      IO.sleep 500
      waited := waited + 1
  IO.println s!"{accounts} payers funded; sending {rate} a second for {seconds} s to {tpu}{if rport != 0 && rpcSend then s!" and {rpc}" else ""}"
  -- the connection to the TPU
  let sock ← Sys.udpSocket
  let _ ← Sys.bind sock 0x7F000001 0
  Sys.setRecvBuffer sock 0x1000000
  let fresh ← IO.getRandomBytes 112
  let (first, hello) := Quic.connect (fresh.extract 0 32) (fresh.extract 32 64) (fresh.extract 64 72) (fresh.extract 72 80) (fresh.extract 80 112) (Ed25519.publicKey (fresh.extract 80 112)) s!"{Ip.toString tip}.{tport}.sol" "solana-tpu"
  let mut c := { first with streamLimit := streams, dataLimit := 8388608 }
  let _ ← Sys.sendTo sock tip tport hello
  let opened ← Sys.monoMs
  let mut last := opened
  while !c.established && !c.closed && (← Sys.monoMs) - opened < 5000 do
    let got ← Sys.recvFromWith sock 2048 0x40
    let now ← Sys.monoMs
    let mut out : Array ByteArray := Array.emptyWithCapacity 0
    if got.data.size != 0 then
      let (after, answers) := c.receive got.data
      c := after
      out := answers
      last := now
    else if now - last > 300 then
      let (after, answers) := c.again
      c := after
      out := answers
      last := now
    else
      IO.sleep 1
    for d in out do
      let _ ← Sys.sendTo sock tip tport d
  if !c.established then
    IO.eprintln s!"leansol load: no connection to the TPU at {tpu}{if c.error != "" then s!": {c.error}" else ""}"
    return
  IO.println s!"connected to the TPU in {(← Sys.monoMs) - opened} ms"
  let started ← Sys.monoMs
  let mut made : UInt64 := 0
  let mut sentTpu : UInt64 := 0
  let mut held : Array ByteArray := Array.emptyWithCapacity 1024
  let mut tookRpc : UInt64 := 0
  let mut toRpc : Array ByteArray := Array.emptyWithCapacity 256
  let mut hashAt := started
  let mut tickAt := started
  let mut saidAt := started
  let mut signUs : UInt64 := 0
  let mut rng := Wire.u64 (Sha256.hash fresh) 0
  repeat
    let now ← Sys.monoMs
    if now - started >= 1000 * seconds || c.closed then
      break
    -- what the server sent: acknowledgements, and more streams and bytes granted
    for _ in [0:64] do
      let got ← Sys.recvFromWith sock 2048 0x40
      if got.data.size == 0 then
        break
      let (after, answers) := c.receive got.data
      c := after
      for d in answers do
        let _ ← Sys.sendTo sock tip tport d
    if now - hashAt >= 2000 && rport != 0 then
      let h ← blockhash rip rport
      if h.size == 32 then
        hash := h
      hashAt := now
    if now - tickAt >= 20 then
      tickAt := now
      let (after, answers) := c.tick
      c := after
      for d in answers do
        let _ ← Sys.sendTo sock tip tport d
    -- the transactions due by now
    let due := rate * (now - started) / 1000
    let signFrom ← Sys.nowUs
    while made < due && held.size < 4096 do
      let k := (made % accounts).toNat
      let from_ := if h : k < keys.size then keys[k] else ByteArray.empty
      let s := if h : k < seeds.size then seeds[k] else ByteArray.empty
      let to := if h : (k + 1) % keys.size < keys.size then keys[(k + 1) % keys.size] else ByteArray.empty
      rng := rng * 6364136223846793005 + 1442695040888963407
      let tx := transfer s from_ to hash (1000 + made) ((rng >>> 33) % (priceMost + 1))
      held := held.push tx
      if rport != 0 && rpcSend then
        toRpc := toRpc.push tx
      made := made + 1
    signUs := signUs + ((← Sys.nowUs) - signFrom)
    if held.size != 0 then
      let (after, packets, n) := c.sendStreams held
      c := after
      for d in packets do
        let _ ← Sys.sendTo sock tip tport d
      sentTpu := sentTpu + n.toUInt64
      let mut rest : Array ByteArray := Array.emptyWithCapacity 1024
      for hk : k in [n:held.size] do
        rest := rest.push held[k]
      held := rest
    if toRpc.size >= 50 || (toRpc.size != 0 && now - tickAt == 0) then
      tookRpc := tookRpc + (← sendAll rip rport toRpc).toUInt64
      toRpc := Array.emptyWithCapacity 256
    if now - saidAt >= 1000 then
      saidAt := now
      IO.println s!"{(now - started) / 1000} s: {made} made ({signUs / (max made 1)} us each), {sentTpu} sent to the TPU ({held.size} waiting for streams granted, {c.streamLimit} so far), {tookRpc} taken by the RPC"
    if made >= due then
      IO.sleep 1
  let (_, bye) := c.goodbye
  let _ ← Sys.sendTo sock tip tport bye
  IO.println s!"done: {made} made in {((← Sys.monoMs) - started) / 1000} s, {sentTpu} sent to the TPU, {tookRpc} taken by the RPC{if c.closed then s!"; the connection closed: {c.error}" else ""}"

end RunLoad
