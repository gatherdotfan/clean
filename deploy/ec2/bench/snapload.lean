import Sys
import Encoding.Zstd
import Encoding.Tar
import Solana.Snapshot
import Solana.Accounts

/-! Where the time of `leansol snapshot`'s parent process goes, stage by stage.

    snapload ARCHIVE [ROUNDS]

Reads the archive into memory, then streams it ROUNDS times (default 20) the way the parent does, in 1 MiB
chunks, once per stage, each stage doing all the work of the one before and one thing more:

  zstd     the Zstandard decoder alone
  rebuf    and joining what is left of the last round to the new output
  tar      and walking the tar headers and every account record (`Snapshot.stored`)
  route    and choosing each account's shard and copying it into that shard's outbox
  pipe     and writing the full outboxes to pipes that child processes drain

Prints each stage's best time of three passes, and the extra time of each over the one before. -/

def best (xs : Array UInt64) : UInt64 := Id.run do
  let mut m : UInt64 := 0xFFFFFFFFFFFFFFFF
  for x in xs do
    if x < m then
      m := x
  return m

/-- One pass. Returns the decompressed bytes and the accounts seen, as a check that every stage saw the same. -/
def pass (archive : ByteArray) (rounds stage workers : Nat) (pipes : Array UInt64) : IO (Nat × Nat) := do
  let mut total := 0
  let mut accounts := 0
  let mut outbox : Array ByteArray := Array.replicate workers (ByteArray.emptyWithCapacity 1200000)
  for _ in [0:rounds] do
    let mut d := Zstd.Decoder.create
    let mut buf := ByteArray.empty
    let mut o := 0
    let mut mode := 0
    let mut slot : UInt64 := 0
    let mut remaining := 0
    let mut skip := 0
    let mut at_ := 0
    while at_ < archive.size do
      let chunk := archive.extract at_ (at_ + 1048576)
      at_ := at_ + 1048576
      let (nextD, out) := d.feed chunk
      d := nextD
      total := total + out.size
      if stage == 0 then
        continue
      if o == buf.size then
        buf := out
      else if o == 0 then
        buf := buf ++ out
      else
        buf := buf.extract o buf.size ++ out
      o := 0
      if stage == 1 then
        o := buf.size
        continue
      let mut waiting := false
      while !waiting && o <= buf.size + 8 do
        if mode == 0 then
          if o + 512 > buf.size then
            waiting := true
          else
            let h := Tar.header buf o
            o := o + 512
            if h.kind == 0 || h.kind == 3 then
              o := buf.size
              waiting := true
            else if h.kind == 2 then
              mode := 3
              skip := Tar.padded h.size
            else
              match Snapshot.fileSlot h.name with
              | some s =>
                mode := 1
                slot := s
                remaining := h.size
                skip := Tar.padded h.size - h.size
              | none =>
                mode := 3
                skip := Tar.padded h.size
        else if mode == 1 then
          let fileEnd := o + min remaining (buf.size + 8)
          let limit := if fileEnd < buf.size then fileEnd else buf.size
          let a := Snapshot.stored buf o limit
          if a.ok then
            accounts := accounts + 1
            if stage >= 3 then
              let w := Accounts.shardOf buf a.pubkey workers
              if hw : w < outbox.size then
                let pending := outbox[w]
                outbox := outbox.set w ByteArray.empty
                let mut grown := Wire.putU64 pending slot
                grown := buf.copySlice o grown grown.size ((a.data.toUInt64 + a.dataLen.toUInt64).toNat - o)
                if grown.size >= 1048576 then
                  if stage >= 4 then
                    if h : w < pipes.size then
                      let _ ← Sys.writeFully pipes[w] grown
                  grown := ByteArray.emptyWithCapacity 1200000
                outbox := outbox.set! w grown
            let stop := if a.next < fileEnd then a.next else fileEnd
            remaining := remaining - (stop - o)
            o := stop
          else if limit == fileEnd then
            o := fileEnd
            remaining := 0
          else
            waiting := true
          if remaining == 0 && !waiting then
            mode := 3
        else
          let step := if buf.size - o < skip then buf.size - o else skip
          o := o + step
          skip := skip - step
          if skip == 0 then
            mode := 0
          else
            waiting := true
  return (total, accounts)

def main : IO Unit := do
  let path ← Sys.arg 1
  let rounds := if (← Sys.argc) > 2 then (← Sys.arg 2).toNat! else 20
  let archive ← IO.FS.readBinFile path
  let workers := 16
  -- pipes to children that read and discard, as the workers would read
  let mut pipes : Array UInt64 := #[]
  let mut readEnds : Array UInt64 := #[]
  for _ in [0:workers] do
    let (r, w) ← Sys.pipe
    Sys.setPipeSize w 1048576
    pipes := pipes.push w
    readEnds := readEnds.push r
  for k in [0:workers] do
    let pid ← Sys.fork
    if pid == 0 then
      Sys.dieWithParent
      for w in pipes do
        Sys.close w
      let r := readEnds[k]!
      repeat
        let got ← Sys.read r 1048576
        if got.size == 0 then
          break
      Sys.exit 0
  let names := #["zstd", "rebuf", "tar", "route", "pipe"]
  let mut times : Array UInt64 := #[]
  let mut unpacked := 0
  let mut accounts := 0
  for stage in [0:5] do
    let mut ts : Array UInt64 := #[]
    for _ in [0:3] do
      let t0 ← Sys.nowUs
      let (n, accts) ← pass archive rounds stage workers pipes
      let t1 ← Sys.nowUs
      ts := ts.push (t1 - t0)
      unpacked := n
      if stage >= 2 then
        accounts := accts
    times := times.push (best ts)
  IO.println s!"archive {archive.size} bytes, unpacked {unpacked / rounds} bytes and {accounts / rounds} accounts a round, {rounds} rounds"
  let mut before : UInt64 := 0
  for i in [0:5] do
    let t := times[i]!
    let mbs := if t == 0 then 0 else unpacked.toUInt64 / t
    -- (a stage can come out a little faster than the one before it: the passes vary that much)
    let extra := if t >= before then s!"+{(t - before) / 1000}" else s!"-{(before - t) / 1000}"
    IO.println s!"{names[i]!}  {t / 1000} ms  ({mbs} MB/s unpacked)  {extra} ms"
    before := t
