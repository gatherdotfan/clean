import Sys
import Encoding.Zstd

/-!
# Decoding a snapshot archive's Zstandard frames in processes of their own

Agave 4.4 and later write a snapshot archive as independent Zstandard frames of 32 MiB of tar each
(anza-xyz/agave snapshots/src/archive.rs, `ZSTD_FRAME_SIZE`), which can be decoded apart. With
`leansol snapshot --decoders K` the process that unpacks the archive walks it frame by frame
(`Zstd.frameEnd`: from the headers alone), hands whole frames to K decoder processes in turn, and passes
their output on in the order of the frames, so that what comes out is what one decoder makes of the stream.

The decoders take frames in turn (frame n goes to decoder n mod K), so at most K frames are out at once:
before frame n goes to its decoder, the output of frame n - K, which that decoder was given last, has been
passed on. A decoder that has decoded a frame waits until its output is taken; the others go on meanwhile.

A frame that is still not whole when more than `limit` bytes of it have come (one stream of a single frame,
as archives before Agave 4.4 are) is decoded here, as it arrives, as is anything that is not walked: there
the decoder says what is wrong, as one stream would.

What goes down a decoder's pipe: the length of a frame (8 bytes, little-endian), then the frame. What comes
back: the length of its output, then the output; or, if it is not valid, 2^63 + the length of why, then why.
-/

namespace SnapshotFrames

/-- Reads exactly `n` bytes from `fd`, or fewer if it ends first. -/
def readExactly (fd : UInt64) (n : Nat) : IO ByteArray := do
  let mut got := ByteArray.emptyWithCapacity n
  while got.size < n do
    let piece ← Sys.read fd (min (n - got.size) 1048576)
    if piece.size == 0 then
      break
    got := got ++ piece
  return got

def errorBit : UInt64 := 0x8000000000000000

/-- A decoder process: decodes each frame it is sent and sends its output back, until its input ends. -/
def decoder (input output : UInt64) (fresh : Zstd.Decoder) : IO Unit := do
  let mut d := fresh
  repeat
    let head ← readExactly input 8
    if head.size < 8 then
      break
    let n := (Wire.u64 head 0).toNat
    let frame ← readExactly input n
    if frame.size < n then
      break
    let (next, bytes) := d.feed frame
    d := next
    -- (the frame was walked to its end before it was sent, so one that is valid has ended)
    let why := if d.error != "" then d.error else if d.inFrame then "a frame does not end where its blocks say" else ""
    if why != "" then
      let text := why.toUTF8
      let _ ← Sys.writeFully output (Wire.putU64 (ByteArray.emptyWithCapacity 8) (errorBit ||| text.size.toUInt64))
      let _ ← Sys.writeFully output text
      break
    if !(← Sys.writeFully output (Wire.putU64 (ByteArray.emptyWithCapacity 8) bytes.size.toUInt64)) then
      break
    if !(← Sys.writeFully output bytes) then
      break

structure Frames where
  /-- where the output goes -/
  out : UInt64
  /-- each decoder's input (written here) and output (read here), and its process -/
  toDecoder : Array UInt64
  fromDecoder : Array UInt64
  pids : Array UInt64
  /-- input that is not yet a whole frame -/
  pending : ByteArray
  /-- frames sent to the decoders, and frames whose output has been passed on -/
  sent : UInt64
  done : UInt64
  /-- decodes here what is not sent: a frame of more than `limit` bytes, and what is not walked -/
  here : Zstd.Decoder
  /-- `here` is inside a frame, or met what is not walked: the input goes to it -/
  hereNow : Bool
  limit : Nat
  /-- output passed on; frames that made it (sent or decoded here), and the most one of them made -/
  written : UInt64
  frames : UInt64
  largest : UInt64
  /-- the archive is not valid Zstandard: why -/
  error : String
  /-- a decoder process could not be started or stopped early -/
  failed : String
  /-- `out` is not read any more -/
  broken : Bool

/-- Starts `count` decoder processes. `others`: descriptors this process holds that they must not (the
archive's source). `fresh`: the decoder each starts with (`Zstd.Decoder.create`, or `createNative`). -/
def Frames.start (count : Nat) (out : UInt64) (limit : Nat) (others : Array UInt64) (fresh : Zstd.Decoder) : IO Frames := do
  let mut f : Frames := ⟨out, #[], #[], #[], ByteArray.empty, 0, 0, fresh, false, limit, 0, 0, 0, "", "", false⟩
  while f.pids.size < count do
    let (fromHere, toChild) ← Sys.pipe
    let (fromChild, toHere) ← Sys.pipe
    Sys.setPipeSize toChild 1048576
    Sys.setPipeSize toHere 1048576
    let pid ← Sys.fork
    if pid == 0 then
      Sys.dieWithParent
      Sys.close toChild
      Sys.close fromChild
      Sys.close out
      -- (a decoder holds no other decoder's pipe: each must see its input end when this process closes it)
      for fd in f.toDecoder do
        Sys.close fd
      for fd in f.fromDecoder do
        Sys.close fd
      for fd in others do
        Sys.close fd
      decoder fromHere toHere fresh
      Sys.exit 0
    Sys.close fromHere
    Sys.close toHere
    if Sys.isErr pid then
      Sys.close toChild
      Sys.close fromChild
      return { f with failed := "cannot start a process to decode the archive" }
    f := { f with toDecoder := f.toDecoder.push toChild, fromDecoder := f.fromDecoder.push fromChild, pids := f.pids.push pid }
  return f

def Frames.ok (f : Frames) : Bool := f.error == "" && f.failed == "" && !f.broken

/-- Passes on the output of the oldest frame out (`done`), from the decoder it went to. -/
def Frames.takeOne (f0 : Frames) : IO Frames := do
  let mut f := f0
  let j := (f.done % (max f.fromDecoder.size 1).toUInt64).toNat
  if h : j < f.fromDecoder.size then
    let fd := f.fromDecoder[j]
    let head ← readExactly fd 8
    if head.size < 8 then
      return { f with failed := "a process decoding the archive stopped" }
    let n := Wire.u64 head 0
    if n &&& errorBit != 0 then
      let why ← readExactly fd (n &&& (errorBit - 1)).toNat
      return { f with error := String.fromUTF8! why, done := f.done + 1 }
    let mut left := n.toNat
    while left > 0 && f.ok do
      let piece ← Sys.read fd (min left 1048576)
      if piece.size == 0 then
        f := { f with failed := "a process decoding the archive stopped" }
      else
        left := left - piece.size
        if !(← Sys.writeFully f.out piece) then
          f := { f with broken := true }
        else
          f := { f with written := f.written + piece.size.toUInt64 }
    if f.ok then
      f := { f with done := f.done + 1, frames := f.frames + 1, largest := max f.largest n }
    return f
  return { f with failed := "no process decodes the archive" }

/-- Passes on the output of every frame out. -/
def Frames.takeAll (f0 : Frames) : IO Frames := do
  let mut f := f0
  while f.done < f.sent && f.ok do
    f ← f.takeOne
  return f

/-- Gives the decoder here more input, and passes its output on. Once it is between frames again (and
walked what it was given that far), what it holds goes back to being sent out. -/
def Frames.feedHere (f0 : Frames) (chunk : ByteArray) : IO Frames := do
  let mut f := f0
  let (d, bytes) := f.here.feed chunk
  if d.error != "" then
    -- (as one stream does: nothing of the piece that was not valid is passed on)
    return { f with here := d, error := d.error }
  if bytes.size != 0 then
    if !(← Sys.writeFully f.out bytes) then
      return { f with here := d, broken := true }
  f := { f with here := d, written := f.written + bytes.size.toUInt64 }
  if !d.inFrame then
    f := { f with hereNow := false, pending := d.pending, here := { d with pending := ByteArray.empty } }
  return f

/-- The frames that `pending` holds whole, sent out; whatever cannot be sent, to the decoder here. -/
def Frames.sendWhole (f0 : Frames) : IO Frames := do
  let mut f := f0
  let mut o := 0
  let mut going := true
  -- (each frame moves `o` on; the loop stops at the first that is not whole)
  while going && f.ok do
    let (kind, stop) := Zstd.frameEnd f.pending o
    if kind == 1 && stop > o then
      let count := f.toDecoder.size
      if f.sent - f.done >= count.toUInt64 then
        f ← f.takeOne
      let j := (f.sent % (max count 1).toUInt64).toNat
      if h : j < f.toDecoder.size then
        let fd := f.toDecoder[j]
        let frame := f.pending.extract o stop
        if (← Sys.writeFully fd (Wire.putU64 (ByteArray.emptyWithCapacity 8) frame.size.toUInt64)) &&
            (← Sys.writeFully fd frame) then
          f := { f with sent := f.sent + 1 }
        else
          f := { f with failed := "a process decoding the archive stopped" }
      else
        f := { f with failed := "no process decodes the archive" }
      o := stop
    else if kind == 2 && stop > o then
      o := stop
    else
      going := false
      if kind == 3 || f.pending.size - o > f.limit then
        -- decoded here, in order: after what is out
        f ← f.takeAll
        if f.ok then
          let rest := f.pending.extract o f.pending.size
          f := { f with pending := ByteArray.empty, hereNow := true }
          f ← f.feedHere rest
          o := 0
  if !f.hereNow then
    f := { f with pending := f.pending.extract o f.pending.size }
  return f

/-- Gives the archive's next bytes. Check `ok` afterwards. -/
def Frames.feed (f0 : Frames) (chunk : ByteArray) : IO Frames := do
  let mut f := f0
  if !f.ok then
    return f
  if f.hereNow then
    f ← f.feedHere chunk
    if f.hereNow || !f.ok then
      return f
  else
    f := { f with pending := f.pending ++ chunk }
  f.sendWhole

/-- The archive has ended: passes on what is out, and what is left decoded here (a frame cut short makes the
output of its whole blocks, as one stream does), and stops the decoders. -/
def Frames.finish (f0 : Frames) : IO Frames := do
  let mut f := f0
  if f.ok && !f.hereNow then
    f ← f.sendWhole
  f ← f.takeAll
  if f.ok && !f.hereNow && f.pending.size != 0 then
    let rest := f.pending
    f := { f with pending := ByteArray.empty, hereNow := true }
    f ← f.feedHere rest
  for fd in f.toDecoder do
    Sys.close fd
  for fd in f.fromDecoder do
    Sys.close fd
  for _ in f.pids do
    let _ ← Sys.waitChild
  return f

/-- Frames made, with those the decoder here ended. -/
def Frames.allFrames (f : Frames) : UInt64 := f.frames + f.here.frames
def Frames.mostOfOne (f : Frames) : UInt64 := max f.largest f.here.largest

end SnapshotFrames
