import Solana.Wire
import Encoding.Base64
import Encoding.ZstdCode

/-!
# Zstandard decompression

Solana snapshots are tar archives compressed with Zstandard, over a hundred
gigabytes of them, so this decoder is a stream: feed it input in pieces of
any size, and it returns the output each piece completes.

The format (RFC 8878), in brief. A *frame* is a header and a sequence of
*blocks* of at most 128 KiB. A block is raw bytes, one byte repeated, or
compressed. A compressed block has two parts:

* **literals**: bytes that are simply stored, usually Huffman-coded;
* **sequences**: instructions of the form "copy `l` literals, then copy `m`
  bytes from `o` bytes back in the output". The three numbers are coded with
  three FSE tables (a table-driven form of arithmetic coding), their low
  bits written out plainly.

Huffman and FSE streams are written backwards: the decoder starts at the
last byte, whose highest set bit marks the end, and reads towards the start.

Output is also kept in a ring the size of the frame's window, since a copy
may reach back that far, across blocks.
-/

namespace Zstd

-- ------------------------------------------------------------ bit streams

/-- A stream read backwards from its last byte. `hold` has the next bits at
its top, `count` of them valid; `at_` is the next byte to load, moving down
to `start`. Bits asked for beyond the stream's start read as zero, and set
`over`. -/
structure Back where
  hold : UInt64
  count : Nat
  at_ : Nat
  start : Nat
  over : Bool
  deriving Inhabited

def Back.refill (r : Back) (b : ByteArray) : Back := Id.run do
  let mut hold := r.hold
  let mut count := r.count
  let mut at_ := r.at_
  while count <= 56 && at_ > r.start do
    at_ := at_ - 1
    hold := hold ||| (Wire.u8 b at_ <<< (56 - count).toUInt64)
    count := count + 8
  return { r with hold := hold, count := count, at_ := at_ }

/-- Opens the stream `b[start, stop)`: skips the padding and the end mark in its last byte. -/
def Back.init (b : ByteArray) (start stop : Nat) : Back := Id.run do
  if h : start < stop ∧ stop ≤ b.size then
    let last := b[stop - 1]
    if last != 0 then
      let mut high := 7
      while (last >>> high.toUInt8) &&& 1 == 0 do
        high := high - 1
      -- the bits below the end mark are the first to be read
      let r : Back := ⟨if high == 0 then 0 else last.toUInt64 <<< (64 - high).toUInt64, high, stop - 1, start, false⟩
      return r.refill b
  return ⟨0, 0, start, start, true⟩

/-- The next `n` bits (`n` ≤ 32) without consuming them. -/
@[inline] def Back.peek (r : Back) (n : Nat) : UInt32 :=
  if n == 0 then 0 else (r.hold >>> (64 - n).toUInt64).toUInt32

def Back.skip (r : Back) (b : ByteArray) (n : Nat) : Back :=
  if n <= r.count then
    let next := { r with hold := r.hold <<< n.toUInt64, count := r.count - n }
    if next.count <= 32 then next.refill b else next
  else
    { r with hold := 0, count := 0, over := true }

/-- True when exactly every bit of the stream has been read. -/
def Back.finished (r : Back) : Bool := r.count == 0 && r.at_ == r.start && !r.over

/-- `n` bits (at most 56) starting `bit` bits into `b`, least significant first. -/
def bitsAt (b : ByteArray) (bit n : Nat) : UInt64 :=
  if n == 0 then 0
  else (Wire.u64 b (bit / 8) >>> (bit % 8).toUInt64) &&& (((1 : UInt64) <<< n.toUInt64) - 1)

/-- The low `n` bits of `x` (`n` < 64). -/
@[inline] def low (x n : UInt64) : UInt64 := x &&& (((1 : UInt64) <<< n) - 1)

/-- `out` with `byte` appended `n` times, eight at a time. -/
def repeated (out : ByteArray) (byte : UInt8) (n : Nat) : ByteArray := Id.run do
  let eight := byte.toUInt64 * 0x0101010101010101
  let mut o := out
  for _ in [0:n / 8] do
    o := Fast.push64 o eight
  for _ in [0:n % 8] do
    o := o.push byte
  return o

/-- Position of the highest set bit of a non-zero number. -/
def highBit (x : Nat) : Nat := Id.run do
  let mut n : UInt8 := 0
  let mut v := x
  while v > 1 do
    v := v / 2
    n := n + 1
  return n.toNat

-- -------------------------------------------------------------------- FSE

/-- An FSE decoding table of `2 ^ log` states, `log` at most 9: each gives a symbol, a number
of bits to read, and the base those bits are added to for the next state, in one number (see
`symbolOf`). Every table has room for 512 states, so that a state taken modulo 512 is always one
of its entries. -/
structure Table where
  log : Nat
  entry : Vector UInt64 512
  deriving Inhabited

/-- An entry holds the symbol from bit 40, the number of bits to read in bits 32 to 39, and the base in the low 32. -/
@[inline] def symbolOf (e : UInt64) : Nat := (e >>> 40).toNat
@[inline] def bitsOf (e : UInt64) : Nat := ((e >>> 32) &&& 0xFF).toNat
@[inline] def baseOf (e : UInt64) : UInt64 := e &&& 0xFFFFFFFF

def noTable : Table := ⟨0, Vector.replicate 512 0⟩

theorem state_lt (s : Nat) : s % 512 < 512 := Nat.mod_lt _ (by decide)

/-- Builds the decoding table from normalised counts (`0xFFFF` stands for
"less than one": such a symbol gets a single state, at the end). -/
def buildTable (counts : Array UInt16) (log : Nat) : Table := Id.run do
  let size := 512 >>> (9 - log)
  -- (never: a table has from 1 to 512 states, 2 ^ log, and at most 256 symbols)
  if h : counts.size ≤ 256 ∧ log ≤ 9 ∧ size ≠ 0 then
    let mut symbol : Vector UInt8 512 := Vector.replicate 512 0
    let mut next : Vector UInt64 256 := Vector.replicate 256 0
    let mut high := size - 1
    for hc : s in [0:counts.size] do
      have hs : s < 256 := Nat.lt_of_lt_of_le hc.upper h.1
      if counts[s]'hc.upper == 0xFFFF then
        symbol := symbol.set (high % 512) s.toUInt8 (state_lt high)
        high := high - 1
        next := next.set s 1 hs
      else
        next := next.set s (counts[s]'hc.upper).toUInt64 hs
    -- spread the symbols over the states with a step that visits every state once
    let step := ((size >>> 1) + (size >>> 3) + 3).toUInt32
    let mut position : UInt32 := 0
    for h : s in [0:counts.size] do
      if counts[s]'h.upper != 0xFFFF then
        for _ in [0:(counts[s]'h.upper).toNat] do
          while position.toNat > high do
            position := (position + step) % size.toUInt32
          symbol := symbol.set (position.toNat % 512) s.toUInt8 (state_lt _)
          position := (position + step) % size.toUInt32
    let mut entry : Vector UInt64 512 := Vector.replicate 512 0
    for h : u in [0:size] do
      have hu : u < 512 := Nat.lt_of_lt_of_le h.upper (Nat.shiftRight_le _ _)
      let s := symbol[u]'hu
      let state := next[s.toNat]'s.toNat_lt
      next := next.set s.toNat (state + 1) s.toNat_lt
      let n := log - highBit state.toNat
      -- (a state shifted by its bits is at least `size`)
      entry := entry.set u (((state <<< n.toUInt64) - size.toUInt64) ||| (n.toUInt64 <<< 32) ||| (s.toUInt64 <<< 40)) hu
    return ⟨log, entry⟩
  else
    return noTable

/-- A table with a single state that always gives `symbol` and reads no bits. -/
def rleTable (symbol : UInt8) : Table := { noTable with entry := noTable.entry.set 0 (symbol.toUInt64 <<< 40) }

/-- Reads the description of an FSE table: its size, then each symbol's
normalised count in a variable number of bits. Returns the table and the
offset just past the description, or `Wire.bad`. -/
def readTable (b : ByteArray) (start stop maxLog maxSymbol : Nat) : Table × Nat := Id.run do
  if start >= stop then
    return (noTable, Wire.bad)
  let log := ((Wire.u8 b start).toNat &&& 15) + 5
  if log > maxLog then
    return (noTable, Wire.bad)
  let mut bit := start * 8 + 4
  let mut remaining := (1 <<< log) + 1
  let mut threshold := 1 <<< log
  let mut width := log + 1
  let mut counts : Array UInt16 := Array.emptyWithCapacity 64
  let mut previousZero := false
  -- (a description that runs past `stop` is refused: it is read only as far as that)
  while remaining > 1 && counts.size <= maxSymbol && bit <= stop * 8 do
    if previousZero then
      -- after a zero: how many more zeros follow, two bits at a time
      let mut again := true
      while again && bit <= stop * 8 do
        let n := (bitsAt b bit 2).toNat
        bit := bit + 2
        for _ in [0:n] do
          counts := counts.push 0
        again := n == 3
      previousZero := false
    else
      let max := 2 * threshold - 1 - remaining
      let low := (bitsAt b bit (width - 1)).toNat
      let mut value := 0
      if low < max then
        value := low
        bit := bit + width - 1
      else
        value := (bitsAt b bit width).toNat
        if value >= threshold then
          value := value - max
        bit := bit + width
      -- the value is the count plus one; zero means "less than one"
      if value == 0 then
        counts := counts.push 0xFFFF
        remaining := remaining - 1
      else
        counts := counts.push (value - 1).toUInt16
        if value - 1 > remaining then
          return (noTable, Wire.bad)
        remaining := remaining - (value - 1)
        previousZero := value == 1
      while remaining < threshold && threshold > 1 do
        width := width - 1
        threshold := threshold / 2
  if remaining != 1 || counts.size > maxSymbol + 1 || bit > stop * 8 then
    return (noTable, Wire.bad)
  return (buildTable counts log, (bit + 7) / 8)

-- The tables used when a block does not bring its own.
def defaultLiteralLengths : Table :=
  buildTable #[4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 1, 1, 1, 1, 1,
    0xFFFF, 0xFFFF, 0xFFFF, 0xFFFF] 6
def defaultMatchLengths : Table :=
  buildTable #[1, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0xFFFF, 0xFFFF, 0xFFFF, 0xFFFF, 0xFFFF, 0xFFFF, 0xFFFF] 6
def defaultOffsets : Table :=
  buildTable #[1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0xFFFF, 0xFFFF, 0xFFFF,
    0xFFFF, 0xFFFF] 5

-- What the codes for literal lengths and match lengths stand for: a base value and a number of extra bits.
def literalBase : Vector UInt32 36 := #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 28,
  32, 40, 48, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536]
def literalBits : Vector UInt32 36 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 3, 3, 4, 6,
  7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
def matchBase : Vector UInt32 53 := #v[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
  25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 39, 41, 43, 47, 51, 59, 67, 83, 99, 131, 259, 515, 1027, 2051, 4099,
  8195, 16387, 32771, 65539]
def matchBits : Vector UInt32 53 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

-- ---------------------------------------------------------------- Huffman

/-- A Huffman decoding table: looking at the next `log` bits (at most 11) gives a symbol and how many
of them it used. Every table has room for 2048 codes, as many as the largest has. -/
structure Huffman where
  log : Nat
  symbol : ByteArray
  bits : ByteArray
  deriving Inhabited

def noHuffman : Huffman := ⟨0, Fast.zeroed 2048 2048, Fast.zeroed 2048 2048⟩

/-- Builds the table from the symbols' weights (0 = absent; a larger weight is a shorter code).
The last symbol's weight is not stored: it is whatever completes the code. -/
def buildHuffman (stored : ByteArray) : Huffman := Id.run do
  let mut sum : UInt32 := 0
  for w in stored do
    if w > 11 then
      return noHuffman
    if w != 0 then
      sum := sum + (1 <<< (w - 1).toUInt32)
  let log := highBit sum.toNat + 1
  if sum == 0 || stored.size > 255 || log > 11 then
    return noHuffman
  let rest := ((1 : UInt32) <<< log.toUInt32) - sum
  -- what is left must be a power of two: that is the last symbol's share
  if rest == 0 || rest &&& (rest - 1) != 0 then
    return noHuffman
  let weights := stored.push (highBit rest.toNat + 1).toUInt8
  -- the codes of each weight in turn, lightest (longest codes) first, each symbol's together
  let mut symbol := ByteArray.emptyWithCapacity 2048
  let mut bits := ByteArray.emptyWithCapacity 2048
  for w in [1:log + 1] do
    let length := ((1 : UInt32) <<< (w - 1).toUInt32).toNat
    for h : s in [0:weights.size] do
      if (weights[s]'h.upper).toNat == w then
        for _ in [0:length] do
          symbol := symbol.push s.toUInt8
          bits := bits.push (log + 1 - w).toUInt8
  return ⟨log, Fast.pushZeros symbol (2048 - symbol.size), Fast.pushZeros bits (2048 - bits.size)⟩

/-- Reads a Huffman tree description at `start`. Returns the table and the offset past it, or `Wire.bad`. -/
def readHuffman (b : ByteArray) (start stop : Nat) : Huffman × Nat := Id.run do
  if start >= stop then
    return (noHuffman, Wire.bad)
  let header := (Wire.u8 b start).toNat
  let mut weights := ByteArray.emptyWithCapacity 256
  let mut next := start + 1
  if header >= 128 then
    -- the weights themselves, four bits each
    let n := header - 127
    next := start + 1 + (n + 1) / 2
    if next > stop then
      return (noHuffman, Wire.bad)
    for i in [0:(n + 1) / 2] do
      let byte := (Wire.u8 b (start + 1 + i)).toUInt8
      weights := weights.push (byte >>> 4)
      if 2 * i + 1 < n then
        weights := weights.push (byte &&& 15)
  else
    -- the weights FSE-coded: a table, then two states taking turns over one backward stream
    next := start + 1 + header
    if next > stop then
      return (noHuffman, Wire.bad)
    let (table, body) := readTable b (start + 1) next 6 255
    if !(Wire.ok body) || body > next then
      return (noHuffman, Wire.bad)
    let mut r := Back.init b body next
    let mut s1 := (r.peek table.log).toNat
    r := r.skip b table.log
    let mut s2 := (r.peek table.log).toNat
    r := r.skip b table.log
    let mut going := !r.over
    while going && weights.size < 255 do
      -- (the table's states are below 512)
      let a := table.entry[s1 % 512]'(state_lt s1)
      let c := table.entry[s2 % 512]'(state_lt s2)
      weights := weights.push (symbolOf a).toUInt8
      let n1 := bitsOf a
      if n1 > r.count && r.at_ == r.start then
        -- the stream is used up: the other state still holds one symbol
        weights := weights.push (symbolOf c).toUInt8
        going := false
      else
        s1 := (baseOf a + (r.peek n1).toUInt64).toNat
        r := r.skip b n1
        weights := weights.push (symbolOf c).toUInt8
        let n2 := bitsOf c
        if n2 > r.count && r.at_ == r.start then
          weights := weights.push (symbolOf (table.entry[s1 % 512]'(state_lt s1))).toUInt8
          going := false
        else
          s2 := (baseOf c + (r.peek n2).toUInt64).toNat
          r := r.skip b n2
  let h := buildHuffman weights
  return (h, if h.log == 0 then Wire.bad else next)

/-- Decodes `count` symbols from the backward stream `b[start, stop)`, appending them to `out`.
Returns `none` unless the stream is used up exactly. -/
def huffmanStream (h : Huffman) (b : ByteArray) (start stop count : Nat) (out : ByteArray) : Option ByteArray := Id.run do
  -- (never: every table has 2048 codes)
  if hs : 2048 ≤ h.symbol.size ∧ 2048 ≤ h.bits.size then
    -- The stream as `Back` reads it (its last byte's highest set bit marks its end), kept as the number
    -- of its bits not yet read, `pos`: the next `n` are bits `pos - n` to `pos` of it, one load from `b`.
    -- (`b` is read only by `Fast.le64` here: passed to a helper, it would be counted and released at
    -- every read.) A code may be longer than what is left at the very end: bits from before the start
    -- read as zero, as `Back.peek` gives them. Reading past the start makes `pos` wrap around, after
    -- which it can never come back to 0, which is what a stream used up exactly ends at.
    let last := Wire.u8 b (stop - 1)
    if start < stop && stop <= b.size && last != 0 then
      let base := 8 * start.toUInt64
      let mut pos := 8 * (stop - 1 - start).toUInt64 + (highBit last.toNat).toUInt64
      let log := h.log.toUInt64
      let mut o := out
      for _ in [0:count] do
        let code := if log <= pos then
            let at_ := base + pos - log
            low (Fast.le64 b (at_ >>> 3).toNat >>> (at_ &&& 7)) log
          else
            low (Fast.le64 b (base >>> 3).toNat) pos <<< (log - pos)
        -- (the codes are below 2048)
        let c := code.toNat % 2048
        o := o.push h.symbol[c]
        pos := pos - h.bits[c].toUInt64
      if pos == 0 then
        return some o
  return none

-- ---------------------------------------------------------------- decoder

structure Decoder where
  /-- input not yet consumed -/
  pending : ByteArray
  /-- the frame's last bytes of output, as a ring: its size is a power of two, at least the window's -/
  window : ByteArray
  windowSize : Nat
  /-- bytes of output produced in the current frame -/
  produced : UInt64
  /-- 0 = between frames, 1 = inside one -/
  inFrame : Bool
  checksum : Bool
  rep1 : Nat
  rep2 : Nat
  rep3 : Nat
  /-- the sequence tables of the frame's last block that had sequences -/
  literalLengths : Option Table
  offsets : Option Table
  matchLengths : Option Table
  huffman : Huffman
  /-- output of all frames -/
  written : UInt64
  /-- at least one frame has ended and no further input is pending -/
  atEnd : Bool
  error : String
  /-- frames ended so far, and the most output one of them made -/
  frames : UInt64
  largest : UInt64
  /-- the most a block of this frame may hold, or make: its window, or 128 KiB if that is less (RFC 8878's
  Block_Maximum_Size) -/
  blockMax : Nat
  /-- the frame's output, as its header gives it (`unknownSize` if it does not) -/
  content : UInt64
  /-- where libzstd's decoder was put to be run (`nativeEntry`), if this decoder uses it, else 0 -/
  entry : UInt64
  /-- that decoder's state, outside the language (0 until the first input) -/
  native : UInt64
  /-- room for what it writes, kept from one piece of input to the next -/
  room : ByteArray
  deriving Inhabited

/-- A frame's header that does not give the size of its output (as libzstd has it: a size of 2^64 - 1 in a
header is taken to be this too). -/
def unknownSize : UInt64 := 0xFFFFFFFFFFFFFFFF

def Decoder.create : Decoder :=
  ⟨ByteArray.empty, ByteArray.empty, 0, 0, false, false, 1, 4, 8, none, none, none, noHuffman, 0, false, "", 0, 0,
    131072, 0xFFFFFFFFFFFFFFFF, 0, 0, ByteArray.empty⟩

/-- Where libzstd's decoder (`Zstd.code`) was put to be run, or 0 if it cannot be: always 0 under the official
toolchain, where `Fast.codeReserve` declines. -/
def nativeEntry : UInt64 :=
  let at_ := Fast.codeReserve (code.utf8ByteSize / 4 * 3)
  if at_ == 0 then 0 else Fast.codeWrite at_ (Base64.decode code)

/-- A decoder that decodes with libzstd's decoder where it can be run (`nativeEntry`), else as
`Decoder.create`'s does. Each piece of input gives the same output either way, and an error where the
other gives one (`tests/zstd_native.lean`), though not always said the same way: inside a block, libzstd
says only that the block is corrupt. Unlike other values, such a decoder must be fed only as `feed` returned
it, once: its state lives outside the language. -/
def Decoder.createNative : Decoder := { Decoder.create with entry := nativeEntry }

def Decoder.fail (d : Decoder) (why : String) : Decoder := { d with error := why }

/-- The total output of all frames. -/
def Decoder.total (d : Decoder) : Nat := d.written.toNat

/-- One of the three sequence tables, as the block's mode byte asks for it:
0 = the default, 1 = a single symbol, 2 = described here, 3 = the previous block's. -/
def chooseTable (mode : UInt64) (b : ByteArray) (o stop : Nat) (standard : Table) (previous : Option Table)
    (maxLog maxSymbol : Nat) : Table × Nat :=
  if mode == 0 then (standard, o)
  else if mode == 1 then (if o < stop then (rleTable (Wire.u8 b o).toUInt8, o + 1) else (noTable, Wire.bad))
  else if mode == 2 then readTable b o stop maxLog maxSymbol
  else match previous with
    | some t => (t, o)
    | none => (noTable, Wire.bad)

theorem ring_lt (x n : Nat) (h : 0 < n) : x &&& (n - 1) < n := Nat.lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt h Nat.one_pos)

/-- Decodes one compressed block `b[start, stop)`, appending its output to
`out`. A copy from earlier output reads this block's own bytes from `out`,
and anything older from `window`, the ring holding the frame's output up to
the start of this block. -/
def Decoder.block (d0 : Decoder) (window : ByteArray) (hw : 0 < window.size) (b : ByteArray) (start stop : Nat) (out0 : ByteArray) :
    Decoder × ByteArray := Id.run do
  let mut d := d0
  let mut out := out0
  -- (`b` holds the whole block)
  if start >= stop || stop > b.size then
    return (d.fail "truncated block", out)
  -- ---- literals
  let first := (Wire.u8 b start).toNat
  let kind := first &&& 3
  let format := (first >>> 2) &&& 3
  let mut literals := ByteArray.emptyWithCapacity 131072
  let mut o := start
  if kind < 2 then
    -- stored as they are, or one byte repeated: the size in 5, 12 or 20 bits, in a header of 1, 2 or 3 bytes
    let mut width : UInt32 := 1
    let mut size : UInt32 := (first >>> 3).toUInt32
    if format == 1 then
      width := 2
      size := (Wire.u16 b start >>> 4).toUInt32
    else if format == 3 then
      width := 3
      size := ((Wire.u32 b start &&& 0xFFFFFF) >>> 4).toUInt32
    o := start + width.toNat
    if kind == 0 then
      if o + size.toNat > stop then
        return (d.fail "literals run past the block", out)
      literals := b.extract o (o + size.toNat)
      o := o + size.toNat
    else
      if o + 1 > stop then
        return (d.fail "literals run past the block", out)
      literals := repeated literals (Wire.u8 b o).toUInt8 size.toNat
      o := o + 1
  else
    -- Huffman-coded, in one stream or four: the sizes before and after in 10, 14 or 18 bits each, in a
    -- header of 3, 4 or 5 bytes
    let mut width : UInt32 := 3
    let mut regenerated : UInt32 := 0
    let mut compressed : UInt32 := 0
    if format < 2 then
      let v := Wire.u32 b start &&& 0xFFFFFF
      regenerated := ((v >>> 4) &&& 0x3FF).toUInt32
      compressed := ((v >>> 14) &&& 0x3FF).toUInt32
    else if format == 2 then
      let v := Wire.u32 b start
      width := 4
      regenerated := ((v >>> 4) &&& 0x3FFF).toUInt32
      compressed := ((v >>> 18) &&& 0x3FFF).toUInt32
    else
      let v := Wire.u64 b start &&& 0xFFFFFFFFFF
      width := 5
      regenerated := ((v >>> 4) &&& 0x3FFFF).toUInt32
      compressed := ((v >>> 22) &&& 0x3FFFF).toUInt32
    o := start + width.toNat
    let finish := o + compressed.toNat
    if finish > stop || regenerated > 131072 then
      return (d.fail "literals run past the block", out)
    if kind == 2 then
      let (h, body) := readHuffman b o finish
      if !(Wire.ok body) then
        return (d.fail "invalid Huffman table", out)
      d := { d with huffman := h }
      o := body
    else if d.huffman.log == 0 then
      return (d.fail "a block reuses a Huffman table that was never sent", out)
    if format == 0 then
      match huffmanStream d.huffman b o finish regenerated.toNat literals with
      | none => return (d.fail "corrupt literals", out)
      | some decoded => literals := decoded
    else
      -- three sizes, then four streams each holding a quarter of the literals
      -- (`o` is never past `finish`: the table ends before it)
      if o > finish || o + 6 > finish then
        return (d.fail "corrupt literals", out)
      let s1 := (Wire.u16 b o).toNat
      let s2 := (Wire.u16 b (o + 2)).toNat
      let s3 := (Wire.u16 b (o + 4)).toNat
      let a := o + 6
      if a + s1 + s2 + s3 > finish then
        return (d.fail "corrupt literals", out)
      let quarter := (regenerated.toNat + 3) / 4
      if 3 * quarter > regenerated.toNat then
        return (d.fail "corrupt literals", out)
      let bounds : Vector Nat 5 := #v[a, a + s1, a + s1 + s2, a + s1 + s2 + s3, finish]
      for h : k in [0:4] do
        have : k < 4 := h.upper
        let n := if k == 3 then regenerated.toNat - 3 * quarter else quarter
        match huffmanStream d.huffman b (bounds[k]'(Nat.lt_succ_of_lt this)) (bounds[k + 1]'(Nat.succ_lt_succ this)) n literals with
        | none => return (d.fail "corrupt literals", out)
        | some decoded => literals := decoded
    o := finish
  -- ---- sequences
  if o >= stop then
    return (d.fail "block has no sequence section", out)
  let mut count : UInt32 := (Wire.u8 b o).toUInt32
  o := o + 1
  if count >= 128 then
    if count == 255 then
      count := (Wire.u16 b o).toUInt32 + 0x7F00
      o := o + 2
    else
      count := ((count - 128) <<< 8) + (Wire.u8 b o).toUInt32
      o := o + 1
  -- the ring: a position in the frame's output is found at that position modulo its size
  let mask := window.size - 1
  -- where this block's output starts, in `out` and in the frame
  let blockStart := out.size
  let before := d.produced
  -- the literals no sequence has used yet
  let mut left := literals.size
  -- (with no sequences, the section ends with its count)
  if count == 0 && o != stop then
    return (d.fail "bytes after a block's sequences", out)
  if count != 0 then
    if o >= stop then
      return (d.fail "truncated sequences", out)
    let modes := Wire.u8 b o
    o := o + 1
    -- (its two lowest bits are reserved, and must be zero)
    if modes &&& 3 != 0 then
      return (d.fail "reserved bits set in the sequences' modes", out)
    let (ll, o1) := chooseTable (modes >>> 6) b o stop defaultLiteralLengths d.literalLengths 9 35
    if !(Wire.ok o1) then
      return (d.fail "invalid literal-length table", out)
    let (off, o2) := chooseTable ((modes >>> 4) &&& 3) b o1 stop defaultOffsets d.offsets 8 31
    if !(Wire.ok o2) then
      return (d.fail "invalid offset table", out)
    let (ml, o3) := chooseTable ((modes >>> 2) &&& 3) b o2 stop defaultMatchLengths d.matchLengths 9 52
    if !(Wire.ok o3) || o3 > stop then
      return (d.fail "invalid match-length table", out)
    d := { d with literalLengths := some ll, offsets := some off, matchLengths := some ml }
    -- The sequences' bits: a backward stream as `Back` reads it, kept as the number of its bits not yet
    -- read, `pos`, as in `huffmanStream`: the next `n` bits are one load from `b`. No read may go past
    -- the stream's start; one that does makes `pos` wrap around, past `bits`, which every sequence checks.
    let last := Wire.u8 b (stop - 1)
    if o3 >= stop || last == 0 then
      return (d.fail "corrupt sequences", out)
    let base := 8 * o3.toUInt64
    let bits := 8 * (stop - 1 - o3).toUInt64 + (highBit last.toNat).toUInt64
    let mut pos := bits
    let llLog := ll.log.toUInt64
    let offLog := off.log.toUInt64
    let mlLog := ml.log.toUInt64
    let a1 := base + pos - llLog
    let mut sl := (low (Fast.le64 b (a1 >>> 3).toNat >>> (a1 &&& 7)) llLog).toNat
    pos := pos - llLog
    let a2 := base + pos - offLog
    let mut so := (low (Fast.le64 b (a2 >>> 3).toNat >>> (a2 &&& 7)) offLog).toNat
    pos := pos - offLog
    let a3 := base + pos - mlLog
    let mut sm := (low (Fast.le64 b (a3 >>> 3).toNat >>> (a3 &&& 7)) mlLog).toNat
    pos := pos - mlLog
    let mut rep1 := d.rep1
    let mut rep2 := d.rep2
    let mut rep3 := d.rep3
    for i in [0:count.toNat] do
      -- (the tables' states are below 512)
      let le := ll.entry[sl % 512]'(state_lt sl)
      let oe := off.entry[so % 512]'(state_lt so)
      let me := ml.entry[sm % 512]'(state_lt sm)
      let lcode := symbolOf le
      let ocode := symbolOf oe
      let mcode := symbolOf me
      if h : lcode ≤ 35 ∧ mcode ≤ 52 ∧ ocode ≤ 31 then
        -- the extra bits come in this order: offset, match length, literal length
        let obits := ocode.toUInt64
        let a4 := base + pos - obits
        let value := (((1 : UInt64) <<< obits) + low (Fast.le64 b (a4 >>> 3).toNat >>> (a4 &&& 7)) obits).toNat
        pos := pos - obits
        -- (a length's extra bits are at most 16, read as a 32-bit number)
        let mbits := (matchBits[mcode]'(Nat.lt_succ_of_le h.2.1)).toUInt64
        let a5 := base + pos - mbits
        let length := (matchBase[mcode]'(Nat.lt_succ_of_le h.2.1)).toNat + (low (Fast.le64 b (a5 >>> 3).toNat >>> (a5 &&& 7)) mbits).toUInt32.toNat
        pos := pos - mbits
        let lbits := (literalBits[lcode]'(Nat.lt_succ_of_le h.1)).toUInt64
        let a6 := base + pos - lbits
        let run := (literalBase[lcode]'(Nat.lt_succ_of_le h.1)).toNat + (low (Fast.le64 b (a6 >>> 3).toNat >>> (a6 &&& 7)) lbits).toUInt32.toNat
        pos := pos - lbits
        -- an offset code of 1 to 3 means one of the last three offsets used
        let mut offset := 0
        if value > 3 then
          offset := value - 3
          rep3 := rep2
          rep2 := rep1
          rep1 := offset
        else
          let which := if run == 0 then value + 1 else value
          if which == 1 then
            offset := rep1
          else
            offset := if which == 2 then rep2 else if which == 3 then rep3 else rep1 - 1
            if which != 2 then
              rep3 := rep2
            rep2 := rep1
            rep1 := offset
        -- the states move on, except after the last sequence
        if i + 1 < count.toNat then
          let nl := (bitsOf le).toUInt64
          let a7 := base + pos - nl
          sl := (baseOf le + low (Fast.le64 b (a7 >>> 3).toNat >>> (a7 &&& 7)) nl).toNat
          pos := pos - nl
          let nm := (bitsOf me).toUInt64
          let a8 := base + pos - nm
          sm := (baseOf me + low (Fast.le64 b (a8 >>> 3).toNat >>> (a8 &&& 7)) nm).toNat
          pos := pos - nm
          let no := (bitsOf oe).toUInt64
          let a9 := base + pos - no
          so := (baseOf oe + low (Fast.le64 b (a9 >>> 3).toNat >>> (a9 &&& 7)) no).toNat
          pos := pos - no
        -- (a read past the stream's start wrapped `pos` around)
        if pos > bits then
          return (d.fail "corrupt sequences", out)
        -- execute: some literals, then a copy from earlier output
        if run > left then
          return (d.fail "sequences use more literals than the block has", out)
        out := literals.copySlice (literals.size - left) out out.size run
        left := left - run
        let here := out.size - blockStart
        if offset == 0 || offset > d.windowSize || offset.toUInt64 > before + here.toUInt64 then
          return (d.fail "a copy reaches before the start of the window", out)
        -- eight bytes at a time where that gives the same bytes as one at a time, which a copy that
        -- overlaps what it is writing does not always
        let start := out.size
        let mut k := 0
        if offset > here then
          -- it starts before this block
          let old := if offset - here < length then offset - here else length
          let from_ := before + here.toUInt64 - offset.toUInt64
          while k < old do
            let at_ := (from_ + k.toUInt64).toNat &&& mask
            if k + 8 <= old && at_ + 8 <= window.size then
              let eight := Fast.le64 window at_
              out := Fast.push64 out eight
              k := k + 8
            else
              let byte := window[at_]'(ring_lt _ _ hw)
              out := out.push byte
              k := k + 1
        -- (unless the ring gave all of it, what is left lies in this block)
        if out.size >= offset then
          -- The copy repeats the `offset` bytes before it, so a byte equals the one any multiple of
          -- `offset` back, as far back as the copy's start less `offset`. `step`, the smallest multiple
          -- that is at least 8, lets eight bytes be read that are all there already. (Only bytes of this
          -- block are read so: what lies before it in `out` may be another frame's.)
          let step := if offset >= 8 then offset else offset * ((offset + 7) / offset)
          let mut src := out.size - offset
          while h : k < length ∧ src < out.size do
            if k + 8 <= length && out.size >= step && out.size - step + offset >= start && out.size - step >= blockStart then
              let eight := Fast.le64 out (out.size - step)
              out := Fast.push64 out eight
              src := src + 8
              k := k + 8
            else
              let byte := out[src]
              out := out.push byte
              src := src + 1
              k := k + 1
      else
        return (d.fail "corrupt sequences", out)
    if pos != 0 then
      return (d.fail "corrupt sequences", out)
    d := { d with rep1 := rep1, rep2 := rep2, rep3 := rep3 }
  -- the literals no sequence used come last
  out := literals.copySlice (literals.size - left) out out.size left
  return (d, out)

/-- What went wrong, from what libzstd's decoder says (see `leanc/code/zstd/shim.c`): what `feed` says, for
the checks the glue makes as `feed` does (of frames' and blocks' headers, and frames' sizes); inside a block,
what libzstd says, which is mostly only that the block is corrupt. -/
def nativeError (why code : UInt64) : String :=
  if why == 1 then "not a Zstandard stream"
  else if why == 2 then "reserved bit set in the frame header"
  else if why == 3 then "the stream needs a dictionary"
  else if why == 4 then "the window is larger than 128 MiB"
  else if why == 5 then "out of memory for the decoder"
  else if why == 7 then "invalid block header"
  else if why == 8 then "a block is larger than its frame's window"
  else if why == 9 then "the frame's output is not the size its header gives"
  else if why == 10 then "truncated block"
  else if code == 20 then "corrupt block"
  else if code == 21 then "corrupt block (a copy reaches past the window)"
  else if code == 24 then "corrupt literals"
  else if code == 44 || code == 46 || code == 48 then "invalid table"
  else if code == 72 then "invalid block size"
  else s!"corrupt block (libzstd error {code})"

/-- `feed`, by libzstd's decoder: input is taken, or kept in `pending`, as `feed` does, and `frames`,
`largest`, `inFrame` and `atEnd` move as there. -/
def Decoder.feedNative (d0 : Decoder) (chunk : ByteArray) : Decoder × ByteArray := Id.run do
  let mut d := d0
  let b := if d.pending.size == 0 then chunk else d.pending ++ chunk
  let mut room := d.room
  d := { d with room := ByteArray.empty, pending := ByteArray.empty }
  let want := 4 * b.size + 65536
  if room.size < want then
    room := Fast.zeroed want want
  let mut words : Vector UInt64 16 := ((Vector.replicate 16 (0 : UInt64)).set 1 d.native (by decide)).set 3 b.size.toUInt64 (by decide)
  let mut out := ByteArray.empty
  -- (each round either ends the call or doubles the room, which libzstd's decoder then fills)
  let mut more := true
  while more do
    words := (words.set 0 0 (by decide)).set 4 room.size.toUInt64 (by decide)
    let (w, r) := Fast.run d.entry words.toArray room b
    room := r
    -- (the decoder changes words, never how many there are)
    if hw : w.size = 16 then
      words := ⟨w, hw⟩
    else
      words := words.set 6 3 (by decide)
    let made := min (words[5]'(by decide)).toNat room.size
    out := room.copySlice 0 out out.size made
    if words[6]'(by decide) == 1 then
      room := Fast.zeroed (2 * room.size) (2 * room.size)
    else
      more := false
  let taken := min (words[2]'(by decide)).toNat b.size
  d := { d with native := words[1]'(by decide), room := room, pending := b.extract taken b.size }
  d := { d with written := d.written + out.size.toUInt64, frames := words[9]'(by decide), largest := words[10]'(by decide) }
  d := { d with atEnd := words[11]'(by decide) == 1, inFrame := words[12]'(by decide) == 1 }
  let status := words[6]'(by decide)
  if status >= 2 then
    -- (its memory goes back now: nothing more is decoded)
    let (w, _) := Fast.run d.entry (((Vector.replicate 16 (0 : UInt64)).set 0 1 (by decide)).set 1 d.native (by decide)).toArray
      ByteArray.empty b
    let why := if status == 2 then nativeError (words[7]'(by decide)) (words[8]'(by decide)) else "the decoder failed"
    d := { d.fail why with native := if h : 1 < w.size then w[1] else 0, room := ByteArray.empty }
  return (d, out)

/-- Gives back the memory of libzstd's decoder, if this decoder has one; it decodes nothing more. (Without
this, it goes back when the process ends.) -/
def Decoder.release (d : Decoder) : Decoder :=
  if d.entry == 0 || d.native == 0 then d
  else
    let (w, _) := Fast.run d.entry (((Vector.replicate 16 (0 : UInt64)).set 0 1 (by decide)).set 1 d.native (by decide)).toArray
      ByteArray.empty d.room
    { d.fail "the decoder was released" with native := if h : 1 < w.size then w[1] else 0, room := ByteArray.empty }

/-- Gives the decoder more input. Returns it with whatever output that
input completes. Check `error` afterwards; once it is set, nothing more is
produced. -/
def Decoder.feed (d0 : Decoder) (chunk : ByteArray) : Decoder × ByteArray := Id.run do
  let mut d := d0
  if d.error != "" then
    return (d, ByteArray.empty)
  if d.entry != 0 then
    return d.feedNative chunk
  let b := if d.pending.size == 0 then chunk else d.pending ++ chunk
  let mut out := ByteArray.emptyWithCapacity (4 * chunk.size + 65536)
  -- the ring of recent output is held here, apart from the decoder, while it is being written to
  let mut window := d.window
  d := { d with window := ByteArray.empty, pending := ByteArray.empty }
  let mut o := 0
  let mut waiting := false
  -- (`o` never passes the end of the input)
  while !waiting && d.error == "" && o <= b.size do
    if !d.inFrame then
      -- a frame header, or a frame to skip
      if o + 4 > b.size then
        waiting := true
      else
        let magic := Wire.u32 b o
        if magic &&& 0xFFFFFFF0 == 0x184D2A50 then
          if o + 8 > b.size || o + 8 + (Wire.u32 b (o + 4)).toNat > b.size then
            waiting := true
          else
            o := o + 8 + (Wire.u32 b (o + 4)).toNat
        else if magic != 0xFD2FB528 then
          d := d.fail "not a Zstandard stream"
        else if h : o + 6 > b.size then
          waiting := true
        else
          let descriptor := (b[o + 4]'(by omega)).toNat
          let single := (descriptor >>> 5) &&& 1 == 1
          let sizeFlag := descriptor >>> 6
          let dictionary := descriptor &&& 3
          let dictionaryBytes := if dictionary == 3 then 4 else dictionary
          let sizeBytes : UInt32 := if sizeFlag == 0 then (if single then 1 else 0) else if sizeFlag == 1 then 2 else if sizeFlag == 2 then 4 else 8
          let headerSize := 5 + (if single then 0 else 1) + dictionaryBytes + sizeBytes.toNat
          if o + headerSize > b.size then
            waiting := true
          else if descriptor &&& 8 != 0 then
            d := d.fail "reserved bit set in the frame header"
          else if dictionary != 0 && Wire.u32 b (o + 5 + (if single then 0 else 1)) &&& ((1 <<< (8 * dictionaryBytes).toUInt64) - 1) != 0 then
            d := d.fail "the stream needs a dictionary"
          else
            let mut windowSize := 0
            let at_ := o + 5 + (if single then 0 else 1) + dictionaryBytes
            let content := if sizeBytes == 0 then unknownSize else if sizeBytes == 1 then Wire.u8 b at_
              else if sizeBytes == 2 then Wire.u16 b at_ + 256 else if sizeBytes == 4 then Wire.u32 b at_ else Wire.u64 b at_
            if single then
              windowSize := if content > 0x8000000 then 0x8000001 else content.toNat
            else
              let w := (b[o + 5]'(by omega)).toNat
              let base := 1 <<< (10 + (w >>> 3))
              windowSize := base + (base / 8) * (w &&& 7)
            if windowSize > 0x8000000 then
              d := d.fail "the window is larger than 128 MiB"
            else
              -- a ring of a power-of-two size at least as large as the window
              let mut ring := 1024
              while ring < windowSize do
                ring := ring * 2
              if window.size != ring then
                window := Fast.zeroed ring ring
              let reach := if windowSize == 0 then 1 else windowSize
              let checked := descriptor &&& 4 != 0
              d := { d with windowSize := reach, produced := 0, inFrame := true, checksum := checked }
              d := { d with rep1 := 1, rep2 := 4, rep3 := 8, atEnd := false }
              d := { d with literalLengths := none, offsets := none, matchLengths := none, huffman := noHuffman }
              d := { d with blockMax := min windowSize 131072, content := content }
              o := o + headerSize
    else
      -- a block: three bytes of header, then its content
      if o + 3 > b.size then
        waiting := true
      else
        let header := (Wire.u32 b o &&& 0xFFFFFF).toUInt32
        let last := header &&& 1 == 1
        let kind := (header >>> 1) &&& 3
        let size := (header >>> 3).toNat
        let stored : UInt32 := if kind == 1 then 1 else header >>> 3
        let trailer := if last && d.checksum then 4 else 0
        if size > 131072 || kind == 3 then
          d := d.fail "invalid block header"
        else if stored.toNat > d.blockMax then
          d := d.fail "a block is larger than its frame's window"
        else if o + 3 + stored.toNat + trailer > b.size then
          waiting := true
        else
          let before := out.size
          if kind == 0 then
            out := b.copySlice (o + 3) out out.size size
          else if kind == 1 then
            out := repeated out (Wire.u8 b (o + 3)).toUInt8 size
          else
            let (next, grown) := if hw : 0 < window.size then d.block window hw b (o + 3) (o + 3 + size) out
              else (d.fail "truncated block", out)
            d := next
            out := grown
          -- the block's output goes into the ring (only as much of its end as the ring holds)
          let made := out.size - before
          if d.error == "" && made > d.blockMax then
            d := d.fail "a block makes more than its frame's window"
          else if d.error == "" && last && d.content != unknownSize && d.produced + made.toUInt64 != d.content then
            d := d.fail "the frame's output is not the size its header gives"
          let ring := window.size
          let kept := min made ring
          let from_ := out.size - kept
          let at_ := (d.produced + (made - kept).toUInt64).toNat &&& (ring - 1)
          let first := min kept (ring - at_)
          window := out.copySlice from_ window at_ first
          if first < kept then
            window := out.copySlice (from_ + first) window 0 (kept - first)
          d := { d with written := d.written + made.toUInt64, produced := d.produced + made.toUInt64 }
          o := o + 3 + stored.toNat + trailer
          if last then
            d := { d with inFrame := false, atEnd := true, frames := d.frames + 1, largest := max d.largest d.produced }
  return ({ d with window := window, pending := b.extract o b.size, atEnd := d.atEnd && o == b.size && !d.inFrame }, out)

/-- Where the frame that starts at `o` of `b` ends, found from its header and its blocks' headers alone, without
decoding it (frames are independent, so each can be decoded on its own: Agave 4.4 and later write an archive
as frames of 32 MiB each). The kind of what is there, and its end:
- 0: `b` ends before the frame does (the end is not known);
- 1: a frame, `b[o, end)`;
- 2: a skippable frame, `b[o, end)`, which makes no output;
- 3: not something this walks (not Zstandard, a reserved bit, a dictionary, a block header that is not valid):
  the decoder, given it, says what is wrong. -/
def frameEnd (b : ByteArray) (o : Nat) : Nat × Nat := Id.run do
  if o > b.size || o + 4 > b.size then
    return (0, o)
  let magic := Wire.u32 b o
  if magic &&& 0xFFFFFFF0 == 0x184D2A50 then
    if o + 8 > b.size then
      return (0, o)
    let stop := o + 8 + (Wire.u32 b (o + 4)).toNat
    return if stop > b.size then (0, o) else (2, stop)
  if magic != 0xFD2FB528 then
    return (3, o)
  if o + 6 > b.size then
    return (0, o)
  let descriptor := (Wire.u8 b (o + 4)).toNat
  let single := (descriptor >>> 5) &&& 1 == 1
  let sizeFlag := descriptor >>> 6
  let dictionary := descriptor &&& 3
  if descriptor &&& 8 != 0 || dictionary != 0 then
    return (3, o)
  let sizeBytes := if sizeFlag == 0 then (if single then 1 else 0) else if sizeFlag == 1 then 2 else if sizeFlag == 2 then 4 else 8
  let checked := descriptor &&& 4 != 0
  let mut p := o + 5 + (if single then 0 else 1) + sizeBytes
  -- (each block moves `p` on by at least its three bytes of header, and none goes past the end of `b`)
  while p + 3 <= b.size do
    let header := Wire.u32 b p &&& 0xFFFFFF
    let last := header &&& 1 == 1
    let kind := (header >>> 1) &&& 3
    let size := (header >>> 3).toNat
    let stored := if kind == 1 then 1 else size
    let trailer := if last && checked then 4 else 0
    if size > 131072 || kind == 3 then
      return (3, o)
    if p + 3 + stored + trailer > b.size then
      return (0, o)
    p := p + 3 + stored + trailer
    if last then
      return (1, p)
  return (0, o)

/-- Decompresses a whole stream held in memory. Returns an empty array and the reason if it is not valid. -/
def decompress (b : ByteArray) : ByteArray × String :=
  let (d, out) := Decoder.create.feed b
  if d.error != "" then (ByteArray.empty, d.error)
  else if !d.atEnd then (ByteArray.empty, "the stream ends early")
  else (out, "")

end Zstd
