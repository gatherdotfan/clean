/-! Base64 (RFC 4648, with padding). Solana prints the binary data programs log this way. -/

namespace Base64

def alphabet : ByteArray := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toUTF8

theorem alphabet_size : alphabet.size = 64 := by decide

/-- The character for the low six bits of `v`. -/
def char (v : Nat) : UInt8 := alphabet[v &&& 63]'(Nat.lt_of_le_of_lt Nat.and_le_right (by rw [alphabet_size]; decide))

def encode (b : ByteArray) : String := Id.run do
  let mut out := ByteArray.emptyWithCapacity ((b.size + 2) / 3 * 4)
  for h : i in [0:b.size:3] do
    have : i < b.size := h.upper
    let have_ := b.size - i
    -- three bytes, four characters of six bits each
    let n := (b[i].toNat <<< 16) ||| ((if h1 : have_ > 1 then b[i + 1]'(by omega) else 0).toNat <<< 8)
      ||| (if h2 : have_ > 2 then b[i + 2]'(by omega) else 0).toNat
    out := out.push (char (n >>> 18))
    out := out.push (char (n >>> 12))
    out := out.push (if have_ > 1 then char (n >>> 6) else 61)
    out := out.push (if have_ > 2 then char n else 61)
  return String.fromUTF8! out

def value (c : UInt8) : Nat :=
  if c >= 65 && c <= 90 then c.toNat - 65
  else if c >= 97 && c <= 122 then c.toNat - 71
  else if c >= 48 && c <= 57 then c.toNat + 4
  else if c == 43 || c == 45 then 62
  else if c == 47 || c == 95 then 63
  else 64

/-- Decodes Base64 (either alphabet, padding optional, whitespace ignored:
spaces, tabs and line ends). Padding, if written, comes after all the data and
completes its last group of four (RFC 4648, sections 3.2 and 4). Returns an
empty array if the text contains anything else. -/
def decode (text : String) : ByteArray := Id.run do
  let raw := text.toUTF8
  let mut out := ByteArray.emptyWithCapacity (raw.size / 4 * 3 + 3)
  let mut acc : UInt32 := 0
  let mut bits : UInt32 := 0
  -- the characters of data, counted modulo 2^32 (only the count modulo 4 matters), and the `=` signs, counted up
  -- to three (already too many)
  let mut chars : UInt32 := 0
  let mut pads : UInt32 := 0
  for c in raw do
    if c == 61 then
      if pads < 3 then
        pads := pads + 1
    else if !(c == 9 || c == 10 || c == 13 || c == 32) then
      let v := value c
      if v == 64 || pads > 0 then
        return ByteArray.empty
      acc := (acc <<< 6) ||| v.toUInt32
      bits := bits + 6
      chars := chars + 1
      if bits >= 8 then
        bits := bits - 8
        out := out.push (acc >>> bits).toUInt8
  if pads > 0 && (pads > 2 || chars % 4 < 2 || (chars + pads) % 4 != 0) then
    return ByteArray.empty
  return out

end Base64
