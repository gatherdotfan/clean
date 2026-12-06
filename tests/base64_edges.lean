import Encoding.Base64
import Encoding.Hex

/-! `Base64.decode` reads a transaction someone pastes (`leansol tx`): whitespace anywhere is skipped,
tabs as well as spaces and line ends, and padding may be left out. Padding written must end the text:
at most two `=`, after the last character of data, completing its group of four (RFC 4648, sections
3.2 and 4). Text with anything else, or with `=` before data, is not Base64 and decodes to nothing. -/

def show_ (label text : String) : IO Unit := do
  let b := Base64.decode text
  IO.println s!"{label}: {if b.size == 0 then "not Base64" else s!"{b.size} bytes, {Hex.encode b}"}"

def main : IO Unit := do
  show_ "three bytes" "QUJD"
  show_ "one byte, padded" "QQ=="
  show_ "one byte, unpadded" "QQ"
  show_ "two bytes, padded" "QUI="
  show_ "split by a line end and spaces" "QUJD\n  REVG"
  show_ "split by tabs" "QUJD\tREVG\t"
  show_ "padded, then a line end" "QUI=\n"
  show_ "padding inside" "QQ==QQ=="
  show_ "padding between characters" "Q=Q="
  show_ "padding first" "=QUJD"
  show_ "three pads" "QQ==="
  show_ "one pad where two are owed" "QQ="
  show_ "padding after a whole group" "QUJD===="
  show_ "a character outside the alphabet" "QU*D"
