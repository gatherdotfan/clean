import RunSnapshot

/-! The value of a header of an HTTP response (`RunSnapshot.headerValue`), as a snapshot's download reads its
redirect target and its length. HTTP allows spaces and tabs before and after a value, which are not part of
it: a value read with a space or tab at its end made a redirect's path one the server does not serve, and a
length not a number (0: not known, so a dropped connection was not taken up again). A tab before it was kept. -/

def head : ByteArray :=
  ("HTTP/1.1 303 See Other\r\n" ++
   "location: /snapshot-1200-9r67SHZcBSFAZhBiAw2cgPsB5TsArx9nHqasU2regDhs.tar.zst\r\n" ++
   "Content-Length:\t386729 \t\r\n" ++
   "X-Spaced:   /snapshot-444-CFJEVKJdfZAFvBh57ZeCE3KD8LvuWbL753ScyFwGvvio.tar.zst   \r\n" ++
   "X-Inner:  a b\tc \r\n" ++
   "X-Empty: \t \r\n").toUTF8

def showHeader (name : String) : IO Unit :=
  IO.println s!"{name}: [{RunSnapshot.headerValue head name}]"

def main : IO Unit := do
  showHeader "location"
  showHeader "content-length"
  IO.println s!"content-length as a number: {RunBlock.number (RunSnapshot.headerValue head "content-length")}"
  showHeader "x-spaced"
  showHeader "x-inner"
  showHeader "x-empty"
  showHeader "transfer-encoding"
  IO.println (RunSnapshot.shellUrl "http://127.0.0.1:8080/snapshots(v2)/peer's/archive")
