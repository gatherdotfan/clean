import RunBlock
import Net.Http

/-! The in-memory metadata parser needs a whole body of the advertised size. -/
def main : IO Unit := do
  let body := "ready".toUTF8
  let record := Http.response "200 OK" "text/plain" 0 body
  let cut := record.extract 0 (record.size - 1)
  IO.println s!"whole: {RunBlock.httpBody record == body}, shortened: {(RunBlock.httpBody cut).size == 0}"
  let padded := "HTTP/1.1 200 OK\r\ncOnTeNt-LeNgTh: \t5 \t\r\n\r\nready".toUTF8
  IO.println s!"header case and whitespace: {RunBlock.httpBody padded == body}"
