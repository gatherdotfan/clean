import RunBlock

def main : IO Unit := do
  let pretty := "{\n  \"format\": 2,\n  \"label\": \"slot 444\"\n}".toUTF8
  let compact := "{\"format\":2,\"label\":\"slot 444\"}".toUTF8
  let spaced := "{\"format\" \t : \r\n2 \t ,\"label\": \"slot 444\"}".toUTF8
  for text in #[pretty, compact, spaced] do
    IO.println s!"format={RunBlock.jsonField text "format" 0}, label={RunBlock.jsonField text "label" 0}"
  let fieldValue := "{\"label\":\"format\",\"format\":2}".toUTF8
  IO.println s!"field after a matching value: {RunBlock.jsonField fieldValue "format" 0}"
