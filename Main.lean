import Yaml

def main : IO Unit := do
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  match Yaml.tokenParseEvents input with
  | .ok events =>
    IO.println (Yaml.Event.renderAll events)
  | .error e =>
    IO.eprintln (toString e)
