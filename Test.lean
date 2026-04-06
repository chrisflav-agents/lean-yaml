import Test.Basic
import Yaml

def main (args : List String) : IO UInt32 := do
  let suiteDir := "yaml-test-suite"
  let logFile := "test-results.json"
  let testDir? : Option String := match args with
    | dir :: _ => some dir
    | [] => none
  _ ← prepareTests suiteDir
  run suiteDir logFile testDir?
