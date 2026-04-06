import Yaml

open Yaml in
/-- A single test case result. -/
structure TestResult where
  id : String
  name : String
  expectError : Bool
  passed : Bool
  expected : String
  actual : String
  deriving Inhabited

namespace TestResult

def toJson (r : TestResult) : String :=
  let escape (s : String) : String :=
    s.foldl (fun acc c =>
      match c with
      | '"' => acc ++ "\\\""
      | '\\' => acc ++ "\\\\"
      | '\n' => acc ++ "\\n"
      | '\r' => acc ++ "\\r"
      | '\t' => acc ++ "\\t"
      | c => acc.push c
    ) ""
  "{" ++
    "\"id\":\"" ++ escape r.id ++ "\"," ++
    "\"name\":\"" ++ escape r.name ++ "\"," ++
    "\"expect_error\":" ++ toString r.expectError ++ "," ++
    "\"passed\":" ++ toString r.passed ++ "," ++
    "\"expected\":\"" ++ escape r.expected ++ "\"," ++
    "\"actual\":\"" ++ escape r.actual ++ "\"" ++
  "}"

end TestResult

/-- Run a single test case given a directory path. -/
def runTest (dir : System.FilePath) (id : String) (explicit : Bool) : IO TestResult := do
  let nameFile := dir / "==="
  let inputFile := dir / "in.yaml"
  let eventFile := dir / "test.event"
  let errorFile := dir / "error"
  let hasName ← nameFile.pathExists
  let name ← if hasName then (·.trimAscii.toString) <$> IO.FS.readFile nameFile else pure id
  IO.println s!"Running test: {id}"
  let expectError ← errorFile.pathExists
  let hasInput ← inputFile.pathExists
  let input ← if hasInput then IO.FS.readFile inputFile else pure ""
  if expectError then
    let result := Yaml.tokenParseEvents input
    let passed := result.isOk == false
    let actual := match result with
      | .ok events => Yaml.Event.renderAll events
      | .error e => toString e
    if explicit then
      IO.println s!"Output:\n{actual.trimAscii}\n\nExpected:\n(error)"
    return {
      id, name, expectError
      passed
      expected := "(error)"
      actual
    }
  else
    let hasEventFile ← eventFile.pathExists
    let expectedEvents ← if hasEventFile then
        (·.trimAscii.toString) <$> IO.FS.readFile eventFile
      else
        pure ""
    let result := Yaml.tokenParseEvents input
    match result with
    | .ok events =>
      let actual := Yaml.Event.renderAll events
      if explicit then
        IO.println s!"Output:\n{actual.trimAscii}\n\nExpected:\n{expectedEvents.trimAscii}"
      return {
        id, name, expectError
        passed := actual.trimAscii == expectedEvents.trimAscii
        expected := expectedEvents
        actual
      }
    | .error e =>
      if explicit then
        IO.println s!"Expected:\n{expectedEvents.trimAscii}"
      return {
        id, name, expectError
        passed := false
        expected := expectedEvents
        actual := toString e
      }

/-- Discover all test cases (including subtests) in a directory. -/
def discoverTestsIn (dir : System.FilePath) (name : String) : IO (Array (System.FilePath × String)) := do
  let mut tests := #[]
  if !(← dir.isDir) then return #[]
  if ← (dir / "in.yaml").pathExists then
    tests := tests.push (dir, name)
  else
    -- Check for subtests
    let subEntries ← dir.readDir
    let subEntries := subEntries.qsort (fun a b => a.fileName < b.fileName)
    for subEntry in subEntries do
      let subDir := subEntry.path
      if ← (subDir / "in.yaml").pathExists then
        tests := tests.push (subDir, name ++ "/" ++ subEntry.fileName)
  return tests

/-- Discover all test cases (including subtests) in a directory. -/
def discoverTests (suiteDir : System.FilePath) : IO (Array (System.FilePath × String)) := do
  let mut tests := #[]
  let entries ← suiteDir.readDir
  let entries := entries.qsort (fun a b => a.fileName < b.fileName)
  for entry in entries do
    let dir := entry.path
    tests := tests ++ (← discoverTestsIn dir entry.fileName)
  return tests

def run (suiteDir logFile : System.FilePath) (testDir? : Option String) : IO UInt32 := do
  let explicit : Bool := testDir?.isSome
  IO.println s!"YAML Test Suite Runner"
  IO.println s!"Suite directory: {suiteDir}"
  IO.println s!"Log file: {logFile}"
  IO.println ""
  let tests ←
    if let some testDir := testDir? then
      discoverTestsIn testDir "manual"
    else
      discoverTests suiteDir
  IO.println s!"Found {tests.size} test cases"
  IO.println ""
  let mut results : Array TestResult := #[]
  let mut passed := 0
  let mut failed := 0
  let mut failedNonError := 0
  for (dir, id) in tests do
    let result ← runTest dir id explicit
    results := results.push result
    if result.passed then
      passed := passed + 1
    else
      failed := failed + 1
      if !result.expectError then
        failedNonError := failedNonError + 1
  IO.println s!"Results: {passed} passed, {failed} failed ({failedNonError} non-error), {tests.size} total"
  IO.println ""
  -- Write JSON log
  let jsonEntries := results.toList.map TestResult.toJson
  let json := "[\n" ++ ",\n".intercalate jsonEntries ++ "\n]"
  IO.FS.writeFile logFile json
  IO.println s!"Results written to {logFile}"
  return if failed > 0 then 1 else 0

def prepareTests (suiteDir : System.FilePath) : IO UInt32 := do
  if ← suiteDir.pathExists then
    IO.println s!"{suiteDir} exists."
    return 1
  -- Create parent directory if not yet existing
  if let some parent := suiteDir.parent then
    IO.FS.createDirAll parent
  IO.println s!"{suiteDir} does not exist yet. Cloning https://github.com/yaml/yaml-test-suite."
  let _ ← IO.Process.run
    { cmd := "git"
      args := #["clone", "https://github.com/yaml/yaml-test-suite", suiteDir.toString, "-b", "data"] }
  return 0
