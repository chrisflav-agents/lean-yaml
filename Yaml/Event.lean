import Yaml.Types

namespace Yaml.Event

/-- Escape a scalar value for the test event DSL format. -/
def escapeValue (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | '\x08' => acc ++ "\\b"
    | c => acc.push c
  ) ""

private def renderProps (props : NodeProperties) : String :=
  let s := match props.anchor with
    | some a => " &" ++ a
    | none => ""
  match props.tag with
  | some t => s ++ " <" ++ t.uri ++ ">"
  | none => s

/-- Render an event to the test event DSL format. -/
def render : Event → String
  | .streamStart => "+STR"
  | .streamEnd => "-STR"
  | .documentStart explicit =>
    if explicit then "+DOC ---" else "+DOC"
  | .documentEnd explicit =>
    if explicit then "-DOC ..." else "-DOC"
  | .mappingStart props style =>
    let flow := if style == .flow then " {}" else ""
    "+MAP" ++ flow ++ renderProps props
  | .mappingEnd => "-MAP"
  | .sequenceStart props style =>
    let flow := if style == .flow then " []" else ""
    "+SEQ" ++ flow ++ renderProps props
  | .sequenceEnd => "-SEQ"
  | .scalar props style value =>
    let styleChar := match style with
      | .plain => ":"
      | .singleQuoted => "'"
      | .doubleQuoted => "\""
      | .literal => "|"
      | .folded => ">"
    "=VAL" ++ renderProps props ++ " " ++ styleChar ++ escapeValue value
  | .alias anchor => "=ALI *" ++ anchor

/-- Render a list of events to the test event DSL format. -/
def renderAll (events : Array Event) : String :=
  "\n".intercalate (events.toList.map render)

end Yaml.Event
