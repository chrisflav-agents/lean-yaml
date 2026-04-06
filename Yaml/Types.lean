namespace Yaml

/-- A YAML tag is a URI that specifies the type of a node. -/
structure Tag where
  uri : String
  deriving Repr, BEq, Inhabited

namespace Tag

def map : Tag := ⟨"tag:yaml.org,2002:map"⟩
def seq : Tag := ⟨"tag:yaml.org,2002:seq"⟩
def str : Tag := ⟨"tag:yaml.org,2002:str"⟩
def null : Tag := ⟨"tag:yaml.org,2002:null"⟩
def bool : Tag := ⟨"tag:yaml.org,2002:bool"⟩
def int : Tag := ⟨"tag:yaml.org,2002:int"⟩
def float : Tag := ⟨"tag:yaml.org,2002:float"⟩

end Tag

/-- Scalar presentation style. -/
inductive ScalarStyle where
  | plain
  | singleQuoted
  | doubleQuoted
  | literal
  | folded
  deriving Repr, BEq, Inhabited

/-- Collection presentation style. -/
inductive CollectionStyle where
  | block
  | flow
  deriving Repr, BEq, Inhabited

/-- An anchor name used for node identification. -/
abbrev Anchor := String

/-- Node properties: optional tag and optional anchor. -/
structure NodeProperties where
  tag : Option Tag := none
  anchor : Option Anchor := none
  deriving Repr, BEq, Inhabited

/-- A YAML node in the representation graph. (3.2.1.1) -/
inductive Node where
  | scalar (props : NodeProperties) (style : ScalarStyle) (value : String)
  | sequence (props : NodeProperties) (style : CollectionStyle) (items : Array Node)
  | mapping (props : NodeProperties) (style : CollectionStyle) (pairs : Array (Node × Node))
  | alias (anchor : Anchor)
  deriving Repr, BEq, Inhabited

/-- A YAML directive. -/
inductive Directive where
  | yamlVersion (major minor : Nat)
  | tagDirective (handle tagPrefix : String)
  deriving Repr, BEq, Inhabited

/-- A single YAML document within a stream. -/
structure Document where
  directives : Array Directive := #[]
  root : Option Node := none
  explicitStart : Bool := false
  explicitEnd : Bool := false
  deriving Repr, Inhabited

/-- A YAML stream: a sequence of documents. -/
structure Stream where
  documents : Array Document := #[]
  deriving Repr, Inhabited

/-- Events emitted by a YAML parser, matching the test suite event DSL. -/
inductive Event where
  | streamStart
  | streamEnd
  | documentStart (explicit : Bool)
  | documentEnd (explicit : Bool)
  | mappingStart (props : NodeProperties) (style : CollectionStyle)
  | mappingEnd
  | sequenceStart (props : NodeProperties) (style : CollectionStyle)
  | sequenceEnd
  | scalar (props : NodeProperties) (style : ScalarStyle) (value : String)
  | alias (anchor : Anchor)
  deriving Repr, BEq, Inhabited

partial def Node.events (node : Node) : Array Event := Id.run do
  let mut res := #[]
  match node with
  | .scalar props style value =>
    res := res.push (.scalar props style value)
  | .sequence props style items =>
    res := res.push (.sequenceStart props style)
    for item in items do
      res := res ++ item.events
    res := res.push .sequenceEnd
  | .mapping props style pairs =>
    res := res.push (.mappingStart props style)
    for (key, value) in pairs do
      res := res ++ key.events ++ value.events
    res := res.push .mappingEnd
  | .alias anchor =>
    res := res.push (.alias anchor)
  return res

def Stream.events (s : Stream) : Array Event := Id.run do
  let mut res := #[.streamStart]
  for doc in s.documents do
    res := res.push (.documentStart doc.explicitStart)
    -- TODO: directives are emitted at the moment
    if let some node := doc.root then
      res := res ++ node.events
    res := res.push (.documentEnd doc.explicitEnd)
  return res.push .streamEnd

end Yaml
