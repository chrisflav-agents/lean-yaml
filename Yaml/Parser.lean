import Yaml.Types
import Yaml.Event
import Parser

namespace Yaml

structure TokenParseError where
  message : String
  line : Nat := 0
  column : Nat := 0
  deriving Repr, BEq, Inhabited

instance : ToString TokenParseError where
  toString e := s!"parse error at {e.line}:{e.column}: {e.message}"

instance {ε τ α : Type} [Repr ε] [ToString τ] [Repr α] :
    ToString (Parser.Result ε τ α) where
  toString res := match res with
    | .ok _ a => toString <| repr a
    | .error _ a => toString <| repr a

open Parser Parser.Char Parser.Char.ASCII

/-- Context in which a production is evaluated (spec §4.2). -/
inductive Context where
  | blockIn
  | blockOut
  | flowIn
  | flowOut
  | blockKey
  | flowKey
  deriving Repr, BEq, Inhabited

/-- Block scalar chomping mode (spec §8.1.1.2). -/
inductive Chomping where
  | strip
  | clip
  | keep
  deriving Repr, BEq, Inhabited

def defaultTagHandles : List (String × String) :=
  [("!", "!"), ("!!", "tag:yaml.org,2002:")]

structure State where
  /-- The original input string, stored for lookback past slice boundaries. -/
  source : String := ""
  /-- TAG directive handle→prefix mapping (with spec defaults). -/
  tagHandles : List (String × String) := defaultTagHandles
  deriving Repr, BEq, Inhabited

abbrev TokenParser := SimpleParserT String.Slice Char (StateM State)

abbrev TokenParser.run {α : Type} (p : TokenParser α) (s : String) :
    Parser.Result (Error.Simple String.Slice Char) String.Slice α :=
  (StateT.run (ParserT.run p s) { source := s }).1

def lookBehind : TokenParser (Option Char) := do
  let pos ← getPosition
  let saved ← get
  if h : pos.IsValid saved.source then
    let validPos : saved.source.Pos := ⟨pos, h⟩
    if h : validPos ≠ saved.source.startPos then
      return (validPos.prev h).get?
    else
      return none
  else
    return none

/-- Check that we are at the start of a line (position 0 or preceded by a line break). -/
def startOfLine : TokenParser Unit := do
  let pos ← getPosition
  if pos == 0 then return ()
  let saved ← get
  if h : pos.IsValid saved.source then
    let validPos : saved.source.Pos := ⟨pos, h⟩
    if h : validPos ≠ saved.source.startPos then
      if let some c := (validPos.prev h).get? then
        if c == '\n' || c == '\r' then return ()
        throwUnexpectedWithMessage none "Expected start of line."
      else
        throwUnexpectedWithMessage none "Expected start of line."
  else
    throwUnexpectedWithMessage none "Expected start of line."

def nonEmpty {α : Type} (parser : TokenParser α) : TokenParser α := do
  let oldPos ← getPosition
  let res ← parser
  let newPos ← getPosition
  if oldPos < newPos then
    return res
  else
    throwUnexpectedWithMessage none "Expected to consume."

/-! ## 5.1. Character Set -/

/-- [1] c-printable -/
def cPrintable : TokenParser Char :=
  tokenFilter fun c =>
    let n := c.toNat
    n == 0x09 || n == 0x0A || n == 0x0D || (n >= 0x20 && n <= 0x7E) ||
    n == 0x85 || (n >= 0xA0 && n <= 0xD7FF) || (n >= 0xE000 && n <= 0xFFFD) ||
    (n >= 0x10000 && n <= 0x10FFFF)

/-- [2] nb-json -/
def nbJson : TokenParser Char :=
  token (Char.ofUInt8 0x09) <|> tokenFilter fun c ↦ 0x20 ≤ c.toNat && c.toNat ≤ 0x10FFFF

/-! ## 5.2. Character Encodings -/

/-- [3] c-byte-order-mark -/
def cByteOrderMark : TokenParser Char :=
  token (Char.ofUInt8 0xFEFF)

/-! ## 5.3. Indicator Characters -/

/-- [4] c-sequence-entry -/
def cSequenceEntry : TokenParser Char := token '-'
/-- [5] c-mapping-key -/
def cMappingKey : TokenParser Char := token '?'
/-- [6] c-mapping-value -/
def cMappingValue : TokenParser Char := token ':'
/-- [7] c-collect-entry -/
def cCollectEntry : TokenParser Char := token ','
/-- [8] c-sequence-start -/
def cSequenceStart : TokenParser Char := token '['
/-- [9] c-sequence-end -/
def cSequenceEnd : TokenParser Char := token ']'
/-- [10] c-mapping-start -/
def cMappingStart : TokenParser Char := token '{'
/-- [11] c-mapping-end -/
def cMappingEnd : TokenParser Char := token '}'
/-- [12] c-comment -/
def cComment : TokenParser Char := token '#'
/-- [13] c-anchor -/
def cAnchor : TokenParser Char := token '&'
/-- [14] c-alias -/
def cAlias : TokenParser Char := token '*'
/-- [15] c-tag -/
def cTag : TokenParser Char := token '!'
/-- [16] c-literal -/
def cLiteral : TokenParser Char := token '|'
/-- [17] c-folded -/
def cFolded : TokenParser Char := token '>'
/-- [18] c-single-quote -/
def cSingleQuote : TokenParser Char := token '\''
/-- [19] c-double-quote -/
def cDoubleQuote : TokenParser Char := token '"'
/-- [20] c-directive -/
def cDirective : TokenParser Char := token '%'
/-- [21] c-reserved -/
def cReserved : TokenParser Char := token '@' <|> token '`'

/-- [22] c-indicator -/
def cIndicator : TokenParser Char :=
  cSequenceEntry <|>
  cMappingKey <|>
  cMappingValue <|>
  cCollectEntry <|>
  cSequenceStart <|>
  cSequenceEnd <|>
  cMappingStart <|>
  cMappingEnd <|>
  cComment <|>
  cAnchor <|>
  cAlias <|>
  cTag <|>
  cLiteral <|>
  cFolded <|>
  cSingleQuote <|>
  cDoubleQuote <|>
  cDirective <|>
  cReserved

/-- [23] c-flow-indicator -/
def cFlowIndicator : TokenParser Char :=
  cCollectEntry <|>
  cSequenceStart <|>
  cSequenceEnd <|>
  cMappingStart <|>
  cMappingEnd

/-! ## 5.4. Line Break Characters -/

/-- [24] b-line-feed -/
def bLineFeed : TokenParser Char := token '\n'
/-- [25] b-carriage-return -/
def bCarriageReturn : TokenParser Char := token '\r'

/-- [26] b-char -/
def bChar : TokenParser Char :=
  bLineFeed <|>
  bCarriageReturn

/-- [27] nb-char -/
def nbChar : TokenParser Char := do
  if (← test bChar) || (← test cByteOrderMark) then
    throwUnexpectedWithMessage none "Expected printable character."
  else
    cPrintable

/-- [28] b-break -/
def bBreak : TokenParser Char := do
  (bCarriageReturn *> bLineFeed) <|> bCarriageReturn <|> bLineFeed

/-- [29] b-as-line-feed -/
def bAsLineFeed : TokenParser Char := bBreak

/-- [30] b-non-content -/
def bNonContent : TokenParser Char := bBreak

/-! ## 5.5. White Space Characters -/

/-- [31] s-space -/
def sSpace : TokenParser Char := token ' '

/-- [32] s-tab -/
def sTab : TokenParser Char := token '\t'

/-- [33] s-white -/
def sWhite : TokenParser Char := sSpace <|> sTab

/-- [34] ns-char -/
def nsChar : TokenParser Char := do
  if ← test sWhite then
    throwUnexpectedWithMessage none "Expected non-whitespace character."
  else
    nbChar

/-! ## 5.6. Miscellaneous Characters -/

/-- [35] ns-dec-digit -/
def nsDecDigit : TokenParser Char :=
  tokenFilter fun c => c.toNat >= 0x30 && c.toNat <= 0x39

/-- [36] ns-hex-digit -/
def nsHexDigit : TokenParser Char :=
  nsDecDigit
  <|> tokenFilter fun c => (c.toNat >= 0x41 && c.toNat <= 0x46)
                         || (c.toNat >= 0x61 && c.toNat <= 0x66)

/-- [37] ns-ascii-letter -/
def nsAsciiLetter : TokenParser Char :=
  tokenFilter fun c => (c.toNat >= 0x41 && c.toNat <= 0x5A)
                     || (c.toNat >= 0x61 && c.toNat <= 0x7A)

/-- [38] ns-word-char -/
def nsWordChar : TokenParser Char :=
  nsDecDigit <|> nsAsciiLetter <|> token '-'

/-- [39] ns-uri-char -/
def nsUriChar : TokenParser Char :=
  (do
    discard <| token '%'
    let d1 ← nsHexDigit
    let d2 ← nsHexDigit
    let hexVal (c : Char) : Nat :=
      if c >= '0' && c <= '9' then c.toNat - '0'.toNat
      else if c >= 'A' && c <= 'F' then c.toNat - 'A'.toNat + 10
      else c.toNat - 'a'.toNat + 10
    return Char.ofNat (hexVal d1 * 16 + hexVal d2))
  <|> nsWordChar
  <|> tokenFilter fun c => "#;/?:@&=+$,_.!~*'()[]".any (· == c)

/-- [40] ns-tag-char -/
def nsTagChar : TokenParser Char := do
  if ← test cTag then throwUnexpectedWithMessage none "Expected no tag."
  else if ← test cFlowIndicator then throwUnexpectedWithMessage none "Expected no flow indicator."
  else nsUriChar

/-! ## 5.7. Escaped Characters -/

/-- [41] c-escape -/
def cEscape : TokenParser Char := token '\\'

/-- [42] ns-esc-null -/
def nsEscNull : TokenParser Char := token '0'
/-- [43] ns-esc-bell -/
def nsEscBell : TokenParser Char := token 'a'
/-- [44] ns-esc-backspace -/
def nsEscBackspace : TokenParser Char := token 'b'
/-- [45] ns-esc-horizontal-tab -/
def nsEscHorizontalTab : TokenParser Char := token 't' <|> token '\t'
/-- [46] ns-esc-line-feed -/
def nsEscLineFeed : TokenParser Char := token 'n'
/-- [47] ns-esc-vertical-tab -/
def nsEscVerticalTab : TokenParser Char := token 'v'
/-- [48] ns-esc-form-feed -/
def nsEscFormFeed : TokenParser Char := token 'f'
/-- [49] ns-esc-carriage-return -/
def nsEscCarriageReturn : TokenParser Char := token 'r'
/-- [50] ns-esc-escape -/
def nsEscEscape : TokenParser Char := token 'e'
/-- [51] ns-esc-space -/
def nsEscSpace : TokenParser Char := token ' '
/-- [52] ns-esc-double-quote -/
def nsEscDoubleQuote : TokenParser Char := token '"'
/-- [53] ns-esc-slash -/
def nsEscSlash : TokenParser Char := token '/'
/-- [54] ns-esc-backslash -/
def nsEscBackslash : TokenParser Char := token '\\'
/-- [55] ns-esc-next-line -/
def nsEscNextLine : TokenParser Char := token 'N'
/-- [56] ns-esc-non-breaking-space -/
def nsEscNonBreakingSpace : TokenParser Char := token '_'
/-- [57] ns-esc-line-separator -/
def nsEscLineSeparator : TokenParser Char := token 'L'
/-- [58] ns-esc-paragraph-separator -/
def nsEscParagraphSeparator : TokenParser Char := token 'P'

/-- Parse n hex digits and convert to a character. -/
private def hexToChar (n : Nat) : TokenParser Char := do
  let mut val := 0
  for _ in [0:n] do
    let d ← nsHexDigit
    let dv := if d.toNat >= 0x61 then d.toNat - 0x61 + 10   -- a-f
              else if d.toNat >= 0x41 then d.toNat - 0x41 + 10 -- A-F
              else d.toNat - 0x30                                -- 0-9
    val := val * 16 + dv
  return Char.ofNat val

/-- [59] ns-esc-8-bit -/
def nsEsc8Bit : TokenParser Char := do
  discard <| token 'x'
  hexToChar 2

/-- [60] ns-esc-16-bit -/
def nsEsc16Bit : TokenParser Char := do
  discard <| token 'u'
  hexToChar 4

/-- [61] ns-esc-32-bit -/
def nsEsc32Bit : TokenParser Char := do
  discard <| token 'U'
  hexToChar 8

/-- [62] c-ns-esc-char -/
def cNsEscChar : TokenParser Char := do
  discard cEscape
  (nsEscNull *> pure '\x00') <|>
  (nsEscBell *> pure '\x07') <|>
  (nsEscBackspace *> pure '\x08') <|>
  (nsEscHorizontalTab *> pure '\t') <|>
  (nsEscLineFeed *> pure '\n') <|>
  (nsEscVerticalTab *> pure '\x0B') <|>
  (nsEscFormFeed *> pure '\x0C') <|>
  (nsEscCarriageReturn *> pure '\r') <|>
  (nsEscEscape *> pure '\x1B') <|>
  (nsEscSpace *> pure ' ') <|>
  (nsEscDoubleQuote *> pure '"') <|>
  (nsEscSlash *> pure '/') <|>
  (nsEscBackslash *> pure '\\') <|>
  (nsEscNextLine *> pure '\x85') <|>
  (nsEscNonBreakingSpace *> pure '\xA0') <|>
  (nsEscLineSeparator *> pure '\u2028') <|>
  (nsEscParagraphSeparator *> pure '\u2029') <|>
  nsEsc8Bit <|>
  nsEsc16Bit <|>
  nsEsc32Bit

/-! ## 6.1. Indentation Spaces -/

/-- [63] s-indent(n) -/
def sIndent (n : Int) : TokenParser Unit := do
  for _ in [0:n.toNat] do
    _ ← sSpace
  pure ()

/-- [64] s-indent-less-than(n) -/
def sIndentLessThan (n : Int) : TokenParser Unit := do
  let spaces ← count sSpace
  if spaces < n then return ()
  throwUnexpectedWithMessage none s!"Expected indentation < {n}"

/-- [65] s-indent-less-or-equal(n) -/
def sIndentLessOrEqual (n : Int) : TokenParser Unit := do
  let spaces ← count sSpace
  if spaces ≤ n then return ()
  throwUnexpected

/-- [203] c-directives-end -/
def cDirectivesEnd : TokenParser Unit :=
  discard <| chars "---"

/-- [204] c-document-end -/
def cDocumentEnd : TokenParser Unit :=
  discard <| chars "..."

/-- [206] c-forbidden -/
def cForbidden : TokenParser Unit := do
  startOfLine
  cDirectivesEnd <|> cDocumentEnd
  discard bChar <|> discard sWhite <|> discard endOfInput

/-! ## 6.2. Separation Spaces -/

/-- [66] s-separate-in-line -/
def sSeparateInLine : TokenParser String := do
  (do
    notFollowedBy cForbidden
    let ws ← takeMany1 sWhite
    pure (String.ofList ws.toList)) <|>
  startOfLine *> notFollowedBy cForbidden *> pure ""

/-! ## 6.3. Line Prefixes -/

/-- [68] s-block-line-prefix(n) -/
def sBlockLinePrefix (n : Int) : TokenParser Unit := do
  notFollowedBy cForbidden
  sIndent n

/-- [69] s-flow-line-prefix(n) -/
def sFlowLinePrefix (n : Int) : TokenParser String := do
  notFollowedBy cForbidden
  sIndent n
  let prefix? ← option? sSeparateInLine
  return prefix?.getD ""

/-- [67] s-line-prefix(n,c) -/
def sLinePrefix (n : Int) (c : Context) : TokenParser Unit :=
  match c with
  | .blockOut | .blockIn => sBlockLinePrefix n
  | .flowOut | .flowIn => discard (sFlowLinePrefix n)
  | _ => discard (sFlowLinePrefix n) -- blockKey/flowKey not specified, treat as flow

/-! ## 6.4. Empty Lines -/

/-- [70] l-empty(n,c) -/
def lEmpty (n : Int) (c : Context) : TokenParser Char := do
  sLinePrefix n c <|> discard (sIndentLessThan n)
  bAsLineFeed

/-! ## 6.5. Line Folding -/

/-- [71] b-l-trimmed(n,c) -/
def bLTrimmed (n : Int) (c : Context) : TokenParser String := do
  discard bNonContent
  let empties ← takeMany1 (lEmpty n c)
  -- Each empty line produces one '\n' in the output (spec [71]).
  return String.ofList (List.replicate empties.size '\n')

/-- [72] b-as-space -/
def bAsSpace : TokenParser Char := bBreak

/-- [73] b-l-folded(n,c) -/
def bLFolded (n : Int) (c : Context) : TokenParser String :=
  bLTrimmed n c <|> (bAsSpace *> pure " ")

/-- [74] s-flow-folded(n) -/
def sFlowFolded (n : Int) : TokenParser String := do
  optional sSeparateInLine
  let s ← bLFolded n .flowIn
  discard (sFlowLinePrefix n)
  return s

/-! ## 6.6. Comments -/

/-- [75] c-nb-comment-text -/
def cNbCommentText : TokenParser Unit := do
  discard cComment
  dropMany nbChar

/-- [76] b-comment -/
def bComment : TokenParser Unit := do
  discard bNonContent <|> discard endOfInput

/-- [77] s-b-comment -/
def sBComment : TokenParser Unit := do
  optional (sSeparateInLine *> optional cNbCommentText)
  bComment

/-- [78] l-comment -/
def lComment : TokenParser Unit := do
  discard sSeparateInLine
  optional cNbCommentText
  bComment

/-- [79] s-l-comments -/
def sLComments : TokenParser Unit := do
  sBComment <|> startOfLine
  dropMany (nonEmpty lComment)

/-! ## 6.7. Separation Lines -/

/-- [81] s-separate-lines(n) -/
def sSeparateLines (n : Int) : TokenParser Unit :=
  (sLComments *> discard (sFlowLinePrefix n)) <|> discard sSeparateInLine

/-- [80] s-separate(n,c) -/
def sSeparate (n : Int) (c : Context) : TokenParser Unit := do
  match c with
  | .blockOut | .blockIn | .flowOut | .flowIn => sSeparateLines n
  | .blockKey | .flowKey => discard sSeparateInLine

/-! ## 6.8. Directives -/

mutual

/-- [83] ns-reserved-directive -/
def nsReservedDirective : TokenParser Unit := do
  discard nsDirectiveName
  dropMany <| nonEmpty (sSeparateInLine *> discard nsDirectiveParameter)

/-- [84] ns-directive-name -/
def nsDirectiveName : TokenParser String := do
  let cs ← takeMany1 nsChar
  return String.ofList cs.toList

/-- [85] ns-directive-parameter -/
def nsDirectiveParameter : TokenParser String := do
  let cs ← takeMany1 nsChar
  return String.ofList cs.toList

/- ### 6.8.1. YAML Directives -/

/-- [86] ns-yaml-directive -/
def nsYamlDirective : TokenParser Directive := do
  discard <| chars "YAML"
  discard sSeparateInLine
  let version ← nsYamlVersion
  -- TODO: Change `nsYamlVersion` to parse `(Nat, Nat)` instead
  let parts := version.splitOn "."
  match parts with
  | [maj, min] =>
    let major := maj.toNat!
    let minor := min.toNat!
    return .yamlVersion major minor
  | _ => throwUnexpected

/-- [87] ns-yaml-version -/
def nsYamlVersion : TokenParser String := do
  let major ← takeMany1 nsDecDigit
  discard <| token '.'
  let minor ← takeMany1 nsDecDigit
  return String.ofList major.toList ++ "." ++ String.ofList minor.toList

/- ### 6.8.2. TAG Directives -/

end

/-! #### 6.8.2.1. Tag Handles -/

/-- [90] c-primary-tag-handle -/
def cPrimaryTagHandle : TokenParser String :=
  token '!' *> pure "!"

/-- [91] c-secondary-tag-handle -/
def cSecondaryTagHandle : TokenParser String :=
  chars "!!" *> pure "!!"

/-- [92] c-named-tag-handle -/
def cNamedTagHandle : TokenParser String := do
  discard cTag
  let cs ← takeMany1 nsWordChar
  discard cTag
  return "!" ++ String.ofList cs.toList ++ "!"

/-- [89] c-tag-handle -/
def cTagHandle : TokenParser String :=
  cNamedTagHandle <|> cSecondaryTagHandle <|> cPrimaryTagHandle

/-! #### 6.8.2.2. Tag Prefixes -/

/-- [94] c-ns-local-tag-prefix -/
def cNsLocalTagPrefix : TokenParser String := do
  discard cTag
  let cs ← takeMany nsUriChar
  return "!" ++ String.ofList cs.toList

/-- [95] ns-global-tag-prefix -/
def nsGlobalTagPrefix : TokenParser String := do
  let first ← nsTagChar
  let rest ← takeMany nsUriChar
  return String.ofList (first :: rest.toList)

/-- [93] ns-tag-prefix -/
def nsTagPrefix : TokenParser String :=
  cNsLocalTagPrefix <|> nsGlobalTagPrefix

/-- [88] ns-tag-directive -/
def nsTagDirective : TokenParser Directive := do
  discard <| chars "TAG"
  discard sSeparateInLine
  let handle ← cTagHandle
  discard sSeparateInLine
  let prefix_ ← nsTagPrefix
  -- Register handle→prefix in parser state for tag expansion
  modify fun st => { st with tagHandles := (handle, prefix_) :: st.tagHandles.filter (·.1 != handle) }
  return .tagDirective handle prefix_

/-- [82] l-directive -/
def lDirective : TokenParser Directive := do
  discard cDirective
  let dir ← nsYamlDirective <|> nsTagDirective <|> (nsReservedDirective *> pure default)
  sLComments
  return dir

/-! ## 6.9. Node Properties -/

/-! ### 6.9.1. Node Tags -/

/-- [98] c-verbatim-tag -/
def cVerbatimTag : TokenParser Tag := do
  discard <| chars "!<"
  let cs ← takeMany1 nsUriChar
  discard <| token '>'
  return ⟨String.ofList cs.toList⟩

/-- [99] c-ns-shorthand-tag -/
def cNsShorthandTag : TokenParser Tag := do
  let tag ← cTagHandle
  let cs ← takeMany1 nsTagChar
  let suffix := String.ofList cs.toList
  let st ← get
  if let some tagPrefix := st.tagHandles.lookup tag then
    return ⟨tagPrefix ++ suffix⟩
  else
    throwUnexpectedWithMessage none s!"The {tag} handle wasn't declared."

/-- [100] c-non-specific-tag -/
def cNonSpecificTag : TokenParser Tag :=
  token '!' *> pure ⟨"!"⟩

/-- [97] c-ns-tag-property -/
def cNsTagProperty : TokenParser Tag :=
  cVerbatimTag <|> cNsShorthandTag <|> cNonSpecificTag

/-! ### 6.9.2. Node Anchors -/

/-- [102] ns-anchor-char -/
def nsAnchorChar : TokenParser Char := do
  if ← test cFlowIndicator then throwUnexpected
  else nsChar

/-- [103] ns-anchor-name -/
def nsAnchorName : TokenParser String := do
  let cs ← takeMany1 nsAnchorChar
  return String.ofList cs.toList

/-- [101] c-ns-anchor-property -/
def cNsAnchorProperty : TokenParser Anchor := do
  discard cAnchor
  nsAnchorName

/-- [96] c-ns-properties(n,c) -/
def cNsProperties (n : Int) (c : Context) : TokenParser NodeProperties := do
  let tagFirst := do
    let tag ← cNsTagProperty
    let anchor? ← option? (sSeparate n c *> cNsAnchorProperty)
    return { tag := some tag, anchor := anchor? }
  let anchorFirst := do
    let anchor ← cNsAnchorProperty
    let tag? ← option? (sSeparate n c *> cNsTagProperty)
    return { tag := tag?, anchor := some anchor }
  tagFirst <|> anchorFirst

/-! ## 7.1. Alias Nodes -/

/-- [104] c-ns-alias-node -/
def cNsAliasNode : TokenParser Node := do
  discard cAlias
  let name ← nsAnchorName
  return .alias name

/-! ## 7.2. Empty Nodes -/

/-- [105] e-scalar -/
def eScalar (properties : NodeProperties := default) : TokenParser Node :=
  -- Question: should this inherit styles etc.?
  return .scalar properties .plain ""

/-- [106] e-node -/
def eNode : TokenParser Node :=
  eScalar

/-! ## 7.3. Flow Scalar Styles -/

/-- [107] nb-double-char -/
def nbDoubleChar : TokenParser Char :=
  cNsEscChar <|> (do
    if ← test (token '\\') then throwUnexpected
    else if ← test (token '"') then throwUnexpected
    else nbJson)

/-- [108] ns-double-char -/
def nsDoubleChar : TokenParser Char := do
  if ← test sWhite then throwUnexpected
  else nbDoubleChar

/-! ### 7.3.1. Double-Quoted Style -/

/-- [111] nb-double-one-line -/
def nbDoubleOneLine : TokenParser String := do
  notFollowedBy cForbidden
  let cs ← takeMany nbDoubleChar
  return String.ofList cs.toList

/-- [112] s-double-escaped(n) -/
def sDoubleEscaped (n : Int) : TokenParser String := do
  let pre ← takeMany sWhite
  discard cEscape
  discard bNonContent
  dropMany (lEmpty n .flowIn)
  discard <| sFlowLinePrefix n
  return String.ofList pre.toList

/-- [113] s-double-break(n) -/
def sDoubleBreak (n : Int) : TokenParser String :=
  sDoubleEscaped n <|> sFlowFolded n

/-- [114] nb-ns-double-in-line -/
def nbNsDoubleInLine : TokenParser String := do
  let parts ← takeMany (do
    let ws ← takeMany sWhite
    let c ← nsDoubleChar
    return String.ofList ws.toList ++ String.ofList [c])
  return String.join parts.toList

/-- [115] s-double-next-line(n) -/
partial def sDoubleNextLine (n : Int) : TokenParser String := do
  let fold ← sDoubleBreak n
  notFollowedBy cForbidden
  let rest? ← option? do
    let c ← nsDoubleChar
    let inline ← nbNsDoubleInLine
    let tail ← sDoubleNextLine n <|> do
      let ws ← takeMany sWhite
      return String.ofList ws.toList
    return String.ofList [c] ++ inline ++ tail
  return fold ++ rest?.getD ""

/-- [116] nb-double-multi-line(n) -/
def nbDoubleMultiLine (n : Int) : TokenParser String := do
  let inline ← nbNsDoubleInLine
  let rest ← sDoubleNextLine n <|> do
    notFollowedBy cForbidden
    let ws ← takeMany sWhite
    return String.ofList ws.toList
  return inline ++ rest

/-- [110] nb-double-text(n,c) -/
def nbDoubleText (n : Int) (c : Context) : TokenParser String :=
  match c with
  | .blockKey | .flowKey => nbDoubleOneLine
  | _ => nbDoubleMultiLine n

/-- [109] c-double-quoted(n,c) -/
def cDoubleQuoted (n : Int) (c : Context) (properties : NodeProperties := default) :
    TokenParser Node := do
  discard cDoubleQuote
  let text ← nbDoubleText n c
  discard cDoubleQuote
  -- Question: properties?
  return .scalar properties .doubleQuoted text

/-! ### 7.3.2. Single-Quoted Style -/

/-- [117] c-quoted-quote -/
def cQuotedQuote : TokenParser Char := do
  discard <| token '\''
  discard <| token '\''
  return '\''

/-- [118] nb-single-char -/
def nbSingleChar : TokenParser Char :=
  cQuotedQuote <|> (do
    if ← test (token '\'') then throwUnexpected
    else nbJson)

/-- [119] ns-single-char -/
def nsSingleChar : TokenParser Char := do
  if ← test sWhite then throwUnexpected
  else nbSingleChar

/-- [122] nb-single-one-line -/
def nbSingleOneLine : TokenParser String := do
  notFollowedBy cForbidden
  let cs ← takeMany nbSingleChar
  return String.ofList cs.toList

/-- [123] nb-ns-single-in-line -/
def nbNsSingleInLine : TokenParser String := do
  let parts ← takeMany (do
    notFollowedBy cForbidden
    let ws ← takeMany sWhite
    let c ← nsSingleChar
    return String.ofList ws.toList ++ String.ofList [c])
  return String.join parts.toList

/-- [124] s-single-next-line(n) -/
partial def sSingleNextLine (n : Int) : TokenParser String := do
  let fold ← sFlowFolded n
  let rest? ← option? do
    notFollowedBy cForbidden
    let c ← nsSingleChar
    let inline ← nbNsSingleInLine
    let tail ← sSingleNextLine n <|> do
      notFollowedBy cForbidden
      let ws ← takeMany sWhite
      return String.ofList ws.toList
    return String.ofList [c] ++ inline ++ tail
  return fold ++ rest?.getD ""

/-- [125] nb-single-multi-line(n) -/
def nbSingleMultiLine (n : Int) : TokenParser String := do
  let inline ← nbNsSingleInLine
  let rest ← sSingleNextLine n <|> do
    notFollowedBy cForbidden
    let ws ← takeMany sWhite
    return String.ofList ws.toList
  return inline ++ rest

/-- [121] nb-single-text(n,c) -/
def nbSingleText (n : Int) (c : Context) : TokenParser String :=
  match c with
  | .blockKey | .flowKey => nbSingleOneLine
  | _ => nbSingleMultiLine n

/-- [120] c-single-quoted(n,c) -/
def cSingleQuoted (n : Int) (c : Context) (properties : NodeProperties := default) :
    TokenParser Node := do
  discard cSingleQuote
  let text ← nbSingleText n c
  discard cSingleQuote
  return .scalar properties .singleQuoted text

/-! ### 7.3.3. Plain Style -/

/-- [128] ns-plain-safe-out -/
def nsPlainSafeOut : TokenParser Char := nsChar

/-- [129] ns-plain-safe-in -/
def nsPlainSafeIn : TokenParser Char := do
  notFollowedBy cFlowIndicator
  nsChar

/-- [127] ns-plain-safe(c) -/
def nsPlainSafe (c : Context) : TokenParser Char :=
  match c with
  | .flowOut | .blockKey => nsPlainSafeOut
  | .flowIn | .flowKey => nsPlainSafeIn
  | _ => nsPlainSafeOut

/-- [126] ns-plain-first(c) -/
def nsPlainFirst (c : Context) : TokenParser Char :=
  (do notFollowedBy cIndicator
      nsChar) <|>
  (do let ch ← token '?' <|> token ':' <|> token '-'
      discard <| lookAhead (nsPlainSafe c)
      return ch)

/-- [130] ns-plain-char(c) -/
def nsPlainChar (c : Context) : TokenParser Char :=
  -- ns-plain-safe(c) - ':' - '#'
  (do notFollowedBy (token ':')
      notFollowedBy (token '#')
      nsPlainSafe c)
  <|>
  (do
  -- preceding ns-char followed by '#'
    let prev? ← lookBehind
    let valid := match prev? with
      | some c => c != ' ' && c != '\t' && c != '\n' && c != '\r'
      | none => false
    if !valid then throwUnexpected
    discard (token '#')
    return '#')
  <|>
  -- ':' followed by ns-plain-safe(c)
  (do let ch ← token ':'
      discard <| lookAhead (nsPlainSafe c)
      return ch)

/-- [132] nb-ns-plain-in-line(c) -/
def nbNsPlainInLine (c : Context) : TokenParser String := do
  let parts ← takeMany (do
    let ws ← takeMany sWhite
    let ch ← nsPlainChar c
    return String.ofList ws.toList ++ String.ofList [ch])
  return String.join parts.toList

/-- [133] ns-plain-one-line(c) -/
def nsPlainOneLine (c : Context) : TokenParser String := do
  let first ← nsPlainFirst c
  let rest ← nbNsPlainInLine c
  return String.ofList [first] ++ rest

/-- [134] s-ns-plain-next-line(n,c) -/
def sNsPlainNextLine (n : Int) (c : Context) : TokenParser String := do
  let fold ← sFlowFolded n
  notFollowedBy cForbidden
  let ch ← nsPlainChar c
  let rest ← nbNsPlainInLine c
  return fold ++ String.ofList [ch] ++ rest

/-- [135] ns-plain-multi-line(n,c) -/
def nsPlainMultiLine (n : Int) (c : Context) : TokenParser String := do
  let first ← nsPlainOneLine c
  let rest ← takeMany (sNsPlainNextLine n c)
  return first ++ String.join rest.toList

/-- [131] ns-plain(n,c) -/
def nsPlain (n : Int) (c : Context) : TokenParser String :=
  match c with
  | .blockKey | .flowKey => nsPlainOneLine c
  | _ => nsPlainMultiLine n c

/-! ## 7.4. Flow Collection Styles -/

/-- [136] in-flow(c) -/
def inFlow (c : Context) : Context :=
  match c with
  | .flowIn | .flowOut | .blockIn | .blockOut => .flowIn
  | .blockKey | .flowKey => .flowKey

-- ### 7.4.1. Flow Sequences

-- ### 7.4.2. Flow Mappings

-- ## 7.5. Flow Nodes

-- Flow collections, flow mappings, flow nodes, and block nodes are mutually
-- recursive. They are grouped in a single mutual block so that forward
-- references resolve.

mutual

/-- [137] c-flow-sequence(n,c) -/
partial def cFlowSequence (n : Int) (c : Context) (properties : NodeProperties := default) :
    TokenParser Node := do
  discard cSequenceStart
  optional (sSeparate n c)
  let items ← optionD (nsSFlowSeqEntries n (inFlow c)) #[]
  discard cSequenceEnd
  return .sequence properties .flow items

/-- [138] ns-s-flow-seq-entries(n,c) -/
partial def nsSFlowSeqEntries (n : Int) (c : Context) : TokenParser (Array Node) := do
  let entry ← nsFlowSeqEntry n c
  optional (sSeparate n c)
  let rest ← optionD (do
    discard cCollectEntry
    optional (sSeparate n c)
    optionD (nsSFlowSeqEntries n c) #[]) #[]
  return #[entry] ++ rest

/-- [139] ns-flow-seq-entry(n,c) -/
partial def nsFlowSeqEntry (n : Int) (c : Context) : TokenParser Node :=
  (do
    let (k, v) ← nsFlowPair n c
    return .mapping default .flow #[(k, v)]) <|>
  nsFlowNode n c

/-- [140] c-flow-mapping(n,c) -/
partial def cFlowMapping (n : Int) (c : Context) (properties : NodeProperties := default) :
    TokenParser Node := do
  discard cMappingStart
  optional (sSeparate n c)
  let pairs ← optionD (nsSFlowMapEntries n (inFlow c)) #[]
  discard cMappingEnd
  return .mapping properties .flow pairs

/-- [141] ns-s-flow-map-entries(n,c) -/
partial def nsSFlowMapEntries (n : Int) (c : Context) :
    TokenParser (Array (Node × Node)) := do
  let entry ← nsFlowMapEntry n c
  optional (sSeparate n c)
  let rest ← optionD (do
    discard cCollectEntry
    optional (sSeparate n c)
    optionD (nsSFlowMapEntries n c) #[]) #[]
  return #[entry] ++ rest

/-- [142] ns-flow-map-entry(n,c) -/
partial def nsFlowMapEntry (n : Int) (c : Context) : TokenParser (Node × Node) :=
  (do discard cMappingKey
      notFollowedBy nsChar
      sSeparate n c
      nsFlowMapExplicitEntry n c) <|>
  nsFlowMapImplicitEntry n c

/-- [143] ns-flow-map-explicit-entry(n,c) -/
partial def nsFlowMapExplicitEntry (n : Int) (c : Context) : TokenParser (Node × Node) :=
  nsFlowMapImplicitEntry n c <|> do
    let k ← eNode
    let v ← eNode
    return (k, v)

/-- [144] ns-flow-map-implicit-entry(n,c) -/
partial def nsFlowMapImplicitEntry (n : Int) (c : Context) : TokenParser (Node × Node) :=
  nsFlowMapYamlKeyEntry n c <|>
  cNsFlowMapEmptyKeyEntry n c <|>
  cNsFlowMapJsonKeyEntry n c

/-- [145] ns-flow-map-yaml-key-entry(n,c) -/
partial def nsFlowMapYamlKeyEntry (n : Int) (c : Context) : TokenParser (Node × Node) := do
  let key ← nsFlowYamlNode n c
  let value ← (do optional (sSeparate n c); cNsFlowMapSeparateValue n c) <|> eNode
  return (key, value)

/-- [146] c-ns-flow-map-empty-key-entry(n,c) -/
partial def cNsFlowMapEmptyKeyEntry (n : Int) (c : Context) : TokenParser (Node × Node) := do
  let key ← eNode
  let value ← cNsFlowMapSeparateValue n c
  return (key, value)

/-- [147] c-ns-flow-map-separate-value(n,c) -/
partial def cNsFlowMapSeparateValue (n : Int) (c : Context) : TokenParser Node := do
  discard cMappingValue
  notFollowedBy (nsPlainSafe c)
  (do sSeparate n c; nsFlowNode n c) <|> eNode

/-- [148] c-ns-flow-map-json-key-entry(n,c) -/
partial def cNsFlowMapJsonKeyEntry (n : Int) (c : Context) : TokenParser (Node × Node) := do
  let key ← cFlowJsonNode n c
  let value ← (do optional (sSeparate n c); cNsFlowMapAdjacentValue n c) <|> eNode
  return (key, value)

/-- [149] c-ns-flow-map-adjacent-value(n,c) -/
partial def cNsFlowMapAdjacentValue (n : Int) (c : Context) : TokenParser Node := do
  discard cMappingValue
  (do optional (sSeparate n c); nsFlowNode n c) <|> eNode

/-- [150] ns-flow-pair(n,c) -/
partial def nsFlowPair (n : Int) (c : Context) : TokenParser (Node × Node) :=
  (do discard cMappingKey
      notFollowedBy nsChar
      sSeparate n c
      nsFlowMapExplicitEntry n c) <|>
  nsFlowPairEntry n c

/-- [151] ns-flow-pair-entry(n,c) -/
partial def nsFlowPairEntry (n : Int) (c : Context) : TokenParser (Node × Node) :=
  nsFlowPairYamlKeyEntry n c <|>
  cNsFlowMapEmptyKeyEntry n c <|>
  cNsFlowPairJsonKeyEntry n c

/-- [152] ns-flow-pair-yaml-key-entry(n,c) -/
partial def nsFlowPairYamlKeyEntry (n : Int) (c : Context) : TokenParser (Node × Node) := do
  let key ← nsSImplicitYamlKey .flowKey
  let value ← cNsFlowMapSeparateValue n c
  return (key, value)

/-- [153] c-ns-flow-pair-json-key-entry(n,c) -/
partial def cNsFlowPairJsonKeyEntry (n : Int) (c : Context) : TokenParser (Node × Node) := do
  let key ← cSImplicitJsonKey .flowKey
  let value ← cNsFlowMapAdjacentValue n c
  return (key, value)

/-- [156] ns-flow-yaml-content(n,c) -/
partial def nsFlowYamlContent (n : Int) (c : Context) (properties : NodeProperties := default) :
    TokenParser Node := do
  let s ← nsPlain n c
  return .scalar properties .plain s

/-- [157] c-flow-json-content(n,c) -/
partial def cFlowJsonContent (n : Int) (c : Context) (properties : NodeProperties := default) :
    TokenParser Node :=
  cFlowSequence n c properties <|>
    cFlowMapping n c properties <|>
    cSingleQuoted n c properties <|>
    cDoubleQuoted n c properties

/-- [158] ns-flow-content(n,c) -/
partial def nsFlowContent (n : Int) (c : Context) (properties : NodeProperties := default) :
    TokenParser Node :=
  nsFlowYamlContent n c properties <|> cFlowJsonContent n c properties

/-- [159] ns-flow-yaml-node(n,c) -/
partial def nsFlowYamlNode (n : Int) (c : Context) : TokenParser Node :=
  cNsAliasNode <|> nsFlowYamlContent n c <|> do
    let props ← cNsProperties n c
    (sSeparate n c *> nsFlowYamlContent n c props) <|>
    (do notFollowedBy (do optional (sSeparate n c); cFlowJsonContent n c)
        eScalar props)

/-- [154] ns-s-implicit-yaml-key(c) -/
partial def nsSImplicitYamlKey (c : Context) : TokenParser Node := do
  let node ← nsFlowYamlNode 0 c
  optional sSeparateInLine
  -- At most 1024 characters altogether (not enforced)
  return node

/-- [160] c-flow-json-node(n,c) -/
partial def cFlowJsonNode (n : Int) (c : Context) : TokenParser Node := do
  let props? ← option? do
    let props ← cNsProperties n c
    sSeparate n c
    return props
  cFlowJsonContent n c (props?.getD default)

/-- [155] c-s-implicit-json-key(c) -/
partial def cSImplicitJsonKey (c : Context) : TokenParser Node := do
  let node ← cFlowJsonNode 0 c
  optional sSeparateInLine
  -- At most 1024 characters altogether (not enforced)
  return node

/-- [161] ns-flow-node(n,c) -/
partial def nsFlowNode (n : Int) (c : Context) : TokenParser Node :=
  cNsAliasNode <|> nsFlowContent n c <|> do
    let props ← cNsProperties n c
    (sSeparate n c *> nsFlowContent n c props) <|> eScalar props

-- ## 8.1. Block Scalar Styles

-- ### 8.1.1. Block Scalar Headers

/-- [163] c-indentation-indicator -/
partial def cIndentationIndicator : TokenParser Nat := do
  let d ← tokenFilter fun c => c.toNat >= 0x31 && c.toNat <= 0x39
  return d.toNat - 0x30

-- #### 8.1.1.2. Block Chomping Indicator

/-- [164] c-chomping-indicator(t) -/
partial def cChompingIndicator : TokenParser Chomping :=
  (token '-' *> pure .strip) <|>
  (token '+' *> pure .keep) <|>
  pure .clip

/-- [162] c-b-block-header(t) -/
partial def cBBlockHeader (n : Int) : TokenParser (Nat × Chomping) := do
  let (rawM, t) ← (do
    let m ← cIndentationIndicator
    let t ← cChompingIndicator
    return (m, t)) <|> (do
    let t ← cChompingIndicator
    let m? ← option? cIndentationIndicator
    if let some m := m? then
      return (m, t)
    else
      let m ← detectScalarIndentation n
      return (m, t))
  let m : Nat := if n == -1 then rawM + 1 else rawM
  sBComment
  return (m, t)

/-- [165] b-chomped-last(t) -/
partial def bChompedLast (t : Chomping) : TokenParser String :=
  match t with
  | .strip => (discard bNonContent *> pure "") <|> (discard endOfInput *> pure "")
  | .clip | .keep => (discard bAsLineFeed *> pure "\n") <|> (discard endOfInput *> pure "")

/-- [169] l-trail-comments(n) -/
partial def lTrailComments (n : Int) : TokenParser Unit := do
  sIndentLessThan n
  cNbCommentText
  bComment
  dropMany (nonEmpty lComment)

/-- [167] l-strip-empty(n) -/
partial def lStripEmpty (n : Int) : TokenParser String := do
  dropMany (sIndentLessOrEqual n *> bNonContent)
  optional (lTrailComments n)
  return ""

/-- [168] l-keep-empty(n) -/
partial def lKeepEmpty (n : Int) : TokenParser String := do
  let lineBreaks ← takeMany (lEmpty n .blockIn)
  optional (lTrailComments n)
  return String.ofList lineBreaks.toList

/-- [166] l-chomped-empty(n,t) -/
partial def lChompedEmpty (n : Int) (t : Chomping) : TokenParser String :=
  match t with
  | .strip | .clip => lStripEmpty n
  | .keep => lKeepEmpty n

-- ### 8.1.2. Literal Style

partial def countSpaces : TokenParser Nat := do
  let nspace ← lookAhead <| count sSpace
  --return max 1 nspace
  return nspace

partial def decectInlineIndentation : TokenParser Nat := do
  countSpaces

partial def detectCollectionIndentation (n : Int) : TokenParser Nat := lookAhead do
  dropMany (nonEmpty lComment)
  let m ← countSpaces
  -- Spec [187]/[183]: entries are at s-indent(n+1+m), so m = abs_col - n - 1.
  -- Use Int arithmetic to avoid Nat underflow.
  return ((m : Int) - n - 1).toNat

partial def detectScalarIndentation (n : Int) : TokenParser Nat := lookAhead do
  dropMany nbChar
  discard bBreak
  let nSpaces ← takeMany do
    -- empty line starting with `sp` space characters
    let sp ← count sSpace
    -- dropMany sWhite
    discard bBreak
    return sp
  let maxEmptyPrefix : Nat := nSpaces.max?.getD 0
  let nspace? ← option? do
    notFollowedBy endOfInput
    sIndent n
    count sSpace
  if let some nspace := nspace? then
    if maxEmptyPrefix > nspace then
      throwUnexpectedWithMessage none "Empty line with more spaces than content indentation detected."
  let nspace : Nat :=
    nspace?.getD maxEmptyPrefix
  --optional do
  --  dropMany sWhite
  --  discard bBreak
  -- let nspace ← count sSpace
  let m : Nat :=
    if n = -1 then
      nspace
    else
      max 1 nspace
  return m

/-- Detect indentation level by peeking at the next non-empty line. -/
partial def autoDetectIndentation (n : Int) : TokenParser Nat := do
  let saved ← getStream
  dropMany (lEmpty n .blockIn)
  let spaces ← count sSpace
  setStream saved
  let m := spaces - n.toNat
  -- return if m > 0 then m else 1
  return m

/-- [171] l-nb-literal-text(n) -/
partial def lNbLiteralText (n : Int) : TokenParser String := do
  -- Each leading empty line produces one '\n' in the output (spec [171]).
  let empties ← takeMany (lEmpty n .blockIn)
  notFollowedBy cForbidden
  sIndent n
  let cs ← takeMany1 nbChar
  return String.ofList (List.replicate empties.size '\n') ++ String.ofList cs.toList

/-- [172] b-nb-literal-next(n) -/
partial def bNbLiteralNext (n : Int) : TokenParser String := do
  discard bAsLineFeed
  let text ← lNbLiteralText n
  return "\n" ++ text

/-- [173] l-literal-content(n,t) -/
partial def lLiteralContent (n : Int) (t : Chomping) : TokenParser String := do
  let content? ← option? do
    let first ← lNbLiteralText n
    let rest ← takeMany (bNbLiteralNext n)
    let trail ← bChompedLast t
    return first ++ String.join rest.toList ++ trail
  let trail ← lChompedEmpty n t
  return content?.getD "" ++ trail

/-- [170] c-l+literal(n) -/
partial def cLLiteral (n : Int) (properties? : Option NodeProperties) : TokenParser Node := do
  discard cLiteral
  let (m, t) ← cBBlockHeader n
  -- let m ← if m == 0 then autoDetectIndentation n else pure m
  let content ← lLiteralContent (n + m) t
  -- Apply chomping to trailing content
  --let content := match t with
  --  | .strip => (content.dropEndWhile (· == '\n')).toString
  --  | .clip =>
  --    let stripped := (content.dropEndWhile (· == '\n')).toString
  --    if stripped.length < content.length then stripped ++ "\n" else content
  --  | .keep => content
  return .scalar (properties?.getD default) .literal content

-- ### 8.1.3. Folded Style

/-- [175] s-nb-folded-text(n) -/
partial def sNbFoldedText (n : Int) : TokenParser String := do
  notFollowedBy cForbidden
  sIndent n
  let first ← nsChar
  let rest ← takeMany nbChar
  return String.ofList (first :: rest.toList)

/-- [176] l-nb-folded-lines(n) -/
partial def lNbFoldedLines (n : Int) : TokenParser String := do
  let first ← sNbFoldedText n
  let rest ← takeMany (do
    let fold ← bLFolded n .blockIn
    let line ← sNbFoldedText n
    return fold ++ line)
  return first ++ String.join rest.toList

/-- [177] s-nb-spaced-text(n) -/
partial def sNbSpacedText (n : Int) : TokenParser String := do
  sIndent n
  let w ← sWhite
  let rest ← takeMany nbChar
  return String.ofList (w :: rest.toList)

/-- [178] b-l-spaced(n) -/
partial def bLSpaced (n : Int) : TokenParser String := do
  discard bAsLineFeed
  let empties ← takeMany (lEmpty n .blockIn)
  return "\n" ++ String.ofList (empties.toList.map fun _ => '\n')

/-- [179] l-nb-spaced-lines(n) -/
partial def lNbSpacedLines (n : Int) : TokenParser String := do
  let first ← sNbSpacedText n
  let rest ← takeMany (do
    let br ← bLSpaced n
    let line ← sNbSpacedText n
    return br ++ line)
  return first ++ String.join rest.toList

/-- [180] l-nb-same-lines(n) -/
partial def lNbSameLines (n : Int) : TokenParser String := do
  let empties ← takeMany (lEmpty n .blockIn)
  let emptyStr := String.ofList (empties.toList.map fun _ => '\n')
  let content ← lNbFoldedLines n <|> lNbSpacedLines n
  return emptyStr ++ content

/-- [181] l-nb-diff-lines(n) -/
partial def lNbDiffLines (n : Int) : TokenParser String := do
  let first ← lNbSameLines n
  let rest ← takeMany (do
    discard bAsLineFeed
    let lines ← lNbSameLines n
    return "\n" ++ lines)
  return first ++ String.join rest.toList

/-- [182] l-folded-content(n,t) -/
partial def lFoldedContent (n : Int) (t : Chomping) : TokenParser String := do
  let content? ← option? do
    let lines ← lNbDiffLines n
    let trail ← bChompedLast t
    return lines ++ trail
  let trail ← lChompedEmpty n t
  return content?.getD "" ++ trail

/-- [174] c-l+folded(n) -/
partial def cLFolded (n : Int) (properties? : Option NodeProperties) : TokenParser Node := do
  discard cFolded
  let (m, t) ← cBBlockHeader n
  let content ← lFoldedContent (n + m) t
  return .scalar (properties?.getD default) .folded content

-- ## 8.2. Block Collection Styles

-- ### 8.2.1. Block Sequences

-- ### 8.2.2. Block Mappings

/-- [193] ns-s-block-map-implicit-key -/
partial def nsSBlockMapImplicitKey : TokenParser Node := do
  cSImplicitJsonKey .blockKey <|> nsSImplicitYamlKey .blockKey

/- ### 8.2.3. Block Nodes -/

/-- [190] c-l-block-map-explicit-key(n) -/
partial def cLBlockMapExplicitKey (n : Int) : TokenParser Node := do
  discard cMappingKey
  notFollowedBy nsChar
  sLBlockIndented n .blockOut

/-- [191] l-block-map-explicit-value(n) -/
partial def lBlockMapExplicitValue (n : Int) : TokenParser Node := do
  sIndent n
  discard cMappingValue
  sLBlockIndented n .blockOut

/-- [189] c-l-block-map-explicit-entry(n) -/
partial def cLBlockMapExplicitEntry (n : Int) : TokenParser (Node × Node) := do
  let key ← cLBlockMapExplicitKey n
  let value ← lBlockMapExplicitValue n <|> eNode
  return (key, value)

/-- [192] ns-l-block-map-implicit-entry(n) -/
partial def nsLBlockMapImplicitEntry (n : Int) : TokenParser (Node × Node) := do
  let key ← nsSBlockMapImplicitKey <|> eNode
  let value ← cLBlockMapImplicitValue n
  return (key, value)

/-- [194] c-l-block-map-implicit-value(n) -/
partial def cLBlockMapImplicitValue (n : Int) : TokenParser Node := do
  discard cMappingValue
  sLBlockNode n .blockOut <|> do
    let node ← eNode
    sLComments
    return node

/-- [188] ns-l-block-map-entry(n) -/
partial def nsLBlockMapEntry (n : Int) : TokenParser (Node × Node) := do
  cLBlockMapExplicitEntry n <|> nsLBlockMapImplicitEntry n

/-- [187] l+block-mapping(n) -/
partial def lBlockMapping (n : Int) (properties? : Option NodeProperties := none) :
    TokenParser Node := do
  let m : Nat ← detectCollectionIndentation n
  let pairs ← takeMany1 (sIndent (n + 1 + m) *> nsLBlockMapEntry (n + 1 + m))
  return .mapping (properties?.getD default) .block pairs

/-- [195] ns-l-compact-mapping(n) -/
partial def nsLCompactMapping (n : Int) (properties : NodeProperties := default) : TokenParser Node := do
  let pair ← nsLBlockMapEntry n
  let rest ← takeMany do
    sIndent n
    nsLBlockMapEntry n
  return .mapping properties .block (#[pair] ++ rest)

/-- [185] s-l+block-indented(n,c) -/
partial def sLBlockIndented (n : Int) (c : Context) : TokenParser Node := do
  (do
    let m ← decectInlineIndentation
    sIndent m
    (nsLCompactSequence (n + 1 + m) <|> nsLCompactMapping (n + 1 + m))) <|>
  sLBlockNode n c <|>
  (do
    let node ← eNode
    sLComments
    return node)

/-- [184] c-l-block-seq-entry(n) -/
partial def cLBlockSeqEntry (n : Int) : TokenParser Node := do
  discard cSequenceEntry
  notFollowedBy nsChar
  sLBlockIndented n .blockIn

/-- [183] l+block-sequence(n) -/
partial def lBlockSequence (n : Int) (properties? : Option NodeProperties := none) :
    TokenParser Node := do
  let m ← detectCollectionIndentation n
  let entries ← takeMany1 (sIndent (n + 1 + m) *> cLBlockSeqEntry (n + 1 + m))
  return .sequence (properties?.getD default) .block entries

/-- [186] ns-l-compact-sequence(n) -/
partial def nsLCompactSequence (n : Int) : TokenParser Node := do
  let node ← cLBlockSeqEntry n
  let rest ← takeMany do
    sIndent n
    cLBlockSeqEntry n
  -- Question: unclear if this is correct property and style
  return .sequence default .block (#[node] ++ rest)

/-- [201] seq-space(n,c) -/
partial def seqSpace (n : Int) (c : Context) (properties? : Option NodeProperties) :
    TokenParser Node := do
  match c with
  | .blockOut => lBlockSequence (n - 1) properties?
  | .blockIn => lBlockSequence n properties?
  | _ => throwUnexpected

/-- [200] s-l+block-collection(n,c) -/
partial def sLBlockCollection (n : Int) (c : Context) : TokenParser Node := do
  let properties? ← option? do
    _ ← sSeparate (n + 1) c
    -- Per spec [200], collection properties must be followed by s-l-comments.
    -- Try full c-ns-properties (multi-line separator) first. If that fails the
    -- lookAhead (e.g. because cNsProperties crossed a line break into the
    -- collection body reading a key's anchor), retry with inline-only separator
    -- so that `!!tag\n&key_anchor ...` correctly yields just the tag.
    let fullProps := do
      let props ← cNsProperties (n + 1) c
      lookAhead sLComments
      return props
    let inlineProps := do
      let tagFirst : TokenParser NodeProperties := do
        let tag ← cNsTagProperty
        let anchor? ← option? (sSeparateInLine *> cNsAnchorProperty)
        return { tag := some tag, anchor := anchor? }
      let anchorFirst : TokenParser NodeProperties := do
        let anchor ← cNsAnchorProperty
        let tag? ← option? (sSeparateInLine *> cNsTagProperty)
        return { tag := tag?, anchor := some anchor }
      let props ← tagFirst <|> anchorFirst
      lookAhead sLComments
      return props
    fullProps <|> inlineProps
  sLComments
  -- Question: Should `seqSpace` also take `properties?`
  seqSpace n c properties? <|> lBlockMapping n properties?

/-- [199] s-l+block-scalar(n,c) -/
partial def sLBlockScalar (n : Int) (c : Context) : TokenParser Node := do
  _ ← sSeparate (n + 1) c
  let properties? ← option? do
    let properties ← cNsProperties (n + 1) c
    _ ← sSeparate (n + 1) c
    pure properties
  cLLiteral n properties? <|> cLFolded n properties?

/-- [198] s-l+block-in-block(n,c) -/
partial def sLBlockInBlock (n : Int) (c : Context) : TokenParser Node := do
  sLBlockScalar n c <|> sLBlockCollection n c

/-- [197] s-l+flow-in-block(n) -/
partial def sLFlowInBlock (n : Int) : TokenParser Node := do
  _ ← sSeparate (n + 1) .flowOut
  notFollowedBy cForbidden
  let node ← nsFlowNode (n + 1) .flowOut
  sLComments
  return node

/-- [196] s-l+block-node(n,c) -/
partial def sLBlockNode (n : Int) (c : Context) : TokenParser Node := do
  sLBlockInBlock n c <|> sLFlowInBlock n

end -- mutual (flow collections + block nodes)

/-! ## 9.1. Documents -/

/-! ### 9.1.1. Document Prefix -/

/-- [202] l-document-prefix -/
def lDocumentPrefix : TokenParser Unit := do
  optional cByteOrderMark
  dropMany (nonEmpty lComment)

/-! ### 9.1.2. Document Markers -/

/-- [205] l-document-suffix -/
def lDocumentSuffix : TokenParser Unit := do
  cDocumentEnd
  sLComments

/-! ### 9.1.3. Bare Documents -/

/-- [207] l-bare-document -/
def lBareDocument : TokenParser Document := do
  notFollowedBy cForbidden
  let node ← sLBlockNode (-1) .blockIn
  return { root := node }

/-! ### 9.1.4. Explicit Documents -/

/-- [208] l-explicit-document -/
def lExplicitDocument : TokenParser Document := do
  cDirectivesEnd
  let doc ← lBareDocument <|> do
    let node ← eNode
    sLComments
    -- empty document
    return { root := some node }
  return { doc with explicitStart := true }

/-! ### 9.1.5. Directives Documents -/

/-- Check if the list of directives is valid according to the spec (6.8.1 and 6.8.2). -/
def validateDirectives (dirs : Array Directive) : TokenParser Unit := do
  let mut hasYamlVersion : Bool := false
  let mut tagHandles : Array String := #[]
  for dir in dirs do
    match dir with
    | .yamlVersion _ _ =>
      if hasYamlVersion then
        throwUnexpectedWithMessage none
          "The YAML directive must only be given at most once per document."
      else
        hasYamlVersion := true
    | .tagDirective handle _ =>
      if handle ∈ tagHandles then
        throwUnexpectedWithMessage none
          "The TAG directive must only be given at most once per handle in the same document."
      else
        tagHandles := tagHandles.push handle

/-- [209] l-directive-document -/
def lDirectiveDocument : TokenParser Document := do
  let dirs ← takeMany1 lDirective
  validateDirectives dirs
  lExplicitDocument

/-! ## 9.2. Streams -/

def resetTagHandles : TokenParser Unit :=
  modify fun st => { st with tagHandles := defaultTagHandles }

/-- [210] l-any-document -/
def lAnyDocument : TokenParser Document := do
  -- Reset TAG handles to spec defaults before each document
  resetTagHandles
  lDirectiveDocument <|> lExplicitDocument <|> lBareDocument

/-- [211] l-yaml-stream -/
def lYamlStream : TokenParser Stream := do
  dropMany (nonEmpty lDocumentPrefix)
  let document? ← option? lAnyDocument
  -- Each iteration returns (hadDocSuffix, nextDoc?)
  let results ← foldl (α := (Bool × Option Document))
      (fun docs result ↦ docs.push result) #[] do
    (do
      discard <| takeMany1 lDocumentSuffix
      discard <| takeMany (nonEmpty lDocumentPrefix)
      let doc? ← option? lAnyDocument
      return (true, doc?)
    ) <|>
    (cByteOrderMark *> pure (false, none)) <|>
    (nonEmpty lComment *> pure (false, none)) <|>
    (do resetTagHandles; let doc ← lExplicitDocument; return (false, some doc))
  -- Build document array, setting explicitEnd on docs followed by doc suffix
  let mut documents := document?.toArray
  for (hadSuffix, doc?) in results do
    -- If this iteration started with `...`, mark previous doc as explicit end
    if hadSuffix then
      if documents.size > 0 then
        let i := documents.size - 1
        documents := documents.modify i fun d => { d with explicitEnd := true }
    if let some doc := doc? then
      documents := documents.push doc
  return { documents }

/-- Ensures that `input` ends with `\n`, appending it if necessary. -/
def ensureTrailingNewline (input : String) : String :=
  if ! input.endsWith '\n' then input ++ "\n" else input

def tokenParseEvents (input : String) : Except TokenParseError (Array Event) :=
  match (lYamlStream.run (ensureTrailingNewline input)) with
  | .ok s stream =>
    if s.isEmpty then
      .ok stream.events
    else
      .error { message := s!"Parsing succeeded, but did not consume the full input." }
  | .error s msg =>
    .error { message := s!"parse failed on {s} with: {msg}" }

end Yaml
