module

public meta import Lean.Elab.Command
public import Mathlib.Init
public import Lean.Parser.Command

/-!
# Specializing a bridge at Lean's two native widths

The shared proofs work with a binary descriptor. At the boundary, Lean instead has two types,
`Float32` and `Float`, with separate packed models and primitive word types. `native_width_pair`
states the bridge once and lets Lean check it separately in each of those two vocabularies.
-/

public meta section

namespace FloatLib.Floats

open Lean

private def nativeVocabulary : Array (String × String × String) := #[
  ("NativeFloat", "Float32", "Float"), ("nativeFloat", "float32", "float"),
  ("ConfiguredBinary", "Binary32", "Binary64"), ("nativeFormat", "binary32", "binary64"),
  ("StoredWord", "UInt32", "UInt64"), ("ofNativeBits", "ofBits32", "ofBits64")]

private def nativePart (single : Bool) (part : String) : String :=
  nativeVocabulary.foldl (init := part) fun text (marker, narrow, wide) =>
    text.replace marker (if single then narrow else wide)

private def nativeName (single : Bool) : Name → Name
  | .str parent part => .str (nativeName single parent) (nativePart single part)
  | other => other

/-- Native carrier, adapter name (`ofFloat32` or `ofFloat`), and configured type for roundoff. -/
def nativeRuleWidths : Array (Name × String × Name) :=
  #[true, false].map fun single =>
    (nativeName single `NativeFloat, nativePart single "ofNativeFloat",
      nativeName single `ConfiguredBinary)

private def specializeWidth (single : Bool) (body : Syntax) (law : Option Ident := none) : Syntax :=
  body.rewriteBottomUp fun node => Id.run do
    unless node.isIdent do return node
    let name := node.getId
    if name == `nativeLaw then
      if let some named := law then return named.raw
    let replacement := nativeName single name
    return if replacement == name then node else mkIdentFrom node replacement

/-- Run a command once for each native width. Only identifier fragments are specialized. -/
macro "native_width_pair " "in " body:command : command =>
  return ⟨mkNullNode #[specializeWidth true body.raw, specializeWidth false body.raw]⟩

/-- Declare a binary32/binary64 pair with the two stated names and their own documentation.
In the declaration body `nativeLaw` stands for the name; `NativeFloat`, `nativeFloat`,
`ConfiguredBinary`, `nativeFormat`, `StoredWord` and `ofNativeBits` stand for the native type, its
lower-case spelling, configured type, descriptor, unsigned word type and FloatLib's `ofBits32` or
`ofBits64` (not Lean's native `ofBits`). These markers may occur in names such as
`Model.toModel_ofNativeFloatModel`. Numerals, strings and unmarked names are unchanged.
The attributes, binders, statement and proof are written as an ordinary declaration. -/
macro "native_width_pair " doc32:docComment name32:ident &" and " doc64:docComment name64:ident
    " where " body:command : command => do
  unless body.raw.getKind == ``Lean.Parser.Command.declaration do
    Macro.throwErrorAt body "expected a definition or theorem named `nativeLaw`"
  unless body.raw[1].getKind == ``Lean.Parser.Command.definition ||
      body.raw[1].getKind == ``Lean.Parser.Command.«theorem» do
    Macro.throwErrorAt body "expected a definition or theorem"
  unless body.raw[1][1][0].getId == `nativeLaw do
    Macro.throwErrorAt body "expected the declaration name `nativeLaw`"
  let specialize (single : Bool) (law : Ident) (doc : TSyntax ``Lean.Parser.Command.docComment) :=
    let result := specializeWidth single body.raw (some law)
    result.modifyArg 0 (·.setArg 0 (mkNullNode #[doc.raw]))
  return ⟨mkNullNode #[specialize true name32 doc32, specialize false name64 doc64]⟩

end FloatLib.Floats
