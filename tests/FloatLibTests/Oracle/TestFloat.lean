/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Runtime
import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Runtime
import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
import FloatLib.Floats.Formats.BinaryInterchange.Operations.Classification.Runtime
import FloatLib.Floats.Formats.BinaryInterchange.Operations.Compare.Predicates.Runtime
import FloatLib.Floats.Formats.BinaryInterchange.Operations.Runtime
import FloatLibTests.Oracle.Arithmetic
import FloatLibTests.Oracle.Parsing
meta import FloatLib.Floats.Formats.BinaryInterchange.Operations.Classification.Runtime
meta import FloatLibTests.Oracle.Parsing

/-!
# Berkeley TestFloat stream checker

This executable consumes function-mode output from Berkeley TestFloat's `testfloat_gen`.
One generic implementation checks binary16, binary32, binary64, and binary128. Results are
compared bit-for-bit, except that the NaN result of an arithmetic operation, a conversion or a
rounding to integral may differ from the expected one in payload and sign, because IEEE 754 does
not prescribe one payload-propagation encoding; quiet and signaling NaNs remain distinct there.
The sign operations, which IEEE 754-2019 §5.5.1 defines on the encoding, signaling NaNs included,
must give the expected word exactly.
The IBM FPgen adapter (`tests/oracles/ibm_fpgen.py`) writes its vectors in the same form, the sign
operations and classification queries included, which TestFloat does not generate.

The checker also compares all five IEEE exception flags. It expects TestFloat to use tininess
after rounding, matching the `Model` operations with `status := true`. Rounding follows
TestFloat's five directions; `near_maxMag` is nearest with ties away from zero.

Every vector runs FloatLib's own operation, and the flags compared are the ones that operation
reports. Arithmetic, remainder, integral rounding and conversions run the logical `Model`
operation with `status := true`, which gives the value and the flags. The comparisons run
`Model.compareQuiet` (`eq`, `le_quiet`, `lt_quiet`) and `Model.compareSignaling` (`eq_signaling`,
`le`, `lt`), which give the truth value and the invalid flag. The sign operations `Model.copy`,
`Model.neg` and `Model.abs` (IEEE 754-2019 §5.5.1) and the classification queries (§5.7.2) report
no flag, also for a signaling NaN, so their vectors pass only when they expect none.

Arithmetic vectors of binary16, binary32, binary64 and binary128 (addition,
subtraction, multiplication, division, square root and FMA) also run on the configured type with
that layout, `Binary16` to `Binary128`, as user code calls it without status:
`ExecFloat.Binary.add x y (mode := m)` and its siblings (`Arithmetic.configured?`). In
nearest-even, and for square root in nearest-away too, that is the kernel the planner selected for
the type, the one the operators run; in the other directions it is the compiled model path. Its
word is compared with the expected one by the same NaN rule, and `configured_mismatches` counts the
disagreements. For these six operations on these four formats (`configuredRequired`), a campaign
fails unless every vector also ran on the configured type (`configured_cases` equals `cases`),
whether or not `Arithmetic.configured?` finds the type. The opt-in `NativeFPU.Unchecked` host API
is not run.

Reference: For the IEEE 754 conventions in C, see ISO/IEC 9899:2024 (WG14 N3220), §F.2.2 and
§F.10 paragraph 17. The payload-selection ambiguity is discussed in Agner Fog, NaN payload
propagation — unresolved issues (2018), “What should happen when two payloads are combined?”.
-/

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLibTests.Oracle

namespace FloatLibTests.Oracle.TestFloat

open Parsing

inductive Operation where
  | add
  | sub
  | mul
  | div
  | mulAdd
  | sqrt
  | rem
  | roundToInt
  | eq
  | le
  | lt
  | eqSignaling
  | leQuiet
  | ltQuiet
  | copy
  | neg
  | abs
  | isSignaling
  | isSubnormal
  | isNormal
  | isInfinite
  | isFinite
  | isNaN
  | isZero
  | signBit
  | cast (destination : FloatFormat)
  deriving Repr

def Operation.parse? : String → Option Operation
  | "add" => some .add
  | "sub" => some .sub
  | "mul" => some .mul
  | "div" => some .div
  | "mulAdd" => some .mulAdd
  | "sqrt" => some .sqrt
  | "rem" => some .rem
  | "roundToInt" => some .roundToInt
  | "eq" => some .eq
  | "le" => some .le
  | "lt" => some .lt
  | "eq_signaling" => some .eqSignaling
  | "le_quiet" => some .leQuiet
  | "lt_quiet" => some .ltQuiet
  | "copy" => some .copy
  | "neg" => some .neg
  | "abs" => some .abs
  | "isSignaling" => some .isSignaling
  | "isSubnormal" => some .isSubnormal
  | "isNormal" => some .isNormal
  | "isInfinite" => some .isInfinite
  | "isFinite" => some .isFinite
  | "isNaN" => some .isNaN
  | "isZero" => some .isZero
  | "signBit" => some .signBit
  | "to_bf16" => some (.cast .bfloat16)
  | "to_f16" => some (.cast .binary16)
  | "to_f32" => some (.cast .binary32)
  | "to_f64" => some (.cast .binary64)
  | "to_f128" => some (.cast .binary128)
  | _ => none

def parseRoundingMode? : String → Option Model.IEEERoundingMode
  | "near_even" => some .nearest
  | "near_maxMag" => some .nearestAway
  | "minMag" => some .towardZero
  | "min" => some .down
  | "max" => some .up
  | _ => none

def formatName? : String → Option FloatFormat
  | "bf16" => some .bfloat16
  | "f16" => some .binary16
  | "f32" => some .binary32
  | "f64" => some .binary64
  | "f128" => some .binary128
  | _ => none

def statusBits (status : FloatLib.Numerics.IEEEStatus) : Nat :=
  (if status.inexact then 1 else 0) +
  (if status.underflow then 2 else 0) +
  (if status.overflow then 4 else 0) +
  (if status.divideByZero then 8 else 0) +
  (if status.invalid then 16 else 0)

def sameResult {format : FloatFormat}
    (actual : Model format) (expectedBits : Nat) : Bool :=
  let expected := Model.ofNatBits (fmt := format) expectedBits
  if Model.isNaN actual && Model.isNaN expected then
    Model.isSignaling actual == Model.isSignaling expected
  else
    actual.toNatBits == expected.toNatBits

/-- The arithmetic operation that a configured type runs for a TestFloat operation. -/
def Operation.arithmetic? : Operation → Option Arithmetic
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .div => some .div
  | .sqrt => some .sqrt
  | .mulAdd => some .fma
  | _ => none

/-- The IEEE 754-2019 §5.5.1 sign operation that a TestFloat operation names, on its operand. -/
def Operation.sign? {format : FloatFormat} : Operation → Model format → Option (Model format)
  | .copy, x => some (Model.copy x)
  | .neg, x => some (Model.neg x)
  | .abs, x => some (Model.abs x)
  | _, _ => none

/-- The IEEE 754-2019 §5.7.2 query that a TestFloat operation names, on its operand. -/
def Operation.query? {format : FloatFormat} : Operation → Model format → Option Bool
  | .isSignaling, x => some (Model.isSignaling x)
  | .isSubnormal, x => some (Model.isSubnormal x)
  | .isNormal, x => some (Model.isNormal x)
  | .isInfinite, x => some (Model.isInfinite x)
  | .isFinite, x => some (Model.isFinite x)
  | .isNaN, x => some (Model.isNaN x)
  | .isZero, x => some (Model.isZero x)
  | .signBit, x => some (Model.signBit x)
  | _, _ => none

/-- The IEEE 754-2019 §5.11 comparison that a TestFloat operation names, on its operands: `eq`,
`le_quiet` and `lt_quiet` are quiet, `eq_signaling`, `le` and `lt` signaling. -/
def Operation.comparison? {format : FloatFormat} :
    Operation → Model format → Model format → Option FloatLib.Numerics.IEEEComparison.Result
  | .eq, x, y => some (Model.compareQuiet .equal x y)
  | .leQuiet, x, y => some (Model.compareQuiet .lessEqual x y)
  | .ltQuiet, x, y => some (Model.compareQuiet .less x y)
  | .eqSignaling, x, y => some (Model.compareSignaling .equal x y)
  | .le, x, y => some (Model.compareSignaling .lessEqual x y)
  | .lt, x, y => some (Model.compareSignaling .less x y)
  | _, _, _ => none

structure Check where
  valueMatches : Bool
  flagsMatch : Bool
  actualValue : Nat
  expectedValue : Nat
  actualFlags : Nat
  expectedFlags : Nat
  /-- The result word of the configured type, for the arithmetic of a format that has one. -/
  configuredValue : Option Nat := none
  /-- Whether that word matches the expected result by the same NaN rule. -/
  configuredMatches : Bool := true

/-- The check of a result word, where `valueMatches` says whether it is the expected one, and of
the flags that its operation reported. -/
def Check.of (valueMatches : Bool) (actualValue expectedValue : Nat)
    (status : FloatLib.Numerics.IEEEStatus) (expectedFlags : Nat) : Check :=
  { valueMatches
    flagsMatch := statusBits status == expectedFlags
    actualValue
    expectedValue
    actualFlags := statusBits status
    expectedFlags }

/-- Whether the value, the flags or the configured word disagree with the expected ones. -/
def Check.mismatch (check : Check) : Bool :=
  !check.valueMatches || !check.flagsMatch || !check.configuredMatches

/-- Check a floating-point result and the flags that its operation reported. -/
def checkFloat {format : FloatFormat} (value : Model format)
    (status : FloatLib.Numerics.IEEEStatus) (expectedValue expectedFlags : Nat) : Check :=
  .of (sameResult value expectedValue) value.toNatBits expectedValue status expectedFlags

/-- Check the value and the flags of an outcome. -/
def checkOutcome {format : FloatFormat}
    (outcome : Model.IEEEOutcome format)
    (expectedValue expectedFlags : Nat) : Check :=
  checkFloat outcome.value outcome.status expectedValue expectedFlags

/-- Check a Boolean result, as `0` or `1`, and the flags that its operation reported. -/
def checkBoolean (actual : Bool) (status : FloatLib.Numerics.IEEEStatus)
    (expectedValue expectedFlags : Nat) : Check :=
  let actualValue := if actual then 1 else 0
  .of (actualValue == expectedValue) actualValue expectedValue status expectedFlags

/-- Add the result of the configured type to the check of an arithmetic vector, given the operand
words. -/
def withConfigured (format : FloatFormat) (configured : Option Arithmetic.Run)
    (operation : Operation) (rounding : Model.IEEERoundingMode) (words : List Nat)
    (check : Check) : Check :=
  match configured, operation.arithmetic? with
  | some run, some arithmetic =>
      match run arithmetic rounding words with
      | some word =>
          { check with
            configuredValue := some word
            configuredMatches :=
              sameResult (Model.ofNatBits (fmt := format) word) check.expectedValue }
      | none => check
  | _, _ => check

def parseBits (name : String) (width : Nat) (text : String) : Except String Nat := do
  let some bits := parseHex? text
    | throw s!"invalid hexadecimal {name}: {text}"
  if bits < 2 ^ width then
    pure bits
  else
    throw s!"{name} exceeds its {width}-bit format: {text}"

def parseWord (format : FloatFormat) (text : String) : Except String Nat :=
  parseBits "floating-point field" format.bitWidth text

def parseFloat (format : FloatFormat) (text : String) : Except String (Model format) := do
  pure (Model.ofNatBits (fmt := format) (← parseWord format text))

def parseExpectedFloat (format : FloatFormat) (text : String) : Except String Nat :=
  parseBits "floating-point result" format.bitWidth text

def parseExpected (name text : String) : Except String Nat := do
  let some value := parseHex? text
    | throw s!"invalid hexadecimal {name}: {text}"
  pure value

def applyBinary? {format : FloatFormat}
    (operation : Operation) (rounding : Model.IEEERoundingMode)
    (left right : Model format) : Option (Model.IEEEOutcome format) :=
  match operation with
  | .add => some (Model.add left right (mode := rounding) (status := true))
  | .sub => some (Model.sub left right (mode := rounding) (status := true))
  | .mul => some (Model.mul left right (mode := rounding) (status := true))
  | .div => some (Model.div left right (mode := rounding) (status := true))
  | .rem => some (Model.remainder left right (status := true))
  | _ => none

def checkLine (format : FloatFormat) (configured : Option Arithmetic.Run) (operation : Operation)
    (rounding : Model.IEEERoundingMode) (line : String) : Except String Check := do
  match operation, fields line with
  | .cast destination, [inputText, expectedText, flagsText] =>
      let input ← parseFloat format inputText
      let expected ← parseExpectedFloat destination expectedText
      let flags ← parseExpected "flags" flagsText
      pure (checkOutcome
        (Model.cast format destination input rounding (status := true)) expected flags)
  | .sqrt, [inputText, expectedText, flagsText] =>
      let word ← parseWord format inputText
      let input := Model.ofNatBits (fmt := format) word
      let expected ← parseExpectedFloat format expectedText
      let flags ← parseExpected "flags" flagsText
      pure <| withConfigured format configured operation rounding [word] <|
        checkOutcome (Model.sqrt input (mode := rounding) (status := true)) expected flags
  | .roundToInt, [inputText, expectedText, flagsText] =>
      let input ← parseFloat format inputText
      let expected ← parseExpectedFloat format expectedText
      let flags ← parseExpected "flags" flagsText
      pure (checkOutcome (Model.roundToIntegral input rounding (status := true)) expected flags)
  | .mulAdd, [leftText, rightText, addendText, expectedText, flagsText] =>
      let leftWord ← parseWord format leftText
      let rightWord ← parseWord format rightText
      let addendWord ← parseWord format addendText
      let model := Model.ofNatBits (fmt := format)
      let expected ← parseExpectedFloat format expectedText
      let flags ← parseExpected "flags" flagsText
      let words := [leftWord, rightWord, addendWord]
      pure <| withConfigured format configured operation rounding words <|
        checkOutcome
          (Model.fma (model leftWord) (model rightWord) (model addendWord) (mode := rounding)
            (status := true))
          expected flags
  | .add, [leftText, rightText, expectedText, flagsText]
  | .sub, [leftText, rightText, expectedText, flagsText]
  | .mul, [leftText, rightText, expectedText, flagsText]
  | .div, [leftText, rightText, expectedText, flagsText]
  | .rem, [leftText, rightText, expectedText, flagsText] =>
      let leftWord ← parseWord format leftText
      let rightWord ← parseWord format rightText
      let left := Model.ofNatBits (fmt := format) leftWord
      let right := Model.ofNatBits (fmt := format) rightWord
      let expected ← parseExpectedFloat format expectedText
      let flags ← parseExpected "flags" flagsText
      let some outcome := applyBinary? operation rounding left right
        | throw s!"internal operation/arity mismatch: {repr operation}"
      pure <| withConfigured format configured operation rounding [leftWord, rightWord] <|
        checkOutcome outcome expected flags
  | _, [inputText, expectedText, flagsText] =>
      let input ← parseFloat format inputText
      let flags ← parseExpected "flags" flagsText
      -- The sign operations and the queries report no flag, also for a signaling NaN.
      if let some value := operation.sign? input then
        -- §5.5.1 defines these on the encoding, so the word is compared exactly, also for a NaN.
        let expected ← parseExpectedFloat format expectedText
        pure (.of (value.toNatBits == expected) value.toNatBits expected {} flags)
      else if let some actual := operation.query? input then
        let expected ← parseExpected "Boolean result" expectedText
        pure (checkBoolean actual {} expected flags)
      else
        throw s!"wrong field count for {repr operation}: 3"
  | _, [leftText, rightText, expectedText, flagsText] =>
      let left ← parseFloat format leftText
      let right ← parseFloat format rightText
      let expected ← parseExpected "Boolean result" expectedText
      let flags ← parseExpected "flags" flagsText
      let some result := operation.comparison? left right
        | throw s!"wrong field count for {repr operation}: 4"
      pure (checkBoolean result.value result.status expected flags)
  | _, input =>
      throw s!"wrong field count for {repr operation}: {input.length}"

structure Statistics where
  cases : Nat := 0
  valueMismatches : Nat := 0
  flagMismatches : Nat := 0
  parseErrors : Nat := 0
  /-- Vectors that also ran on the configured type. -/
  configuredCases : Nat := 0
  /-- Of those, the vectors whose configured result disagrees with the expected one. -/
  configuredMismatches : Nat := 0

/-- Whether every vector of a campaign must also run on the configured type: the six arithmetic
operations on binary16, binary32, binary64 and binary128, the formats whose configured types the
oracle runs. The list is kept apart from `Arithmetic.configured?`, so that a campaign of these
formats fails when that lookup misses its type. -/
def configuredRequired (format : FloatFormat) (operation : Operation) : Bool :=
  operation.arithmetic?.isSome &&
    [FloatFormat.binary16, .binary32, .binary64, .binary128].contains format

/-- Whether a campaign fails: no vector, a mismatch or a parse error, or, when `required`, a vector
that did not also run on the configured type. -/
def Statistics.failed (statistics : Statistics) (required : Bool) : Bool :=
  statistics.cases == 0 ||
  statistics.valueMismatches != 0 ||
  statistics.flagMismatches != 0 ||
  statistics.parseErrors != 0 ||
  statistics.configuredMismatches != 0 ||
  (required && statistics.configuredCases != statistics.cases)

#guard ({ cases := 3, configuredCases := 2 } : Statistics).failed true &&
  !({ cases := 3, configuredCases := 3 } : Statistics).failed true &&
  !({ cases := 3 } : Statistics).failed false &&
  configuredRequired .binary128 .add && !configuredRequired .binary128 .rem &&
  !configuredRequired .bfloat16 .add

def hexText (value : Nat) : String :=
  String.ofList (Nat.toDigits 16 value)

-- IEEE 754-2019 §5.5.1: copy, negate and abs keep every bit of a signaling NaN but the sign, which
-- they copy, flip and clear, and report no flag. Any other word fails, the operand's included.
#guard [Operation.copy, .neg, .abs].all fun operation =>
  [0x7f800001, 0xff800001].all fun word =>
    let expected : Nat :=
      match operation with
      | .neg => word ^^^ 0x80000000
      | .abs => word % 0x80000000
      | _ => word
    let mismatch (result : Nat) (flags : String) :=
      (checkLine .binary32 none operation .nearest s!"{hexText word} {hexText result} {flags}"
        ).toOption.map Check.mismatch
    mismatch expected "0" == some false && mismatch expected "10" == some true &&
      [word, word ^^^ 0x80000000, word ||| 0x400000].all fun other =>
        other == expected || mismatch other "0" == some true

def reportMismatch (caseNumber : Nat) (line : String) (check : Check) : IO Unit := do
  IO.eprintln s!"case {caseNumber}: {line.trimAscii.copy}"
  if !check.valueMatches then
    IO.eprintln
      s!"  result: actual={hexText check.actualValue} expected={hexText check.expectedValue}"
  if !check.flagsMatch then
    IO.eprintln
      s!"  flags: actual={hexText check.actualFlags} expected={hexText check.expectedFlags}"
  if let some word := check.configuredValue then
    if !check.configuredMatches then
      IO.eprintln s!"  configured: actual={hexText word} expected={hexText check.expectedValue}"

partial def checkStream (format : FloatFormat) (configured : Option Arithmetic.Run)
    (operation : Operation) (rounding : Model.IEEERoundingMode) (maximumReports : Nat) :
    IO Statistics := do
  let stdin ← IO.getStdin
  let rec loop (statistics : Statistics) (reports : Nat) : IO Statistics := do
    let line ← stdin.getLine
    if line.isEmpty then
      pure statistics
    else
      let caseNumber := statistics.cases + 1
      match checkLine format configured operation rounding line with
      | .ok check =>
          let mismatch := check.mismatch
          if mismatch && reports < maximumReports then
            reportMismatch caseNumber line check
          loop
            { cases := caseNumber
              valueMismatches :=
                statistics.valueMismatches + (if check.valueMatches then 0 else 1)
              flagMismatches :=
                statistics.flagMismatches + (if check.flagsMatch then 0 else 1)
              parseErrors := statistics.parseErrors
              configuredCases :=
                statistics.configuredCases + (if check.configuredValue.isSome then 1 else 0)
              configuredMismatches :=
                statistics.configuredMismatches + (if check.configuredMatches then 0 else 1) }
            (reports + if mismatch then 1 else 0)
      | .error message =>
          if reports < maximumReports then
            IO.eprintln s!"case {caseNumber}: {message}\n  input: {line.trimAscii.copy}"
          loop
            { statistics with
              cases := caseNumber
              parseErrors := statistics.parseErrors + 1 }
            (reports + 1)
  loop {} 0

def usage : String :=
  "usage: oracle testfloat {bf16|f16|f32|f64|f128} " ++
  "{add|sub|mul|div|mulAdd|sqrt|rem|roundToInt|eq|le|lt|" ++
  "eq_signaling|le_quiet|lt_quiet|copy|neg|abs|" ++
  "isSignaling|isSubnormal|isNormal|isInfinite|isFinite|isNaN|isZero|signBit|" ++
  "to_bf16|to_f16|to_f32|to_f64|to_f128} " ++
  "{near_even|near_maxMag|minMag|min|max} [MAX_REPORTS]"

def parseMaximumReports (text : String) : IO Nat :=
  match text.toNat? with
  | some value => pure value
  | none => throw <| IO.userError s!"invalid maximum report count: {text}"

/-- Check TestFloat vectors from standard input. -/
public def run (args : List String) : IO UInt32 := do
  let (formatText, operationText, roundingText, maximumReports) ←
    match args with
    | [format, operation, rounding] => pure (format, operation, rounding, 10)
    | [format, operation, rounding, maximum] =>
        pure (format, operation, rounding, ← parseMaximumReports maximum)
    | _ => throw <| IO.userError usage
  let format ←
    match formatName? formatText with
    | some value => pure value
    | none => throw <| IO.userError s!"unknown format: {formatText}\n{usage}"
  let operation ←
    match Operation.parse? operationText with
    | some value => pure value
    | none => throw <| IO.userError s!"unknown operation: {operationText}\n{usage}"
  let rounding ←
    match parseRoundingMode? roundingText with
    | some value => pure value
    | none => throw <| IO.userError s!"unknown rounding mode: {roundingText}\n{usage}"
  let statistics ←
    checkStream format (Arithmetic.configured? format) operation rounding maximumReports
  IO.println <|
    s!"RESULT format={formatText} operation={operationText} rounding={roundingText} " ++
    s!"cases={statistics.cases} value_mismatches={statistics.valueMismatches} " ++
    s!"flag_mismatches={statistics.flagMismatches} parse_errors={statistics.parseErrors} " ++
    s!"configured_cases={statistics.configuredCases} " ++
    s!"configured_mismatches={statistics.configuredMismatches}"
  pure <| if statistics.failed (configuredRequired format operation) then 1 else 0

end FloatLibTests.Oracle.TestFloat
