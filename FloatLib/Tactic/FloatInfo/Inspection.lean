/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Tactic.FloatInfo.Profile
public meta import Lean.Meta.Eval
public import FloatLib.Kernels.Selection.Report
public import FloatLib.Numerics.Executable.Conversion.Core
public import FloatLib.Kernels.Execution.Operations
public import FloatLib.Tactic.FloatInfo.Profile
public import Aesop

/-!
# Inspecting proof-carrying capabilities and backend plans

Capability inspection reads the same instances that execution uses. It reports the installed
conversions, which universal operations exist, the planning policy, the candidate each capability
selected, and the planner decisions behind that selection. The selected candidate comes from the
capability itself, while diagnostic assessments rerun the shared selector on the capability's
candidate estimates and policy.
-/

@[expose] public section

namespace FloatLib.Floats.ExecFloat.Inspection

open Lean
open Lean.Meta

/--
Synthesize a two-parameter capability whose second parameter is an output exact domain.

Both `ExactDecoder` and `Quantizer` have this shape. Returning the instantiated output parameter
lets the report show the domain the execution instance selects, with no family-written prose.
-/
private meta def outputExactDomain?
    (className : Name) (valueType : Expr) : MetaM (Option Expr) := do
  let exactType ← mkFreshTypeMVar
  let capabilityClass ← mkConstWithFreshMVarLevels className
  let capabilityType := mkApp2 capabilityClass valueType exactType
  let some _ ← synthInstance? capabilityType
    | return none
  return some (← instantiateMVars exactType)

/-- Render a synthesized exact-domain type using the caller's normal pretty-printer options. -/
private meta def exactDomainDescription (exactType : Expr) : MetaM String :=
  return toString (← ppExpr exactType)

/--
The destination quantizer and rounding-mode instances of a destination, with the mode type,
as the arguments `quantizer`, `Mode`, `modes` that `DefaultQuantizer` and `RoundingModes.Policy`
take after the destination and its exact domain.
-/
private meta def roundingModes?
    (destination exactType : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let quantizerClass ←
    mkConstWithFreshMVarLevels ``FloatLib.Floats.ExecFloat.Quantizer
  let some quantizer ←
      synthInstance? (mkApp2 quantizerClass destination exactType)
    | return none
  let modeType ← mkFreshExprMVar (mkSort Level.one)
  let modesClass ←
    mkConstWithFreshMVarLevels ``FloatLib.Floats.ExecFloat.RoundingModes
  let some modes ←
      synthInstance? (mkApp4 modesClass destination exactType quantizer modeType)
    | return none
  return some (quantizer, ← instantiateMVars modeType, modes)

/-- Whether a destination quantizer has an installed default context. -/
private meta def hasDefaultQuantizer
    (destination exactType : Expr) : MetaM Bool := do
  let some (quantizer, modeType, modes) ← roundingModes? destination exactType
    | return false
  let defaultClass ←
    mkConstWithFreshMVarLevels ``FloatLib.Floats.ExecFloat.DefaultQuantizer
  let capabilityType := mkApp5 defaultClass destination exactType quantizer modeType modes
  return (← synthInstance? capabilityType).isSome

/--
Render the type of the `(context := ...)` option of conversions into a destination, its
`RoundingModes.Policy`, or `none` when it is `Unit`, which leaves nothing to choose. For a
destination without rounding directions the policy is the quantizer context itself.
-/
private meta def quantizerContextDescription?
    (destination exactType : Expr) : MetaM (Option String) := do
  let some (quantizer, modeType, modes) ← roundingModes? destination exactType
    | throwError "conversion inspection lost the synthesized destination quantizer"
  let policyProjection ←
    mkConstWithFreshMVarLevels ``FloatLib.Floats.ExecFloat.RoundingModes.Policy
  let policyType := mkApp5 policyProjection destination exactType quantizer modeType modes
  let policyType ← instantiateMVars (← withTransparency .all <| whnf policyType)
  if policyType.isConstOf ``PUnit then
    return none
  return some (toString (← ppExpr policyType))

/-- Whether conversions into `destination` take a rounding direction, a mode type other than
`NoRoundingDirection`. -/
private meta def hasRoundingModes (destination exactType : Expr) : MetaM Bool := do
  let some (_, modeType, _) ← roundingModes? destination exactType
    | return false
  let modeType ← instantiateMVars (← withTransparency .all <| whnf modeType)
  return !modeType.isConstOf ``FloatLib.Floats.ExecFloat.NoRoundingDirection

/--
Describe the explicit conversions installed for one value type by the calls that use them.

Decoding and rounding are inspected independently. A type with only an exact decoder can be the
source of a conversion or an operand of mixed arithmetic, and a type with only a destination
quantizer can be a target. A target without a default context needs a `(context := ...)` argument,
and a `Unit` context leaves no option to choose.
-/
meta def conversions (valueType : Expr) : MetaM (List InfoEntry) := do
  let sourceExact? ←
    outputExactDomain? ``FloatLib.Floats.ExecFloat.ExactDecoder valueType
  let destinationExact? ←
    outputExactDomain? ``FloatLib.Floats.ExecFloat.Quantizer valueType
  let exactValue ←
    match sourceExact? with
    | some exactType => pure s!"{← exactDomainDescription exactType}; decoding never rounds"
    | none => pure "none; values of this type are not a conversion source"
  let target ←
    match destinationExact? with
    | some exactType => do
        let hasDefault ← hasDefaultQuantizer valueType exactType
        let options ←
          match ← quantizerContextDescription? valueType exactType, hasDefault with
          | none, true =>
              pure <| if ← hasRoundingModes valueType exactType then "it takes no context options"
                else "it takes no conversion options"
          | none, false =>
              pure "its context is `Unit` and has no default, so pass `(context := ())`"
          | some context, true => pure s!"the destination context {context} has a default"
          | some context, false =>
              pure s!"the destination context {context} has no default, so pass `(context := ...)`"
        pure <|
          s!"`cast` and `ExecFloat.convert` round once into this type from " ++
            s!"{← exactDomainDescription exactType}; {options}"
    | none => pure "none; nothing converts into this type"
  -- The mixed operations reject operands that IEEE 754's formatOf operations accept, so the
  -- entry says so wherever they apply.
  let failures :=
    "a non-finite operand fails, and so does a division by zero, where IEEE arithmetic would " ++
      "return an infinity, a NaN or, for a finite number divided by an infinity, a zero"
  let mixed :=
    match sourceExact?, destinationExact? with
    | some _, some _ =>
        "as an operand or as the named target of `ExecFloat.Mixed.add`, `sub`, `mul`, `div`, " ++
          "and `fma`: operands decode exactly and map into the target's exact domain through " ++
          s!"`ExactMap`, the operation is exact, and the result rounds once; {failures}"
    | none, some _ =>
        "as the named target of `ExecFloat.Mixed.add`, `sub`, `mul`, `div`, and `fma`, when " ++
          "every operand decodes exactly and maps into this type's exact domain through " ++
          s!"`ExactMap`; the result rounds once, and {failures}"
    | some _, none =>
        "as an operand of `ExecFloat.Mixed.add`, `sub`, `mul`, `div`, and `fma`, with another " ++
          s!"type named as the target; {failures}"
    | none, none =>
        "none; use the family's own operations and conversions"
  pure
    [ ⟨"exact value", exactValue⟩
    , ⟨"as a target", target⟩
    , ⟨"mixed arithmetic", mixed⟩
    , ⟨"implicit promotion", "none; a result of another type always names its target"⟩
    ]

/-- Collapse each run of whitespace in `text` to one space and drop it at both ends. -/
private meta def collapseWhitespace (text : String) : String :=
  (text.foldl
      (fun (state : String × Bool) c =>
        if c.isWhitespace then (state.1, true)
        else ((if state.2 && !state.1.isEmpty then state.1.push ' ' else state.1).push c, false))
      ("", false)).1

/--
The inspected type as the command wrote it: the source text of the reference syntax, which
`FloatInfo.Command.withElaboratedType` sets to the type, with whitespace runs collapsed.
-/
meta def subjectText : MetaM String := do
  let ref ← getRef
  let text :=
    match ref.getSubstring? (withLeading := false) (withTrailing := false) with
    | some source => source.toString
    | none => toString ref.prettyPrint
  return collapseWhitespace text

/-- Attach synthesized conversion capabilities to a family-authored format profile. -/
meta def withConversions
    (profile : FormatProfile) (valueType : Expr) : MetaM FormatProfile := do
  if floatlib.floatInfo.errors.get (← getOptions) then
    return profile
  return { profile with conversions := ← conversions valueType }

/--
Recover the configured family encoded by an `ExecFloat` value type.

The check recognizes a `Subtype` predicate of the form `fun _ => ExecFloatTag family`.
It recovers the tag without checking that the underlying carrier is the code type of `family`.
-/
meta def execFamily? (valueType : Expr) : MetaM (Option Expr) := do
  let unfolded ← withTransparency .reducible <| whnf valueType
  unless unfolded.isAppOfArity ``Subtype 2 do
    return none
  let predicate := unfolded.getAppArgs[1]!
  unless predicate.isLambda do
    return none
  let tag := predicate.bindingBody!
  unless tag.isAppOfArity ``FloatLib.Floats.ExecFloatTag 1 do
    return none
  return some tag.getAppArgs[0]!

/-- Read the descriptor and plan of a configured family applied to descriptor, code and plan. -/
meta def configuredFormatPlan? (familyName : Name) (family : Expr) : Option (Expr × Expr) :=
  if family.isAppOfArity familyName 3 then
    some (family.getAppArgs[0]!, family.getAppArgs[2]!)
  else none

/--
Recover an `ExecFloat` family that is an application of `familyName` to `arity` arguments,
together with those arguments. The returned array is safe to index below `arity`.
-/
meta def execFamilyApplication?
    (familyName : Name) (arity : Nat) (valueType : Expr) :
    MetaM (Option (Expr × Array Expr)) := do
  let some family ← execFamily? valueType
    | return none
  unless family.isAppOfArity familyName arity do
    return none
  return some (family, family.getAppArgs)

/-- Capability class corresponding to one universal operation. -/
private meta def capabilityClass : Backend.Operation → Name
  | .add => ``Add
  | .sub => ``Sub
  | .mul => ``Mul
  | .div => ``Div
  | .sqrt => ``Sqrt
  | .fma => ``Fma

/-- Candidate-set projection corresponding to one universal operation. -/
private meta def candidatesProjection : Backend.Operation → Name
  | .add => ``Add.candidates
  | .sub => ``Sub.candidates
  | .mul => ``Mul.candidates
  | .div => ``Div.candidates
  | .sqrt => ``Sqrt.candidates
  | .fma => ``Fma.candidates

/-- Selected-candidate projection corresponding to one universal operation. -/
private meta def selectedProjection : Backend.Operation → Name
  | .add => ``Add.selectedCandidate
  | .sub => ``Sub.selectedCandidate
  | .mul => ``Mul.selectedCandidate
  | .div => ``Div.selectedCandidate
  | .sqrt => ``Sqrt.selectedCandidate
  | .fma => ``Fma.selectedCandidate

/--
Whether `family` has `EncodedFormat`, `Backend.PolicyFor`, and `className` instances.

Availability comes from instance synthesis, never from declaration names or storage widths.
-/
meta def hasCapability (className : Name) (family : Expr) : MetaM Bool := do
  let encodedFormatClass ←
    mkConstWithFreshMVarLevels ``FloatLib.Numerics.EncodedFormat
  let some encodedFormat ← synthInstance? (mkApp encodedFormatClass family)
    | return false
  let policyForClass ← mkConstWithFreshMVarLevels ``Backend.PolicyFor
  let some planning ← synthInstance? (mkApp policyForClass family)
    | return false
  let capabilityClass ← mkConstWithFreshMVarLevels className
  return (← synthInstance? (mkApp3 capabilityClass family encodedFormat planning)).isSome

/--
Inspect all six universal operation capabilities for one configured family. A report chooses the
refinement theorems it lists from this coverage in every mode.
-/
meta def installedOperations (family : Expr) : MetaM CoreOperationCoverage :=
  Backend.Operation.all.mapM fun operation => do
    pure (operation, ← hasCapability (capabilityClass operation) family)

/-- The operation coverage a report prints: none in errors-only mode, which omits that section. -/
meta def coreOperations (family : Expr) : MetaM CoreOperationCoverage := do
  if floatlib.floatInfo.errors.get (← getOptions) then
    return .none
  installedOperations family

/--
Reduce the projection `fieldName` of a closed expression at full transparency.

Format-specific `#float_info` elaborators use it to inspect embedded descriptors.
-/
meta def reduceProjection (fieldName : Name) (object : Expr) : MetaM Expr := do
  let field ← mkConstWithFreshMVarLevels fieldName
  withTransparency .all <| whnf (mkApp field object)

/--
Read a closed two-constructor projection as a Boolean report field.

The caller names the constructors that mean `true` and `false`. The reduced value is compared with
those constructor names, never with printed names or constructor order.
-/
meta def readFlagProjection
    (description : String)
    (fieldName trueConstructor falseConstructor : Name)
    (object : Expr) : MetaM Bool := do
  let value ← reduceProjection fieldName object
  if value.isConstOf trueConstructor then
    return true
  if value.isConstOf falseConstructor then
    return false
  throwError "failed to inspect {description} field `{fieldName}`"

/--
Read a closed natural-number expression after reduction.

Family-specific `#float_info` elaborators use it for static widths, radix bases, and scale
parameters, so every family shares one reduction and one error message.
-/
meta def readNat (description : String) (value : Expr) : MetaM Nat := do
  let value ← withTransparency .all <| whnf value
  let some result ← getNatValue? value
    | throwError "failed to inspect {description}"
  pure result

/--
Read a natural-number-valued projection from a closed expression.

The error message names the embedded descriptor or plan by `description` and the field that
failed to reduce by `fieldName`.
-/
meta def readNatProjection
    (description : String) (fieldName : Name) (object : Expr) : MetaM Nat := do
  readNat s!"{description} field `{fieldName}`" (← reduceProjection fieldName object)

/-- Read one closed natural-number-valued candidate field. -/
private meta def readCandidateNat
    (fieldName : Name) (candidate : Expr) : MetaM Nat :=
  readNatProjection "selected-kernel" fieldName candidate

/-- Evaluate one closed string expression. -/
meta def readString (description : String) (value : Expr) : MetaM String := do
  let value ← withTransparency .all <| whnf value
  if let some result := getStringValue? value then
    return result
  try
    unsafe evalExpr String (mkConst ``String) value
  catch _ =>
    throwError "failed to inspect {description}"

/-- Evaluate one closed string-valued candidate field. -/
private meta def readCandidateString
    (fieldName : Name) (candidate : Expr) : MetaM String := do
  readString s!"selected-kernel field `{fieldName}`"
    (← reduceProjection fieldName candidate)

/-- Render a reduced universal kernel class with the same label as `KernelClass.display`. -/
private meta def readCandidateKind (candidate : Expr) : MetaM String := do
  let value ← reduceProjection ``Backend.Candidate.kind candidate
  let builtin : List (Name × Backend.KernelClass) :=
    [(``Backend.KernelClass.exhaustiveTable, .exhaustiveTable),
      (``Backend.KernelClass.fixedFormat, .fixedFormat),
      (``Backend.KernelClass.nativeWord, .nativeWord),
      (``Backend.KernelClass.fixedLimbs, .fixedLimbs),
      (``Backend.KernelClass.wideLimbs, .wideLimbs),
      (``Backend.KernelClass.generic, .generic)]
  for (name, kind) in builtin do
    if value.isConstOf name then
      return kind.display
  if value.isAppOfArity ``Backend.KernelClass.custom 2 then
    let label := value.getAppArgs[0]!
    let some result := getStringValue? label
      | throwError "failed to inspect the selected custom kernel label"
    return result
  throwError "failed to inspect the selected universal kernel class"

/-- Read the persistent storage advertised by one closed candidate. -/
private meta def readCandidateStorage (candidate : Expr) : MetaM String := do
  let storage ← reduceProjection ``Backend.Candidate.storage candidate
  let display ← mkConstWithFreshMVarLevels ``Backend.StorageClass.display
  readString "selected-kernel storage class" (mkApp display storage)

/-- Render a backend candidate as its kernel class and storage class. -/
private meta def selectedCandidateDescription (candidate : Expr) : MetaM String := do
  let kind ← readCandidateKind candidate
  let storage ← readCandidateStorage candidate
  pure s!"{kind} ({storage})"

/-- Render a candidate's name, classes, and full cost estimate under a closed policy. -/
private meta def detailedCandidateDescription
    (policy candidate : Expr) : MetaM String := do
  let expectedCallsProjection ← mkConstWithFreshMVarLevels ``Backend.Policy.expectedCalls
  let profileName ← mkConstWithFreshMVarLevels ``Backend.Policy.profileName
  let warmCost ← mkConstWithFreshMVarLevels ``Backend.Candidate.warmCost
  let coldCost ← mkConstWithFreshMVarLevels ``Backend.Candidate.coldCost
  let score ← mkConstWithFreshMVarLevels ``Backend.Candidate.score
  let name ← readCandidateString ``Backend.Candidate.name candidate
  let kind ← readCandidateKind candidate
  let storage ← readCandidateStorage candidate
  let policyProfile ←
    readString "selection policy profile" (mkApp profileName policy)
  let steadyCost ← readCandidateNat ``Backend.Candidate.steadyCost candidate
  let marshallingCost ← readCandidateNat ``Backend.Candidate.marshallingCost candidate
  let warmCost ←
    readNat "selected-kernel warm cost" (mkApp2 warmCost policy candidate)
  let setupCost ← readCandidateNat ``Backend.Candidate.setupCost candidate
  let setupAllocations ← readCandidateNat ``Backend.Candidate.setupAllocations candidate
  let coldCost ←
    readNat "selected-kernel cold cost" (mkApp2 coldCost policy candidate)
  let residentBytes ← readCandidateNat ``Backend.Candidate.residentBytes candidate
  let temporaryBytes ← readCandidateNat ``Backend.Candidate.temporaryBytes candidate
  let allocations ← readCandidateNat ``Backend.Candidate.allocations candidate
  let expectedCalls ←
    readNat "selection policy's expected call count"
      (mkApp expectedCallsProjection policy)
  let score ←
    readNat "selected-kernel total score" (mkApp2 score policy candidate)
  let setup :=
    if setupCost = 0 then "" else s!"; raw setup {setupCost}"
  let setupAllocationText :=
    if setupAllocations = 0 then
      ""
    else
      s!"; {setupAllocations} setup allocation estimate"
  let memory :=
    if residentBytes = 0 then "" else s!"; resident {residentBytes} bytes"
  let allocationText :=
    if allocations = 0 then
      ""
    else
      s!"; {allocations} allocation estimate/call"
  let marshalling :=
    if marshallingCost = 0 then
      ""
    else
      s!"; carrier/model conversion {marshallingCost}"
  let temporary :=
    if temporaryBytes = 0 then
      ""
    else
      s!"; {temporaryBytes} temporary bytes/call"
  pure <|
    s!"{name} - {kind}; storage {storage} " ++
      s!"({policyProfile} policy; score {score} for " ++
      s!"{expectedCalls} expected calls = " ++
      s!"{expectedCalls} × warm {warmCost} + cold {coldCost}; " ++
      s!"raw operation {steadyCost}{marshalling}{allocationText}{temporary}" ++
      s!"{setup}{setupAllocationText}{memory})"

/--
Inspect the candidate selected by one synthesized proof-carrying capability.

The selected-candidate projection is applied to the dictionaries that execution uses, so the
report cannot drift to a separate planning calculation.
-/
private meta def inspectSelectedCandidate
    (operation : Backend.Operation) (family : Expr) : MetaM (Option Expr) := do
  let encodedFormatClass ←
    mkConstWithFreshMVarLevels ``FloatLib.Numerics.EncodedFormat
  let some encodedFormat ← synthInstance? (mkApp encodedFormatClass family)
    | return none
  let policyForClass ← mkConstWithFreshMVarLevels ``Backend.PolicyFor
  let some planning ← synthInstance? (mkApp policyForClass family)
    | return none
  let capabilityType ← mkConstWithFreshMVarLevels (capabilityClass operation)
  let some capability ←
      synthInstance? (mkApp3 capabilityType family encodedFormat planning)
    | return none
  let selected ← mkConstWithFreshMVarLevels (selectedProjection operation)
  let candidate := mkAppN selected #[family, encodedFormat, planning, capability]
  return some candidate

/-- Reduce a closed Lean list to its elements. -/
private meta partial def readExprList (values : Expr) : MetaM (List Expr) := do
  let values ← withTransparency .all <| whnf values
  if values.isAppOfArity ``List.nil 1 then
    return []
  if values.isAppOfArity ``List.cons 3 then
    let arguments := values.getAppArgs
    return arguments[1]! :: (← readExprList arguments[2]!)
  throwError "failed to inspect a closed candidate list"

/--
Render the selector's decision recorded in one `Assessment.status`.

The report identifies the selected candidate by its position in the candidate list, so two
candidates with identical estimates are still reported as one selected and one not preferred.
-/
private meta def assessmentDescription (status : Expr) : MetaM String := do
  let status ← withTransparency .all <| whnf status
  if status.isAppOfArity ``Backend.AssessmentStatus.selected 0 then
    return "selected"
  if status.isAppOfArity ``Backend.AssessmentStatus.notPreferred 0 then
    return "not selected: higher workload-weighted cost or equal-score tie-break"
  if status.isAppOfArity ``Backend.AssessmentStatus.rejectedResidentMemory 2 then
    let arguments := status.getAppArgs
    let required ← readNat "rejected resident bytes" arguments[0]!
    let limit ← readNat "resident-byte limit" arguments[1]!
    return s!"rejected: {required} resident bytes exceeds {limit}"
  if status.isAppOfArity ``Backend.AssessmentStatus.rejectedTemporaryMemory 2 then
    let arguments := status.getAppArgs
    let required ← readNat "rejected temporary bytes" arguments[0]!
    let limit ← readNat "temporary-byte limit" arguments[1]!
    return s!"rejected: {required} temporary bytes exceeds {limit}"
  throwError "failed to inspect a selector assessment status"

/-- Inspect every candidate and resource decision for one synthesized capability. -/
private meta def inspectCandidatePlan
    (operation : Backend.Operation) (family : Expr) :
    MetaM (List (String × String)) := do
  let encodedFormatClass ←
    mkConstWithFreshMVarLevels ``FloatLib.Numerics.EncodedFormat
  let some encodedFormat ← synthInstance? (mkApp encodedFormatClass family)
    | return []
  let policyForClass ← mkConstWithFreshMVarLevels ``Backend.PolicyFor
  let some planning ← synthInstance? (mkApp policyForClass family)
    | return []
  let capabilityType ← mkConstWithFreshMVarLevels (capabilityClass operation)
  let some capability ←
      synthInstance? (mkApp3 capabilityType family encodedFormat planning)
    | return []
  let policy ← mkAppM ``Backend.PolicyFor.policy #[planning]
  let candidatesProjection ←
    mkConstWithFreshMVarLevels (candidatesProjection operation)
  let certifiedCandidates :=
    mkAppN candidatesProjection #[family, encodedFormat, planning, capability]
  let candidates ← mkAppM ``Backend.CandidateSet.estimates #[certifiedCandidates]
  let report ← mkAppM ``Backend.selectionReport #[policy, candidates]
  let assessments ← mkAppM ``Backend.SelectionReport.assessments #[report]
  let assessments ← readExprList assessments
  assessments.mapM fun assessment => do
    let candidate ← mkAppM ``Backend.Assessment.candidate #[assessment]
    let status ← assessmentDescription (← mkAppM ``Backend.Assessment.status #[assessment])
    pure (status, ← detailedCandidateDescription policy candidate)

/-- Compact multi-line rendering of every candidate considered for one operation. -/
private meta def candidatePlanDescription
    (candidates : List (String × String)) : String :=
  String.intercalate "\n    " <|
    candidates.map fun (status, description) => s!"{status}: {description}"

/--
The profile name of the planning policy that execution uses for `family`, `custom` for an
application policy, or `none` when no `Backend.PolicyFor` instance is found.
-/
meta def planningPolicy? (family : Expr) : MetaM (Option String) := do
  let policyForClass ← mkConstWithFreshMVarLevels ``Backend.PolicyFor
  let some planning ← synthInstance? (mkApp policyForClass family)
    | return none
  let policy ← mkAppM ``Backend.PolicyFor.policy #[planning]
  let profileName ← mkConstWithFreshMVarLevels ``Backend.Policy.profileName
  return some (← readString "selection policy profile" (mkApp profileName policy))

/--
Report the planning policy, then the selected backend and every alternative for each synthesized
universal capability.

Families append these entries to their own execution profile, so selection reports look the same
across families without imposing a common numerical model.
-/
meta def selectedBackends (family : Expr) : MetaM (List InfoEntry) := do
  if floatlib.floatInfo.errors.get (← getOptions) then
    return []
  let mut entries := []
  for operation in Backend.Operation.all do
    if let some candidate ← inspectSelectedCandidate operation family then
      let label := operation.label
      let description ← selectedCandidateDescription candidate
      entries := entries ++
        [⟨s!"selected {label}", description⟩]
      let plan ← inspectCandidatePlan operation family
      entries := entries ++
        [⟨s!"{label} decision", candidatePlanDescription plan⟩]
  if entries.isEmpty then
    return []
  let policy := (← planningPolicy? family).toList.map fun name => ⟨"planning policy", name⟩
  pure (policy ++ entries)

end FloatLib.Floats.ExecFloat.Inspection
