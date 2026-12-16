/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import Lean.AuxRecursor
public meta import Lean.Compiler.CSimpAttr
public meta import Lean.Compiler.ExternAttr
public meta import Lean.Compiler.ImplementedByAttr
public meta import Lean.Meta.Basic
public meta import Lean.Meta.Constructions.CtorIdx
public meta import Lean.Util.CollectAxioms
public meta import Lean.Util.Recognizers
public import Mathlib.Init -- Standard source linters.
public import Batteries.Util.LibraryNote
public import Lean.Exception

/-!
# What a registry requires of a declaration

The logical and compiled-code checks shared by FloatLib's registries are described in
Note [FloatLib registry trust].

-/

public meta section

library_note «FloatLib registry trust» /--
FloatLib's registries (`@[kernel_optimize]`, `@[compiler_optimize]`, `@[lane_call]`) accept an
implementation only together with its proof. Two checks say what "proof" means.

`requireProved` is the logical check. The declaration and everything it depends on must use no
axiom beyond `propext`, `Classical.choice` and `Quot.sound`. A declaration that contains `sorry`,
or that rests on an axiom of its own, is refused with an error that names the axiom.

`requireCompiled` checks the visible Lean sources of a compiled candidate. If `@[implemented_by f]`
or `@[extern]` replaces a definition at compile time, a theorem about its original body need not
say anything about the replacement. Starting at the candidate, the check follows constants
mentioned in the available definition bodies. It refuses either kind of replacement unless

* its declaring module is imported under `Init`, `Std` or `Lean`. We assume those roots belong
  to the toolchain; the check does not authenticate the package on disk, or
* it is the implementation `T.ctorIdx._impl` that Lean generates for the constructor index of
  an inductive type `T` with several constructors (since Lean 4.36). `isGeneratedCtorIdx`
  recognizes the pair by both bodies: `T.ctorIdx` is the cases of its argument with the index of
  each constructor, and `T.ctorIdx._impl` reads the constructor tag of its argument. No theorem
  relates the tag read to `T.ctorIdx`: that the tag of a constructor object is the constructor's
  index is trusted as the rest of code generation is, or
* it is an `@[implemented_by]` replacement with a registered proof: a theorem tagged
  `@[replacement_proof]` that states `replacement x₁ … xₙ = definition x₁ … xₙ` at every
  universe instance, for all arguments and with no other premise.

For a reached constant, the check also follows the targets of all visible `@[csimp]` equations,
including shadowed equations. It rejects an unsafe or partial proof and checks the proof's axioms.
It also examines the constant as it would without those equations: previously compiled callers
need not have used them.
This inspects the registering environment, not a record of compilation; local equations no longer
visible in it cannot be recovered. The bodies of the trusted toolchain are not searched.
Lean compiles `casesOn` and sparse case splits as branches on a constructor, not as calls to
their logical bodies. The discriminant and the alternatives occur in the caller.

The traversal does not open theorem bodies or declaration types as implementations. A constant
mentioned in a type or proof argument inside a definition body can still be visited. A definition
body unavailable to the registering module cannot be inspected. The repository's audit
(`tests/FloatLibTests/Conformance/Trust/Axioms.lean`) lists the replacements in the library itself.
Neither check verifies the machine code that Lean's compiler and the C compiler produce, or the
foreign code behind an `@[extern]` of Lean's library.
-/

namespace FloatLib.Numerics.Provenance

open Lean Meta

/-- The three axioms of Lean's standard library that a registered declaration may depend on. -/
def standardAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def disallowedAxiomReason? (declName : Name) : CoreM (Option MessageData) := do
  let other := (← collectAxioms declName).filter fun name => !standardAxioms.contains name
  if other.isEmpty then return none
  if other.contains (Name.mkSimple "sorryAx") then return some m!"its proof contains `sorry`"
  return some m!"it depends on {other.toList.map MessageData.ofConstName}"

/--
Fail unless `declName` is proved: it and its dependencies use no axiom beyond the standard three.
`tag` is the attribute's name and `rule` the sentence that states the registry's rule, both for
the message.
-/
def requireProved (tag : Name) (declName : Name)
    (rule : String := "A backend is registered only with a complete proof that it equals the \
      reference operation") : CoreM Unit := do
  if let some reason ← disallowedAxiomReason? declName then
    throwError "`@[{tag}]` cannot register `{.ofConstName declName}`: {reason}. \
      {rule} (no axiom beyond `propext`, `Classical.choice` and `Quot.sound`)."

/--
Require a safe, total proof of `replacement x₁ … xₙ = definition x₁ … xₙ`, where `x₁ … xₙ`
are all the universally quantified arguments in order. The two constants must use the
same list of distinct universe parameters, so the equality specializes to every universe instance.
-/
def checkReplacementEquality (definition replacement proof : Name) : MetaM Unit := do
  let info ← withoutExporting (getConstInfo proof)
  if info.isPartial || info.isUnsafe || !(← isProp info.type) then
    throwError "replacement proof `{.ofConstName proof}` must be a safe, total proof"
  forallTelescope info.type fun arguments conclusion => do
    let some (_, lhs, rhs) := conclusion.eq?
      | throwError "replacement proof `{.ofConstName proof}` does not conclude an equality"
    unless lhs.getAppFn.constName? == some replacement &&
        rhs.getAppFn.constName? == some definition &&
        lhs.getAppArgs == arguments && rhs.getAppArgs == arguments do
      throwError "replacement proof `{.ofConstName proof}` must equate \
        `{.ofConstName replacement}` and `{.ofConstName definition}` on all universally \
        quantified arguments, without additional hypotheses"
    let levels := lhs.getAppFn.constLevels!
    let parameters := Std.HashSet.ofList levels
    unless levels == rhs.getAppFn.constLevels! && parameters.size == levels.length &&
        parameters.all Level.isParam do
      throwError "replacement proof `{.ofConstName proof}` must equate the two constants \
        at the same list of distinct universe parameters"

/-- The registered replacement proofs: the replaced definition, the replacement that the theorem
was checked against, and the theorem. -/
initialize replacementProofExt :
    SimpleScopedEnvExtension (Name × Name × Name) (NameMap (Name × Name)) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun table (definition, replacement, proof) =>
      table.insert definition (replacement, proof) }

/-- The registered proof of the compiler replacement of `definition`, if one is registered for its
current `@[implemented_by]` target. A proof checked against other code, which an
`attribute [implemented_by …]` command has replaced since, is not one. -/
def replacementProof? (env : Environment) (definition : Name) : Option Name := do
  let (replacement, proof) ← (replacementProofExt.getState env).find? definition
  guard (Compiler.getImplementedBy? env definition == some replacement)
  return proof

/-- Whether an imported module name has one of the roots assumed to belong to the toolchain. -/
def isToolchainModule (module : Name) : Bool :=
  [`Init, `Std, `Lean].contains module.getRoot

/--
Whether a definition body is `fun x₁ … xₙ => getObjTagNat _ xₙ`: the read of the constructor tag
of its last argument.
-/
def isTagRead (value : Expr) : Bool :=
  let body := value.getLambdaBody
  value.isLambda && body.isAppOfArity ``getObjTagNat 2 && body.appArg! == .bvar 0

/--
Whether `value` is the constructor index of the inductive type `induct` as Lean generates it:
`fun … x => T.casesOn … x (fun … => 0) … (fun … => n - 1)`, the cases of the last argument with
the index of each constructor as a literal.
-/
def isCtorIdxBody (induct : InductiveVal) (value : Expr) : Bool :=
  let body := value.getLambdaBody
  let arguments := body.getAppArgs
  let major := induct.numParams + 1 + induct.numIndices
  value.isLambda && body.getAppFn.isConstOf (mkCasesOnName induct.name) &&
    arguments.size == major + 1 + induct.numCtors && arguments[major]! == .bvar 0 &&
    (List.range induct.numCtors).all fun index =>
      arguments[major + 1 + index]!.getLambdaBody == .lit (.natVal index)

/--
Whether `definition` and `code` are the constructor index of an inductive type `T` and the
implementation that Lean generates for it (`Lean.mkCtorIdx`, since Lean 4.36): `definition` is
`T.ctorIdx` with the generated body (`isCtorIdxBody`), and `code` is `T.ctorIdx._impl` with the
type of `T.ctorIdx` and the tag read of its last argument as body (`isTagRead`). A pair written
by hand under these names with another body on either side is not recognized.
-/
def isGeneratedCtorIdx (env : Environment) (definition code : Name) : Bool :=
  match isCtorIdxCore? env definition, env.find? definition, env.find? code with
  | some induct, some (.defnInfo logical), some (.defnInfo generated) =>
    code == definition ++ `_impl && generated.type == logical.type &&
      isCtorIdxBody induct logical.value && isTagRead generated.value
  | _, _, _ => false

/-- A compiler replacement that `requireCompiled` found. -/
structure Replacement where
  /-- The definition that the compiler replaces. -/
  definition : Name
  /-- The `@[implemented_by]` code, or `none` for an `@[extern]`. -/
  code : Option Name

/-- Runtime replacements and compiler equations reached through the visible definitions. -/
structure CompiledDependencies where
  /-- Foreign calls or implementations without a registered proof or an exemption. -/
  unproved : Array Replacement := #[]
  /-- Proofs of visible compiler equations on the paths searched, including shadowed equations. -/
  equations : Array Name := #[]
  deriving Inhabited

private def compilerEquations (env : Environment) : CoreM (NameMap (Array (Name × Name))) := do
  let mut index : NameMap (Array (Name × Name)) := {}
  for proof in (Compiler.CSimp.ext.getState env).thmNames.toList do
    let some info := env.find? proof | throwError "unknown `@[csimp]` declaration `{proof}`"
    let some (_, .const lhs _, .const rhs _) := info.type.eq?
      | throwError "`@[csimp]` declaration `{proof}` is not a constant replacement equation"
    index := index.insert lhs (((index.find? lhs).getD #[]).push (proof, rhs))
  return index

/--
Inspect definition bodies and replacement targets visible in the registering environment.
Follow compiler equations before applying the module-root exemption: a visible equation may
come from a different module than its left side. The traversal visits each constant once.
-/
partial def compiledDependencies (declName : Name) : CoreM CompiledDependencies := do
  let env := (← getEnv).setExporting false
  let equations ← compilerEquations env
  let rec visit (name : Name) (state : NameSet × CompiledDependencies) :
      NameSet × CompiledDependencies := Id.run do
    let (seen, found) := state
    if seen.contains name then return state
    let (seen, found) := ((equations.find? name).getD #[]).foldl (init := (seen.insert name, found))
      fun (seen, found) (proof, target) ↦
        visit target (seen, { found with equations := found.equations.push proof })
    if let some index := env.getModuleIdxFor? name then
      if isToolchainModule env.header.moduleNames[index.toNat]! then return (seen, found)
    let body (name : Name) : Array Name :=
      if isCasesOnLike env name then #[] else match env.find? name with
      | some (.defnInfo info) => info.value.getUsedConstants
      | some (.opaqueInfo info) => info.value.getUsedConstants
      | _ => #[]
    if let some code := Compiler.getImplementedBy? env name then
      if isGeneratedCtorIdx env name code then return (seen, found)
      let replacement := { definition := name, code := some code : Replacement }
      let found := if (replacementProof? env name).isSome then found
        else { found with unproved := found.unproved.push replacement }
      return visit code (seen, found)
    let found := if isExtern env name then
      { found with unproved := found.unproved.push { definition := name, code := none } } else found
    return (body name).foldl (fun state used => visit used state) (seen, found)
  return (visit declName ({}, {})).2

/-- Unproved `@[implemented_by]` and `@[extern]` replacements in the visible code paths.
`requireCompiled` also validates the proofs of the compiler equations on these paths. -/
def unprovedReplacements (declName : Name) : CoreM (Array Replacement) := do
  return (← compiledDependencies declName).unproved

/--
Check the visible definition and compiler-equation paths from `declName`. Check each reached
equation's proof and reject unproved replacements outside the documented toolchain and tag-read
exceptions. `tag` is the attribute name used in the diagnostic.
-/
def requireCompiled (tag : Name) (declName : Name) : CoreM Unit := do
  let dependencies ← compiledDependencies declName
  for proof in dependencies.equations do
    let info ← withoutExporting (getConstInfo proof)
    if info.isUnsafe || info.isPartial then
      throwError "`@[{tag}]` cannot register `{.ofConstName declName}`: its compiled code may use \
        the unsafe or partial `@[csimp]` equation `{.ofConstName proof}`"
    if let some reason ← disallowedAxiomReason? proof then
      throwError "`@[{tag}]` cannot register `{.ofConstName declName}`: its compiled code may use \
        the `@[csimp]` equation `{.ofConstName proof}`, but {reason}"
  let found := dependencies.unproved
  unless found.isEmpty do
    let describe (replacement : Replacement) : MessageData :=
      match replacement.code with
      | some code =>
        m!"`{.ofConstName replacement.definition}` is implemented by `{.ofConstName code}`"
      | none => m!"`{.ofConstName replacement.definition}` is external code"
    throwError "`@[{tag}]` cannot register `{.ofConstName declName}`: its compiled code is not \
      the code of its definitions, because {MessageData.joinSep (found.toList.map describe) ", "}. \
      The proof `run = spec` is about the definitions. Register the proof that a replacement \
      computes its definition with `@[replacement_proof]`, or use a `@[csimp]` equation."

end FloatLib.Numerics.Provenance
