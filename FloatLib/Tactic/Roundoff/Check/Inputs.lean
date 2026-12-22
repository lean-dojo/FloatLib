/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import Lean.Meta
public import FloatLib.Floats.Formats.BinaryInterchange.Format.Definition
public import FloatLib.Numerics.Executable.Carrier
public import FloatLib.Tactic.Roundoff.Extension

/-!
# The inputs of `#roundoff_check`

The arguments of a theorem that `#roundoff_check` is not given are sampled here: a decimal of the
floating-point type for a scalar, the size for a natural number, drawn values for a Boolean, an
integer, an index of `Fin n` and an option, sampled parts for a pair, a function on `Fin n`, a
list, an array and a record of data, and a registered builder (`Extension.samples`) at sampled
arguments for another type. A premise of a builder is a proof placeholder (`assumed`) in the
sampled value, and `#roundoff_check` evaluates it before it runs the program (`placeholders`). The
report shows a sampled input through `display`.
-/

public meta section

namespace FloatLib.Floats.Formats.BinaryInterchange.Roundoff

open Lean Meta
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

namespace Check

/-! ## Terms of sampled inputs -/

/-- What `pick` gives at the subterms of `term`, after `found`, each once, in the order of the
term. The subterms of a subterm that `pick` gives something at are not searched. -/
partial def collect (pick : Lean.Expr → Option Lean.Expr) (term : Lean.Expr)
    (found : Array Lean.Expr := #[]) : Array Lean.Expr :=
  if let some entry := pick term then
    if found.contains entry then found else found.push entry
  else match term with
    | .app function argument => collect pick argument (collect pick function found)
    | .lam _ domain body _ | .forallE _ domain body _ =>
        collect pick body (collect pick domain found)
    | .letE _ type value body _ =>
        collect pick body (collect pick value (collect pick type found))
    | .mdata _ inner | .proj _ _ inner => collect pick inner found
    | _ => found

/-- The scalars that `sampleScalar` wrote in `term`, after those of `found`: the literals
`OfScientific.ofScientific _ _ _` and their negations, each once, in the order of the term. -/
def scalars (term : Lean.Expr) (found : Array Lean.Expr := #[]) : Array Lean.Expr :=
  let literal (term : Lean.Expr) : Bool := term.isAppOfArity ``OfScientific.ofScientific 5
  collect (fun term =>
    if literal term || (term.isAppOfArity ``Neg.neg 3 && literal term.appArg!) then some term
    else none) term found

/-- A proof placeholder for the proposition `type`: the evaluation runs programs and reads no
proof. -/
def assumed (type : Lean.Expr) : Lean.Expr := mkApp (mkConst ``lcProof) type

/-- The closed propositions of the proof placeholders (`assumed`) in `term`, each once, in the
order of the term. In a sampled input these are the premises of the builders that made it
(`applied?`). -/
def placeholders (term : Lean.Expr) : Array Lean.Expr :=
  collect (fun term =>
    if term.isAppOfArity ``lcProof 1 && !term.appArg!.hasLooseBVars then some term.appArg!
    else none) term

/-! ## Inputs -/

/-- A sampled input as the report shows it: a decimal for a scalar, the entries for a function
on `Fin n`, a list or an array, the parts of a pair or an option, and the constructor or builder
of a record or a container at its displayed arguments. -/
partial def display (value : Lean.Expr) : MessageData :=
  let value := value.consumeMData
  if value.isAppOfArity ``Neg.neg 3 then m!"-{display value.appArg!}"
  else if value.isAppOfArity ``OfScientific.ofScientific 5 then
    match (value.getArg! 2).nat?, (value.getArg! 4).nat? with
    | some mantissa, some exponent => m!"{mantissa}e-{exponent}"
    | _, _ => m!"{value}"
  else if value.isAppOfArity ``List.cons 3 || value.isAppOfArity ``List.nil 1 then
    let rec items (list : Lean.Expr) : List MessageData :=
      if list.isAppOfArity ``List.cons 3 then
        display (list.getArg! 1) :: items (list.getArg! 2)
      else []
    m!"[{MessageData.joinSep (items value) ", "}]"
  else if value.isAppOfArity ``List.toArray 2 then display value.appArg!
  else if value.isAppOfArity ``Prod.mk 4 then
    m!"({display (value.getArg! 2)}, {display (value.getArg! 3)})"
  else if value.isAppOfArity ``Option.some 2 then m!"some {display value.appArg!}"
  else if value.isAppOfArity ``Fin.mk 3 then display (value.getArg! 1)
  else if value.isApp && !value.getAppFn.isConstOf ``OfNat.ofNat &&
      value.getAppArgs.any (fun argument => (Check.scalars argument).size > 0) then
    -- A record or a built container: its constructor at the displayed arguments that hold data.
    let parts := value.getAppArgs.filterMap fun argument =>
      if (Check.scalars argument).isEmpty then none else some (display argument)
    let head := match value.getAppFn.constName? with
      | some name => MessageData.ofConstName name
      | none => m!"{value.getAppFn}"
    m!"{head} {MessageData.joinSep parts.toList " "}"
  else match value with
    | .lam _ _ body _ =>
        if body.isAppOfArity ``List.getD 4 then display (body.getArg! 1) else m!"{value}"
    | _ => m!"{value}"

/-- What the command samples. -/
structure Sampling where
  /-- The size given to every natural-number argument, and the length of a sampled list. -/
  size : Nat := 4
  /-- The floating-point type that a statement about any format is checked at. -/
  carrier : Lean.Expr

/-- A sampled value of the floating-point type `type`: a seven-digit decimal of magnitude between
`1e-4` and `1e3`, of either sign, as the literal the type reads. -/
def sampleScalar (type : Lean.Expr) : StateT StdGen MetaM Lean.Expr := do
  let draw (low high : Nat) : StateT StdGen MetaM Nat := do
    let (value, next) := randNat (← get) low high
    set next
    pure value
  let mantissa ← draw 1000000 9999999
  let exponent ← draw 4 10
  let negative ← draw 0 1
  let literal ← mkAppOptM ``OfScientific.ofScientific
    #[some type, none, some (mkNatLit mantissa), some (toExpr true), some (mkNatLit exponent)]
  if negative == 0 then return literal
  mkAppM ``Neg.neg #[literal]

/-- The function `function` at sampled arguments, when its result type is `type`: a proof it
takes is a placeholder (`assumed`) when `premises` allows one, an instance is synthesized, an
argument that `type` determines is read off it, and any other argument is sampled by `sample`.
`none` when the result type is another one, or when the function takes a proof that `premises`
does not allow. The command evaluates the propositions of the placeholders at the sampled
arguments before it runs the program (`placeholders`, `unmet?`). -/
def applied? (function : Name) (type : Lean.Expr) (premises : Bool)
    (sample : Lean.Expr → StateT StdGen MetaM Lean.Expr) :
    StateT StdGen MetaM (Option Lean.Expr) := do
  let saved ← Meta.saveState
  let head ← mkConstWithFreshMVarLevels function
  -- The binders as written: a result type that is a function, as a container may be, stays whole.
  let (arguments, binders, result) ← forallMetaTelescope (← inferType head)
  unless !result.getAppFn.isMVar && (← isDefEq result type) do
    saved.restore
    return none
  for argument in arguments, binder in binders do
    if ← argument.mvarId!.isAssigned then continue
    let domain ← instantiateMVars (← inferType argument)
    if ← isProp domain then
      unless premises do
        saved.restore
        return none
      argument.mvarId!.assign (assumed domain)
    else if binder.isInstImplicit then
      argument.mvarId!.assign (← synthInstance domain)
    else if (← whnfR domain).isSort then
      throwError "roundoff_check: the argument `{domain}` of `{.ofConstName function}` is not \
        determined by `{type}`"
    else
      argument.mvarId!.assign (← sample domain)
  return some (← instantiateMVars (mkAppN head arguments))

/-- Whether the sampler knows that `type` has no value: `Fin 0`, `Empty`, `PEmpty`, a pair with
such a part and a function from a nonempty `Fin n` to such a type. -/
partial def isEmptyType (type : Lean.Expr) : MetaM Bool := do
  let type ← whnfR (← instantiateMVars type)
  if type.isConstOf ``Empty || type.isAppOfArity ``PEmpty 0 then return true
  if type.isAppOfArity ``Fin 1 then
    return ((← whnfD type.appArg!).nat? <|> (← whnfD type.appArg!).rawNatLit?) == some 0
  if type.isAppOfArity ``Prod 2 then
    return (← isEmptyType (type.getArg! 0)) || (← isEmptyType (type.getArg! 1))
  if let .forallE _ domain codomain _ := type then
    if !codomain.hasLooseBVars && (← isEmptyType codomain) then
      let domain ← whnfR domain
      if domain.isAppOfArity ``Fin 1 then
        let count := (← whnfD domain.appArg!).nat? <|> (← whnfD domain.appArg!).rawNatLit?
        return count.any (· > 0)
  return false

/-- A sampled value of `type`. A natural number is the size, a Boolean is drawn, an integer lies
within the size of zero, and an index of `Fin n` below a numeral `n`. A pair, a function on
`Fin n`, a list and an array have sampled parts, and a list or an array of a type with no value
(`isEmptyType`) is empty. An option is `none` or `some` of a sampled value, each drawn half the
time, and `none` where no value of its payload type is sampled. An input that a registered
builder returns (`Extension.samples`) is the builder at sampled arguments, a type with decimal
literals is sampled as a scalar, and a record of data is its constructor at sampled fields. -/
partial def sample (sampling : Sampling) (type : Lean.Expr) : StateT StdGen MetaM Lean.Expr := do
  let type ← whnfR (← instantiateMVars type)
  let draw (low high : Nat) : StateT StdGen MetaM Nat := do
    let (value, next) := randNat (← get) low high
    set next
    pure value
  if type.isConstOf ``Nat then return mkNatLit sampling.size
  if type.isConstOf ``Bool then return toExpr ((← draw 0 1) == 1)
  if type.isConstOf ``Int then
    return toExpr ((← draw 0 (2 * sampling.size) : Nat) - sampling.size : Int)
  if type.isAppOfArity ``Fin 1 then
    let some bound := (← whnfD type.appArg!).nat? <|> (← whnfD type.appArg!).rawNatLit? |
      throwError "roundoff_check: the size `{type.appArg!}` is not a numeral"
    if bound == 0 then throwError "roundoff_check: `{type}` has no value to sample"
    let index := mkNatLit (← draw 0 (bound - 1))
    return ← mkAppM ``Fin.mk #[index, ← mkDecideProof (← mkAppM ``LT.lt #[index, type.appArg!])]
  if type.isAppOfArity ``Prod 2 then
    return ← mkAppM ``Prod.mk
      #[← sample sampling (type.getArg! 0), ← sample sampling (type.getArg! 1)]
  if type.isAppOfArity ``Option 1 then
    let absent ← mkAppOptM ``Option.none #[type.appArg!]
    if (← draw 0 1) == 0 then return absent
    -- `none` where the sampler builds no value of the payload type, as for an empty type.
    let saved ← Meta.saveState
    try return ← mkAppM ``some #[← sample sampling type.appArg!]
    catch _ =>
      saved.restore
      return absent
  let entries (entry : Lean.Expr) (count : Nat) : StateT StdGen MetaM Lean.Expr := do
    let count := if ← isEmptyType entry then 0 else count
    let values ← (List.range count).mapM fun _ => sample sampling entry
    mkListLit entry values
  if let .forallE _ domain codomain _ := type then
    let domain ← whnfR domain
    if domain.isAppOfArity ``Fin 1 && !codomain.hasLooseBVars then
      let some count := (← whnfD domain.appArg!).nat? <|> (← whnfD domain.appArg!).rawNatLit? |
        throwError "roundoff_check: the size `{domain.appArg!}` is not a numeral"
      if count == 0 then
        return ← withLocalDeclD `i domain fun index => do
          mkLambdaFVars #[index] (← mkAppOptM ``Fin.elim0 #[some codomain, some index])
      let list ← entries codomain count
      let fallback ← sample sampling codomain
      return ← withLocalDeclD `i domain fun index => do
        mkLambdaFVars #[index] (← mkAppM ``List.getD #[list, ← mkAppM ``Fin.val #[index], fallback])
  if type.isAppOfArity ``List 1 then return ← entries type.appArg! sampling.size
  if type.isAppOfArity ``Array 1 then
    return ← mkAppM ``List.toArray #[← entries type.appArg! sampling.size]
  -- A registered builder of the type, such as a tensor from its entries.
  for builder in (← extension).samples do
    if let some value ← applied? builder type true (sample sampling) then return value
  if (← synthInstance? (← mkAppM ``OfScientific #[type])).isSome then return ← sampleScalar type
  -- A record that holds data only. A record with a proof field needs a builder that proves it.
  if let some head := type.getAppFn.constName? then
    if isStructure (← getEnv) head then
      let constructor := (getStructureCtor (← getEnv) head).name
      if let some value ← applied? constructor type false (sample sampling) then return value
  -- The type by its head: the carrier inside it is a long descriptor.
  let shown := match type.getAppFn.constName? with
    | some head => if type.getAppNumArgs == 0 then m!"{.ofConstName head}"
        else m!"{.ofConstName head} …"
    | none => m!"{type}"
  throwError "roundoff_check: no sampled input of type `{shown}`. The command samples a type \
    with decimal literals, a natural number, an integer, a Boolean, an index of `Fin n`, and \
    pairs, options, lists, arrays, functions on `Fin n` and records of these. Give the argument \
    to the theorem, or register a function that builds the type from such arguments \
    (`Extension.samples`)."

/-- The statement of a theorem of type `type` at arguments for its remaining binders: a sampled
value for data, a placeholder for a premise, an instance by synthesis, and for a type, a format or
another parameter the value that makes the floating-point types of the data `sampling.carrier`.
Returns the conclusion at those inputs, the premises in order and the sampled values by name. -/
def instantiate (sampling : Sampling) (type : Lean.Expr) :
    StateT StdGen MetaM (Lean.Expr × Array Lean.Expr × Array (Name × Lean.Expr)) := do
  let mut type ← whnfCore (← instantiateMVars type)
  let mut sampled := #[]
  let mut premises := #[]
  let mut parameters := #[]
  let mut instances := #[]
  while true do
    let .forallE name domain body info := type | break
    let domain ← instantiateMVars domain
    let kind ← whnfR domain
    let argument ← if ← isProp domain then do
        premises := premises.push domain
        pure (assumed domain)
      else if info.isInstImplicit then do
        let inferred ← mkFreshExprMVar domain .synthetic
        instances := instances.push inferred
        pure inferred
      else if kind.isSort || kind.isConstOf ``FloatFormat ||
          (kind.getAppFn.constName?.any fun head =>
            (`FloatLib.Floats.Formats.BinaryInterchange.Configured).isPrefixOf head) then do
        let parameter ← mkFreshExprMVar domain
        parameters := parameters.push (name, parameter)
        pure parameter
      else do
        -- The floating-point types that the datum mentions are the carrier.
        let open? := domain.find? fun term =>
          term.isAppOf ``FloatLib.Floats.ExecFloat && term.hasExprMVar
        if let some carrier := open? then
          unless ← isDefEq carrier sampling.carrier do
            throwError "roundoff_check: `{carrier}` is not the carrier `{sampling.carrier}`"
        let value ← sample sampling (← instantiateMVars domain)
        sampled := sampled.push (name, value)
        pure value
    type ← whnfCore (← instantiateMVars (body.instantiate1 argument))
  for inferred in instances do
    let goal := inferred.mvarId!
    unless ← goal.isAssigned do
      goal.assign (← synthInstance (← instantiateMVars (← goal.getType)))
  for (name, parameter) in parameters do
    if (← instantiateMVars parameter).hasExprMVar then
      throwError "roundoff_check: the argument `{name}` is not determined; apply the theorem to it"
  return (← instantiateMVars type, ← premises.mapM instantiateMVars, sampled)

end Check

end FloatLib.Floats.Formats.BinaryInterchange.Roundoff
