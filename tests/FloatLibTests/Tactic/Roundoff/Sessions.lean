/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Tactic.Roundoff
public meta import Lean.Elab.Command
public import FloatLib.Floats.Formats.BinaryInterchange.Configured
public import FloatLib.Tactic.Roundoff

/-!
# What one analysis shares

An analysis simplifies the same references, budgets and observations many times, and derives the
same parts of a program in several scopes. It shares these within one call: the simplifications
of a local context whose declarations no assignment can change, and the estimates of the parts
whose analysis costs more than a small threshold.

A generated theorem is analyzed while its term is still being elaborated. The binders of that term
hold metavariables that were assigned before the analysis began, for universes and implicit
arguments, and the definition under elaboration is itself a declaration of the context, an
implementation detail whose type is not yet known. Neither changes during the analysis, so
simplifications are shared there too. A declaration with an unassigned metavariable that is no
implementation detail still stops the sharing.

The terms that the identities of zero and one tidy are shared across local contexts as well, when
no theorem of the tidying set has a premise that a hypothesis could decide. A registered read law
with a premise ends that.

A sign or an order is searched only among the hypotheses about the values that the goal reads.
These are found under the metadata that elaboration leaves around the applications of a program.

The premises of a generated theorem are stated once. Two of them are the same when the terms their
definitional equality rests on are, and most are told apart by their form alone: the operations of
the reals unfold to nothing, so a sum is not a product. Two applications of one operation of
FloatLib are compared at their operands, and its kernel is not unfolded on two different ones. Two
different operations are compared with the rounding of both kept folded, and an operation that
another one defines is still found equal to it. A sum is a method of a class, and two sums mostly
differ within a small budget. A sum of sums against a longer one does not: compared as written, its
operands are compared again at every unfolding of the method, twice as often with each term. Such
sums are compared as two additions of their carrier, at their operands. The arithmetic of Lean's
native floats stays folded like FloatLib's, so two sums of native values differ at their operands
too. The premises of one statement hold the same parts many times, as the references of the steps of
a polynomial in Horner form do: a pair of parts is compared once for all of them.

Some signs need no search: a comparison of two numerals is decided by arithmetic, and
`positivity` is asked only where it can answer. A sign rule of the reals is applied with its
instances found once for the file.

The rules of a computation are looked up under a key that shows the operations its operands
compute. An operand is exposed once in a session and read there under every other key that holds
it.

The registered storage and the registered observations are sets of names. An analysis asks them
for every definition it may unfold and every term it normalizes, so a long list of storage costs
no more than a short one.

A program value whose type reaches a registered container is kept intact. A type applied from a
container is found at its head, with none of its arguments searched, and a constant that reaches
no container is searched once in a session.

A generated statement names its repeated real terms after their operations, smallest first, and
a larger term reads the smaller ones through their names.

The lemma sets of the normalizers are built from the registered rules. The process keeps a set
whose lemmas are all of imported modules, for the other analyses of the file. A set with a
rewrite applied in reverse, which is an auxiliary lemma of the declaration that built it, and a
set with a lemma of the file under elaboration are built by every analysis.

A rule that reads a container is prepared with the rewrites of the goal. Where every hypothesis and
every instance of the goal is about the goal's own variables, none can take part in that, and the
process keeps the prepared rule for the other goals of this kind, and the index of the rules once it
keeps each of them. What it keeps belongs to one set of registered rules: a rule registered between
two analyses is indexed by the second. It also belongs to the instances and the reducibility that
the file has declared, which preparing a rule reads: after an instance or a reducibility attribute
the next analysis prepares the rules again. The process compares what it kept with what the rules
are prepared from, term by term, and not their hash alone. A hypothesis that rewrites a numeral, a
hypothesis without variables and an instance of a type without variables end that.

The last checks bound the cost of four generated theorems stated with the section's format and
dictionaries as their binders: the mixed theorem of two nested loops, the absolute theorem of an
expression of twelve inputs whose premises are the finiteness of many products and sums, the
absolute theorem of a sum of sixteen products, whose premises are the finiteness of its partial
sums, and the mixed theorem of a polynomial of degree sixteen in Horner form.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.RoundoffSessions

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

/-! ## Contexts that no assignment changes -/

open Lean Meta in
run_meta do
  let assigned ← mkFreshExprMVar (mkSort (.succ .zero))
  assigned.mvarId!.assign (mkConst ``Nat)
  let unknown ← mkFreshExprMVar (mkSort (.succ .zero))
  withLocalDeclD `count assigned fun _ => do
    let settled ← Roundoff.settledDeclarations
    -- The declaration keeps the metavariable it was stated with, which is assigned.
    unless (← getLCtx).any (·.type.hasMVar) do
      throwError "the declaration holds no metavariable"
    unless settled.size == 1 && Roundoff.isRigidContext (← getLCtx) settled do
      throwError "a declaration whose metavariables are assigned is not settled"
    -- Without the declarations settled when the analysis began, the context is not rigid.
    if Roundoff.isRigidContext (← getLCtx) then
      throwError "a metavariable passes for none"
    -- A later declaration with an unassigned metavariable stops the sharing.
    withLocalDeclD `value unknown fun _ => do
      if Roundoff.isRigidContext (← getLCtx) (← Roundoff.settledDeclarations) then
        throwError "an unassigned metavariable is settled"
    -- The definition under elaboration, with a type not yet known, does not.
    withLocalDecl `definition .default unknown (kind := .implDetail) fun _ => do
      unless Roundoff.isRigidContext (← getLCtx) settled do
        throwError "an implementation detail stops the sharing"

/-! ## The values a term reads -/

open Lean Meta in
-- The variables whose values a term reads are those of its explicit arguments that are no types
-- and no proofs, also under metadata, which an elaborated program carries around its
-- applications.
run_meta do
  let nat := mkConst ``Nat
  withLocalDeclD `m nat fun m => withLocalDeclD `n nat fun n => do
    let sum ← mkAppM ``HAdd.hAdd #[m, mkMData {} (← mkAppM ``Nat.succ #[n])]
    let read ← Roundoff.dataVariables (mkMData {} sum)
    unless read == #[m.fvarId!, n.fvarId!] do
      throwError "a sum under metadata reads {read.map mkFVar}"
    -- The type of an implicit argument is not read.
    withLocalDeclD `xs (← mkAppM ``List #[nat]) fun xs => do
      let length ← mkAppM ``List.length #[xs]
      unless (← Roundoff.dataVariables (mkMData {} length)) == #[xs.fvarId!] do
        throwError "the length of a list does not read the list alone"

/-! ## Tidied terms across contexts -/

open Lean Meta in
-- No theorem of the session's tidying set has a premise, so a tidied term is kept for every
-- local context. A caller that does not say so keeps one result per context.
run_meta do
  let session ← Roundoff.Session.prepare
  unless session.budgetFree do throwError "a theorem of the tidying set has a premise"
  let context ← Simp.mkContext { implicitDefEqProofs := false } #[session.budget]
  let real := mkConst ``Real
  withLocalDeclD `x real fun x => do
    let term ← mkAppM ``HAdd.hAdd #[x, ← mkNumeral real 0]
    withLocalDeclD `h (← mkEq x x) fun _ => do
      let tidied ← session.tidyTerm term context (free := true)
      unless tidied.expr == x do throwError "a sum with zero was not tidied"
    discard <| session.tidyTerm term context (free := true)
    unless (← session.tidied.get).size == 1 do throwError "the two contexts share no result"
    let separate ← Roundoff.Session.prepare
    withLocalDeclD `h (← mkEq x x) fun _ => discard <| separate.tidyTerm term context
    discard <| separate.tidyTerm term context
    unless (← separate.tidied.get).size == 2 do
      throwError "the two contexts share a result that no caller declared free"

section Premise

/-- A read law with a premise. -/
theorem headD_map_of_ne_cons {f : Nat → Nat} {xs : List Nat}
    (h : ∀ a t, xs = a :: t → False) : (xs.map f).headD 0 = 0 := by
  cases xs with
  | nil => rfl
  | cons a t => exact (h a t rfl).elim

/-- An extension that tidies with the law. -/
meta def premised : Roundoff.Extension where
  readRewrites := #[``headD_map_of_ne_cons]

attribute [local roundoff_extension] premised

open Lean Meta in
-- With a registered law that has a premise, a hypothesis may decide a rewrite: the session
-- does not declare its tidying set free.
run_meta do
  if (← Roundoff.Session.prepare).budgetFree then
    throwError "a law with a premise passes for one without"

end Premise

/-! ## Premises that differ -/

/-- A definition that unfolds to a sum. -/
def twice (x : ℝ) : ℝ := x + x

open Lean Meta in
-- Two premises are the same when the terms their equality rests on are. The operations of the
-- reals unfold to nothing, so a sum is no product and no variable, a sum of other terms is
-- another sum, and a difference is the sum with the negation: no comparison is needed for these.
-- Where a definition could still unfold, the two terms are left to be compared.
run_meta do
  let real := mkConst ``Real
  withLocalDeclD `a real fun a => withLocalDeclD `b real fun b =>
      withLocalDeclD `c real fun c => do
    let sum ← mkAppM ``HAdd.hAdd #[a, b]
    let apart (left right : Expr) : MetaM Unit := do
      if (← Roundoff.differences? left right).isSome then
        throwError "{left} and {right} pass for possibly equal"
    let same (left right : Expr) : MetaM Unit := do
      unless (← Roundoff.differences? left right) == some #[] do
        throwError "{left} and {right} are not found equal"
    apart sum (← mkAppM ``HMul.hMul #[a, b])
    apart sum (← mkAppM ``HAdd.hAdd #[a, c])
    apart sum a
    apart (← mkAppM ``LE.le #[sum, c]) (← mkAppM ``LE.le #[a, c])
    apart (← mkAppM ``LE.le #[sum, c]) (← mkAppM ``LT.lt #[sum, c])
    apart (← mkAppM ``Ne #[sum, c]) (← mkAppM ``Ne #[a, c])
    same (← mkAppM ``HSub.hSub #[a, b]) (← mkAppM ``HAdd.hAdd #[a, ← mkAppM ``Neg.neg #[b]])
    -- A magnitude is a maximum through the lattice of the reals: its dictionary is left to be
    -- compared with the maximum's own.
    if (← Roundoff.differences? (← mkAppM ``abs #[a])
        (← mkAppM ``Max.max #[a, ← mkAppM ``Neg.neg #[a]])).isNone then
      throwError "a magnitude and the maximum it is are told apart"
    -- A definition is unfolded: the exponential is a part of the complex one, and no sum.
    apart (← mkAppM ``Real.exp #[a]) sum
    same (← mkAppM ``twice #[a]) (← mkAppM ``HAdd.hAdd #[a, a])
    -- A numeral is a constructor, which is left to be compared.
    let two ← mkNumeral real 2
    unless (← Roundoff.differences? (← mkAppM ``HAdd.hAdd #[a, two]) sum) ==
        some #[(two, b)] do
      throwError "a numeral and a variable are not left to be compared"
    -- With a table, a pair of parts that two terms hold twice is compared once and read
    -- there, with the same answer.
    let other ← mkAppM ``HAdd.hAdd #[a, two]
    let left ← mkAppM ``HMul.hMul #[sum, ← mkAppM ``HAdd.hAdd #[sum, c]]
    let right ← mkAppM ``HMul.hMul #[other, ← mkAppM ``HAdd.hAdd #[other, c]]
    let parts ← IO.mkRef {}
    unless (← Roundoff.differences? left right (memo? := some parts)) ==
        some #[(b, two), (b, two)] do
      throwError "the parts of two products are not left to be compared, each once"
    unless (← parts.get).get? (sum, other) == some (some #[(b, two)]) do
      throwError "the answer for a pair of parts is not kept"
    unless (← Roundoff.differences? left right (memo? := some parts)) ==
        (← Roundoff.differences? left right) do
      throwError "an answer read from the table differs"

/-- The real value of a binary32 word, through a definition. -/
noncomputable def valueOf (word : Binary32) : ℝ := ExecFloat.Binary.toReal word

open Lean Meta Elab Tactic in
-- Two applications of one operation of FloatLib are compared at their operands: the finiteness
-- of two products of different words differs, within a budget that unfolding the two products
-- exceeds. A definition is unfolded, so the real value of a word through a definition is that
-- value. The finiteness of a word of a format without infinities is `true` for every word, so
-- two words have the same; in binary32 they do not.
run_meta do
  let comparisons ← IO.mkRef {}
  let compare (left right : Expr) : MetaM (Bool × Nat) := do
    let goal ← mkFreshExprMVar (mkConst ``True)
    let result ← IO.mkRef false
    let start ← IO.getNumHeartbeats
    discard <| (Lean.Elab.Tactic.run goal.mvarId! do
      result.set (← Roundoff.sameTerm comparisons left right)).run'
    return (← result.get, ((← IO.getNumHeartbeats) - start) / 1000)
  let finite (format : Name) (word : Expr) : MetaM Expr := do
    mkAppOptM ``Model.isFinite #[mkConst format, word]
  withLocalDeclD `a (mkConst ``Binary32) fun a => withLocalDeclD `b (mkConst ``Binary32) fun b =>
      withLocalDeclD `c (mkConst ``Binary32) fun c => do
    let product ← mkAppM ``ExecFloat.Binary.isFinite #[← mkAppM ``HMul.hMul #[a, b]]
    let other ← mkAppM ``ExecFloat.Binary.isFinite #[← mkAppM ``HMul.hMul #[a, c]]
    let (same, used) ← compare product other
    if same then throwError "the finiteness of two products passes for one premise"
    if used > 50 then throwError "comparing the finiteness of two products used {used} heartbeats"
    unless (← compare (← mkAppM ``valueOf #[a]) (← mkAppM ``ExecFloat.Binary.toReal #[a])).1 do
      throwError "a value through a definition is not found equal to it"
  let narrow ← mkAppM ``Model #[mkConst ``FloatFormat.e2m1]
  withLocalDeclD `u narrow fun u => withLocalDeclD `v narrow fun v => do
    unless (← compare (← finite ``FloatFormat.e2m1 u) (← finite ``FloatFormat.e2m1 v)).1 do
      throwError "the finiteness of two words without infinities is not one premise"
  let single ← mkAppM ``Model #[mkConst ``FloatFormat.binary32]
  withLocalDeclD `u single fun u => withLocalDeclD `v single fun v => do
    if (← compare (← finite ``FloatFormat.binary32 u) (← finite ``FloatFormat.binary32 v)).1 then
      throwError "the finiteness of two binary32 words passes for one premise"

open Lean Meta Elab Tactic in
-- Two different operations are compared with the rounding of both kept folded: a product is no
-- difference, of configured values, of words and of Lean's native floats, and a product with
-- its status flags is no sum with its own, each within a budget that unfolding the two exceeds.
-- An operation that another one defines is still that one: the product of the notation is the
-- named product, a magnitude is the sign of `+0` copied, a difference with its flags is the sum
-- with the negation, and the finiteness of a value is that of its word. A sum of ten terms and
-- the sum of eleven that it begins differ at every level, and so do two polynomials in Horner
-- form: they are told apart as additions and products of their carrier, within a budget that
-- one comparison of the sums as written exceeds. So are two sums of native floats, short and
-- long, with the native arithmetic kept folded.
run_meta do
  let comparisons ← IO.mkRef {}
  let compare (pair : TSyntax `term) : MetaM (Bool × Nat) := do
    let pair ← Term.TermElabM.run' do
      let pair ← Term.elabTerm pair none
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars pair
    lambdaTelescope pair fun _ terms => do
      let goal ← mkFreshExprMVar (mkConst ``True)
      let result ← IO.mkRef false
      let start ← IO.getNumHeartbeats
      discard <| (Lean.Elab.Tactic.run goal.mvarId! do
        result.set (← Roundoff.sameTerm comparisons (terms.getArg! 2) (terms.getArg! 3))).run'
      return (← result.get, ((← IO.getNumHeartbeats) - start) / 1000)
  let apart (pair : TSyntax `term) (budget : Nat := 25) : MetaM Unit := do
    let (same, used) ← compare pair
    if same then throwError "the terms of {pair} pass for one"
    if used > budget then throwError "telling the terms of {pair} apart used {used} heartbeats"
  let same (pair : TSyntax `term) : MetaM Unit := do
    unless (← compare pair).1 do throwError "the terms of {pair} are not found equal"
  apart (← `(fun (a b : Binary32) => (a * b, a - b)))
  apart (← `(fun (u v : Model .binary32) => (Model.mul u v, Model.div u v)))
  apart (← `(fun (a b : Float32) => (a * b, a - b)))
  apart (← `(fun (u v : Model .binary32) =>
    (Model.mul u v (status := true), Model.add u v (status := true))))
  same (← `(fun (a b : Binary32) => (a * b, ExecFloat.mul a b)))
  same (← `(fun (u : Model .binary32) => (Model.abs u, Model.copySign u (Model.posZero _))))
  same (← `(fun (u v : Model .binary32) =>
    (Model.sub u v (status := true), Model.add u (Model.neg v) (status := true))))
  same (← `(fun (a b : Binary32) =>
    (ExecFloat.Binary.isFinite (a * b), Model.isFinite (ExecFloat.Binary.toModel (a * b)))))
  apart (budget := 300) (← `(fun (a b c d e f g h i j k : Binary32) =>
    (a + b + c + d + e + f + g + h + i + j, a + b + c + d + e + f + g + h + i + j + k)))
  apart (budget := 400) (← `(fun {format : FloatFormat} {plan : Configured.StoragePlan format}
      {code : Type} [ExecFloat.ModelCodec plan (Model format) code]
      [ExecFloat.Backend.PolicyFor (Configured.Family format code plan)]
      (a b c d e f g h i j k : ExecFloat (Configured.Family format code plan)) =>
    (a + b + c + d + e + f + g + h + i + j, a + b + c + d + e + f + g + h + i + j + k)))
  apart (budget := 300) (← `(fun (x a b c d e f : Binary32) =>
    (((((a * x + b) * x + c) * x + d) * x + e) * x + f,
      ((((b * x + c) * x + d) * x + e) * x + f) * x + a)))
  apart (← `(fun (a b c : Float32) => (a + b, a + c)))
  apart (← `(fun (a b c d : Float) => (a * b + c, a * b + d)))
  apart (budget := 300) (← `(fun (a b c d e f g h i j k : Float32) =>
    (a + b + c + d + e + f + g + h + i + j, a + b + c + d + e + f + g + h + i + j + k)))
  same (← `(fun (a b : Float32) => (a + b, Float32.add a b)))

/-! ## Signs that need no search -/

open Lean Meta Elab Tactic in
-- A comparison of two numerals is decided by arithmetic, true or false. `positivity` is not
-- asked for an order that is not its own, nor for the sign of a real variable where no
-- hypothesis is an order or an equality of reals; with such a hypothesis, or for a square root,
-- it is.
run_meta do
  let session ← Roundoff.Session.prepare
  let real := mkConst ``Real
  let zero ← mkNumeral real 0
  let one ← mkNumeral real 1
  let decide (statement : Expr) : MetaM (Option Bool) := do
    let goal ← mkFreshExprMVar statement
    let decision ← IO.mkRef none
    discard <| (Lean.Elab.Tactic.run goal.mvarId! do
      decision.set (← Roundoff.decideNumerals? goal.mvarId!)).run'
    decision.get
  unless (← decide (← mkAppM ``LE.le #[zero, ← mkAppM ``Neg.neg #[one]])) == some false do
    throwError "0 ≤ -1 is not refuted"
  unless (← decide (← mkAppM ``LT.lt #[← mkAppM ``Neg.neg #[one], zero])) == some true do
    throwError "-1 < 0 is not proved"
  withLocalDeclD `a real fun a => do
    unless (← decide (← mkAppM ``LE.le #[zero, a])) == none do
      throwError "the sign of a variable passes for a comparison of numerals"
    let positive ← mkAppM ``LT.lt #[zero, a]
    unless ← session.positivityFails positive do
      throwError "positivity is asked for the sign of a variable no hypothesis is about"
    unless ← session.positivityFails (← mkAppM ``LE.le #[a, zero]) do
      throwError "positivity is asked for an upper bound"
    if ← session.positivityFails (← mkAppM ``LE.le #[zero, ← mkAppM ``Real.sqrt #[a]]) then
      throwError "positivity is not asked for a square root"
    withLocalDeclD `h (← mkAppM ``LE.le #[one, a]) fun _ => do
      if ← session.positivityFails positive then
        throwError "positivity is not asked under a hypothesis that bounds the variable"

open Lean Meta in
-- A sign rule of the reals with its instances found has its two factors and its two premises
-- left to find, and no instance. Applied to a product it leaves the signs of the factors. In a
-- context that could supply an instance the rule is the constant, and so is a rule that states
-- its own carrier.
run_meta do
  let real := mkConst ``Real
  let rule := ``mul_nonneg_of_nonpos_of_nonpos
  let seed := (← Roundoff.Session.prepare).seed
  let applied ← Roundoff.Analyze.realRule seed true rule
  let pending ← getMVars applied
  unless applied.getAppFn.isConstOf rule && pending.size == 4 do
    throwError "the rule with its instances is {applied}"
  for argument in pending do
    if (← isClass? (← argument.getType)).isSome then
      throwError "{applied} has an instance left to find"
  unless (← Roundoff.Analyze.realRule seed false rule).isConst do
    throwError "the rule keeps instances where the context could supply one"
  unless (← Roundoff.Analyze.realRule seed true ``Real.sqrt_pos_of_pos).isConst do
    throwError "a rule that states its carrier is applied to another"
  withLocalDeclD `a real fun a => withLocalDeclD `b real fun b => do
    let goal ← mkFreshExprMVar
      (← mkAppM ``LE.le #[← mkNumeral real 0, ← mkAppM ``HMul.hMul #[a, b]])
    let premises ← withTransparency .instances
      (goal.mvarId!.apply (← Roundoff.Analyze.realRule seed true rule))
    let types ← premises.mapM fun premise => do instantiateMVars (← premise.getType)
    unless types.all (·.isAppOfArity ``LE.le 4) && types.map (·.getArg! 2) == [a, b] do
      throwError "the rule leaves the premises {types}"

/-! ## Operands exposed once -/

/-- A definition that stands for a product. -/
def scaledBy (x y : Binary32) : Binary32 := x * y

open Lean Meta in
-- The key of a sum shows the product that a definition of its operand stands for, with class
-- methods and FloatLib's operations as written. With the operands of a session, the key is the
-- same, the exposed operand is kept, and the key of a difference with that operand reads it
-- there: it is the key that an exposure of its own gives.
run_meta do
  let carriers ← IO.mkRef {}
  let operands : IO.Ref (Std.HashMap Expr Expr) ← IO.mkRef {}
  let written (config : Meta.Config) (info : ConstantInfo) : CoreM Bool := do
    if (← getProjectionFnInfo? info.name).any (·.fromClass) then return false
    Roundoff.programCanUnfold {} false config info
  let expose (key : Expr) (operands? : Option (IO.Ref (Std.HashMap Expr Expr))) : MetaM Expr :=
    withCanUnfoldPred written (withDefault (Roundoff.exposeOperands carriers key true operands?))
  let value := mkConst ``Binary32
  withLocalDeclD `a value fun a => withLocalDeclD `b value fun b => do
    let operand ← mkAppM ``scaledBy #[a, b]
    let sum ← mkAppM ``ExecFloat.Binary.toReal #[← mkAppM ``HAdd.hAdd #[operand, a]]
    let difference ← mkAppM ``ExecFloat.Binary.toReal #[← mkAppM ``HSub.hSub #[operand, b]]
    let alone ← expose sum none
    if (alone.find? (·.isConstOf ``scaledBy)).isSome then
      throwError "the key {alone} keeps the definition of its operand"
    unless alone == (← expose sum (some operands)) do
      throwError "the key of a sum differs with the operands of a session"
    let some kept := (← operands.get).get? operand |
      throwError "the exposed operand is not kept"
    let other ← expose difference (some operands)
    unless (other.find? (· == kept)).isSome do
      throwError "the key {other} does not read the kept operand {kept}"
    unless other == (← expose difference none) do
      throwError "the key of a difference differs with the operands of a session"

/-! ## Repeated real terms, named once each -/

open Lean Meta Elab in
-- A sum that occurs in a product and a quotient that hold it is named first, the product reads
-- it by its name, the quotient reads the product, and the reference and the budget read all
-- three. The statement with the names is the statement by definition.
run_meta do
  let statement ← Term.TermElabM.run' do
    let statement ← Term.elabTerm (← `(∀ (a b c u : ℝ),
      |u - ((a + b) * (a + b) / c + (a + b) * (a + b))| ≤
        (a + b) * (a + b) / c * c + ((a + b) * (a + b) / c - (a + b)))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars statement
  forallBoundedTelescope statement (some 4) fun inputs body => do
    let named ← Roundoff.shareSubterms body (threshold := 5)
    unless ← isDefEq named body do throwError "the named statement is another statement"
    -- A statement without a descriptor has no format to spell by name.
    unless (← Roundoff.nameFormats body) == body do
      throwError "a statement without a format is respelled"
    let a := inputs[0]!; let b := inputs[1]!; let c := inputs[2]!
    let rec parts (term : Expr) (found : Array (Name × Expr)) : Array (Name × Expr) × Expr :=
      match term with
      | .letE name _ value inner _ =>
          parts (inner.instantiate1 (mkConst name)) (found.push (name, value))
      | _ => (found, term)
    let (bound, conclusion) := parts named #[]
    let sum ← mkAppM ``HAdd.hAdd #[a, b]
    let name (part : Name) : Expr := mkConst part
    unless bound.map (·.1) == #[`sum, `product, `quotient, `reference, `error] do
      throwError "the parts are named {bound.map (·.1)}"
    unless bound[0]!.2 == sum do throwError "the sum is {bound[0]!.2}"
    unless bound[1]!.2.getAppArgs.extract 4 6 == #[name `sum, name `sum] do
      throwError "the product is {bound[1]!.2}"
    unless bound[2]!.2.getAppArgs.extract 4 6 == #[name `product, c] do
      throwError "the quotient is {bound[2]!.2}"
    unless bound[3]!.2.getAppArgs.extract 4 6 == #[name `quotient, name `product] do
      throwError "the reference is {bound[3]!.2}"
    if (bound[4]!.2.find? (· == sum)).isSome || (conclusion.find? (· == sum)).isSome then
      throwError "the budget or the bound repeats the sum"

/-! ## Lemma sets kept for the file -/

open Lean Meta in
-- After one analysis the process keeps the semantic lemmas of the registered rules, which are
-- of imported modules. It keeps no traversal lemmas: one of them is applied in reverse.
run_meta do
  discard Roundoff.Session.prepare
  let hash ← Roundoff.rulesHash
  let kept (kind : Name) : MetaM (Option Bool) :=
    return (((← Roundoff.preparedRules.get).get? hash).bind (·.lemmas.get? kind)).map
      (·.isSome)
  unless (← kept `semantic) == some true do throwError "the semantic lemmas are not kept"
  unless (← kept `fold) == some false do
    throwError "the traversal lemmas, with a rewrite applied in reverse, are kept"

section Local

/-- A read law of this file. -/
theorem headD_replicate (n : Nat) : (List.replicate (n + 1) 0).headD 1 = 0 := rfl

/-- An extension that tidies with the law. -/
meta def tidied : Roundoff.Extension where
  readRewrites := #[``headD_replicate]

attribute [local roundoff_extension] tidied

open Lean Meta in
-- A tidying set with a lemma of this file is built by every analysis.
run_meta do
  discard Roundoff.Session.prepare
  let kept := ((← Roundoff.preparedRules.get).get? (← Roundoff.rulesHash)).bind
    (·.lemmas.get? `budget)
  unless kept matches some none do throwError "a tidying set with a lemma of this file is kept"

end Local

/-! ## Registered storage and observations, as sets -/

section Registered

/-- An extension with two names of storage and an observation. -/
meta def stored : Roundoff.Extension where
  storage := #[`FloatLibTests.Stored, ``List.replicate]
  observations := #[``List.headD]

attribute [local roundoff_extension] stored

open Lean Meta in
-- A name of the registered storage and every declaration under one are storage, and a name
-- that only begins like one, or is above one, is not. A term is an observation when it mentions
-- a registered one, a function coercion or Lean's getter.
run_meta do
  for (name, expected) in [(`FloatLibTests.Stored, true),
      (`FloatLibTests.Stored.buffer.size, true), (``List.replicate, true),
      (`FloatLibTests.Storedx, false), (`FloatLibTests, false), (``List.map, false)] do
    unless (← Roundoff.isStorage name) == expected do
      throwError "{name} is read as storage: {!expected}"
  for (name, expected) in [(``List.headD, true), (``GetElem.getElem, true),
      (``CoeFun.coe, true), (``List.map, false)] do
    unless (← Roundoff.hasObservation (mkConst name)) == expected do
      throwError "{name} is read as an observation: {!expected}"

end Registered

/-! ## Types that reach a container -/

section Containers

/-- A record with a list among its fields. -/
structure Samples where
  /-- How many samples are kept. -/
  count : ℕ
  /-- The samples. -/
  values : List Binary32

/-- An extension whose containers are the lists. -/
meta def listed : Roundoff.Extension where
  containers := #[``List]

attribute [local roundoff_extension] listed

open Lean Meta in
-- A list is found at its head, and a record through the field that holds one: neither search
-- records a constant. A pair of scalars reaches no list, and the constants searched for it are
-- skipped from then on. A visited constant is searched no further.
run_meta do
  let free ← IO.mkRef ({} : NameSet)
  let pair := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (mkConst ``Bool)
  let list := mkApp (mkConst ``List [.zero]) pair
  unless ← Roundoff.hasContainer free list do throwError "a list is not found"
  unless ← Roundoff.hasContainer free (mkConst ``Samples) do
    throwError "a record with a list field is not found"
  unless (← free.get).isEmpty do throwError "a search that found a container kept a constant"
  if ← Roundoff.hasContainer free pair then throwError "a pair of scalars reaches a container"
  for name in [``Prod, ``Nat, ``Bool] do
    unless (← free.get).contains name do throwError "{name} would be searched again"
  let search (visited : NameSet) (type : Expr) : MetaM (Bool × NameSet) :=
    return (Roundoff.containsContainer (← getEnv) #[``List] type).run visited
  let (found, visited) ← search {} list
  unless found && visited.isEmpty do throwError "the entries of a list were searched"
  if (← search (({} : NameSet).insert ``Samples) (mkConst ``Samples)).1 then
    throwError "a visited record is searched again"

end Containers

/-! ## Rules that read a container, prepared once -/

open Lean Meta Elab Tactic in
-- Each hypothesis and each instance of the first context is about its variables: a registered
-- rule has none of them, so preparing it reads nothing there. The order facts of a mixed
-- analysis read containers, so every analysis prepares them, and there the process keeps them
-- for the goals of this kind and not for the others. A hypothesis whose left side is a numeral
-- rewrites that numeral in a rule, a hypothesis without variables can close a side condition
-- of one, and an instance of a type without variables is found for a rule about that type.
run_meta do
  let inContext (binders : TSyntax `term) (check : TacticM Unit) : MetaM Unit := do
    let binders ← Term.TermElabM.run' do
      let binders ← Term.elabTerm binders none
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars binders
    lambdaTelescope binders fun _ _ => do
      let goal ← mkFreshExprMVar (mkConst ``True)
      discard <| (Lean.Elab.Tactic.run goal.mvarId! check).run'
  inContext (← `(fun {format : FloatFormat} (x y : ℝ) (_ : x = y)
      (_ : ∀ n : ℕ, x ≤ n → y ≤ n) (_ : x ≠ 0) (_ : format.isIEEE = true) => ())) do
    unless ← Roundoff.isInertContext do
      throwError "hypotheses about the variables of the context pass for rewrites of a rule"
    let session ← (← Roundoff.Session.prepare).index (mixed := true)
    let fact := ``ExecFloat.Binary.toReal_add_nonneg
    unless ← Roundoff.isKeptRule session.seed fact 5 true do
      throwError "the order fact {fact} is not kept for the goals that take no part"
    if ← Roundoff.isKeptRule session.seed fact 5 false then
      throwError "the order fact {fact} is kept for every goal"
    -- Every registered rule here is of an imported module, so the process keeps each entry
    -- and with them the index, which the next goal of this kind reads.
    unless (← Roundoff.indexedSessions.get).contains (session.seed, true) do
      throwError "the index of the registered rules is not kept"
  inContext (← `(fun (x : ℝ) (_ : (2 : ℝ) = x) => ())) do
    if ← Roundoff.isInertContext then throwError "a rewrite of a numeral passes for inert"
  inContext (← `(fun (x : ℝ) (_ : 0 ≤ x) (_ : ∀ n : ℕ, n + 0 = n) => ())) do
    if ← Roundoff.isInertContext then throwError "a closed hypothesis passes for inert"
  inContext (← `(fun (x : ℝ) (_ : 0 ≤ x) [Inhabited Binary32] => ())) do
    if ← Roundoff.isInertContext then throwError "a closed instance passes for inert"

/-! ## The cost of a generated theorem -/

variable {format : FloatFormat} {plan : Configured.StoragePlan format} {code : Type}
  [ExecFloat.ModelCodec plan (Model format) code]
  [ExecFloat.Backend.PolicyFor (Configured.Family format code plan)]

local notation "Value" => ExecFloat (Configured.Family format code plan)

/-- The sum over the rows of a matrix of the dot product of each row with a vector. -/
def rowSums {m n : Nat} (w : Fin m → Fin n → Value) (x : Fin n → Value) : Value :=
  Fin.foldl m (fun s i => s + Fin.foldl n (fun t j => t + w i j * x j) 0) 0

/-- The absolute theorem of the two loops. It prepares the registered rules of this file, so
that the check below measures the analysis alone. -/
roundoff theorem rowSums_error :=
  fun {m n : Nat} (w : Fin m → Fin n → Value) (x : Fin n → Value)
      (hformat : format.isIEEE = true) => ExecFloat.Binary.toReal (rowSums w x)

open Lean Elab Command in
-- The mixed analysis of the two loops, in a context whose binders are the section's format and
-- dictionaries: it shares its simplifications and the estimates of the inner loop, and stays
-- within a budget that an analysis sharing neither exceeds.
run_cmd do
  let start ← IO.getNumHeartbeats
  elabCommand (← `(command| roundoff mixed theorem $(mkIdent `rowSums_mixedError) :=
    fun {m n : Nat} (w : Fin m → Fin n → Value) (x : Fin n → Value)
        (hformat : format.isIEEE = true) => ExecFloat.Binary.toReal (rowSums w x)))
  let used := ((← IO.getNumHeartbeats) - start) / 1000
  if used > 5800 then throwError "rowSums_mixedError used {used} heartbeats"

/-- The second mixed derivative of `a * b / c` along two directions, as one expression of its
twelve inputs: the three values, their derivatives along each direction and the mixed ones. -/
def quotientSecond (x : Fin 12 → Value) : Value :=
  let a := x 0; let b := x 1; let c := x 2; let da := x 3; let db := x 4; let dc := x 5
  let ta := x 6; let tb := x 7; let tc := x 8; let tda := x 9; let tdb := x 10
  let tdc := x 11
  let first := tda * b + a * tdb + (da * tb + ta * db)
  let second := tdc * (a * b) + dc * (ta * b + a * tb) + (da * b + a * db) * tc
  (first - (second - (dc + dc) * (a * b) * tc / c) / c) / c

/-- The absolute theorem of one quotient. It prepares the rules of the four operations, so that
the check below measures the analysis alone. -/
roundoff theorem quotient_error :=
  fun (x : Fin 4 → Value) (hformat : format.isIEEE = true) =>
    ExecFloat.Binary.toReal ((x 0 * x 1 + x 2 - x 3) / x 1)

open Lean Elab Command in
-- The absolute analysis of the expression: its premises, the finiteness of each product, sum
-- and quotient, are compared at their operands, and it stays within a budget that unfolding the
-- operations of two of them for each comparison exceeds.
run_cmd do
  let start ← IO.getNumHeartbeats
  elabCommand (← `(command| roundoff theorem $(mkIdent `quotientSecond_error) :=
    fun (x : Fin 12 → Value) (hformat : format.isIEEE = true) =>
      ExecFloat.Binary.toReal (quotientSecond x)))
  let used := ((← IO.getNumHeartbeats) - start) / 1000
  if used > 6000 then throwError "quotientSecond_error used {used} heartbeats"

/-- The sum of the products of sixteen pairs. -/
def dot (x y : Fin 16 → Value) : Value :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 + x 5 * y 5 + x 6 * y 6 + x 7 * y 7 +
    x 8 * y 8 + x 9 * y 9 + x 10 * y 10 + x 11 * y 11 + x 12 * y 12 + x 13 * y 13 +
    x 14 * y 14 + x 15 * y 15

open Lean Elab Command in
-- The absolute analysis of the sum: the finiteness of each partial sum is a premise, and two
-- partial sums are compared as two additions of the carrier. It stays within a budget that
-- comparing them as the sums they are written as exceeds several times.
run_cmd do
  let start ← IO.getNumHeartbeats
  elabCommand (← `(command| roundoff theorem $(mkIdent `dot_error) :=
    fun (x y : Fin 16 → Value) (hformat : format.isIEEE = true) =>
      ExecFloat.Binary.toReal (dot x y)))
  let used := ((← IO.getNumHeartbeats) - start) / 1000
  if used > 14000 then throwError "dot_error used {used} heartbeats"

/-- A polynomial of degree sixteen in Horner form. -/
def horner (c : Fin 17 → Value) (x : Value) : Value :=
  ((((((((((((((((c 16 * x + c 15) * x + c 14) * x + c 13) * x + c 12) * x + c 11) * x + c 10) *
    x + c 9) * x + c 8) * x + c 7) * x + c 6) * x + c 5) * x + c 4) * x + c 3) * x + c 2) * x +
    c 1) * x + c 0)

open Lean Elab Command in
-- The mixed analysis of the polynomial: its premises bound the references of its steps, each
-- of which holds the reference of the step before. A pair of them is compared once for all the
-- pairs of premises that hold it, within a budget that comparing it for each exceeds several
-- times.
run_cmd do
  let start ← IO.getNumHeartbeats
  elabCommand (← `(command| roundoff mixed theorem $(mkIdent `horner_mixedError) :=
    fun (c : Fin 17 → Value) (x : Value) (hformat : format.isIEEE = true) =>
      ExecFloat.Binary.toReal (horner c x)))
  let used := ((← IO.getNumHeartbeats) - start) / 1000
  if used > 22000 then throwError "horner_mixedError used {used} heartbeats"

/-! ## A rule registered between two analyses -/

/-- Half of a value. -/
def halve (x : Value) : Value := x / 2

/-- The mixed theorem of `halve`, registered as a rule below. -/
roundoff mixed theorem halve_mixedError :=
  fun (x : Value) (hformat : format.isIEEE = true) => ExecFloat.Binary.toReal (halve x)

open Lean Meta Elab Tactic in
/-- Whether `halve` heads a rule of the index that an analysis reads now. -/
meta def halveRuled : MetaM Bool := do
  let goal ← mkFreshExprMVar (mkConst ``True)
  let ruled ← IO.mkRef false
  discard <| (Lean.Elab.Tactic.run goal.mvarId! do
    let session ← (← Roundoff.Session.prepare).index (mixed := true)
    ruled.set (session.ruled.contains ``halve)).run'
  ruled.get

open Lean Meta in
-- The index that the process keeps is the index of one set of rules. Before the theorem of
-- `halve` is registered no rule is about `halve`.
run_meta do
  if ← halveRuled then throwError "`halve` heads a rule before one is registered"

attribute [local roundoff_rule] halve_mixedError

open Lean Meta in
-- Once it is registered the next analysis indexes it: the kept index of the other rules is not
-- read for this set.
run_meta do
  unless ← halveRuled do throwError "the registered theorem of `halve` is not indexed"

/-! ## An instance or a reducibility declared between two analyses -/

/-- A type of this file, for an instance. -/
structure Marker where
  /-- A tag. -/
  tag : Nat

/-- A definition of this file, for a reducibility attribute. -/
def doubled (x : ℝ) : ℝ := x + x

open Lean Meta in
/-- Prepare the rules, and return whether the process had kept them for the current
environment, and whether it then keeps them with the terms they were prepared from. -/
meta def keptForNow : MetaM (Bool × Bool) := do
  let key ← Roundoff.rulesKey
  let hash := Roundoff.rulesKeyHash key
  let before := ((← Roundoff.preparedRules.get).get? hash).any (·.key == key)
  discard Roundoff.Session.prepare
  return (before, ((← Roundoff.preparedRules.get).get? hash).any (·.key == key))

-- The rules are prepared for this point of the file, and kept with what they were prepared from.
run_meta do
  let (_, kept) ← keptForNow
  unless kept do throwError "the prepared rules are not kept with their key"
  unless (← keptForNow).1 do throwError "the next preparation does not read the kept rules"

instance : Inhabited Marker := ⟨⟨0⟩⟩

-- An instance is declared: what the process kept before it is not read.
run_meta do
  if (← keptForNow).1 then throwError "the rules kept before an instance are read after it"

attribute [local irreducible] doubled

-- A reducibility is given: what the process kept before it is not read.
run_meta do
  if (← keptForNow).1 then
    throwError "the rules kept before a reducibility attribute are read after it"

/-! ## An instance that a local attribute removes or adds between two analyses -/

open Lean Meta in
/-- Whether the sign rule of a product of two nonpositive reals, with the instances that the
rules prepared now find for it, holds `used`. -/
meta def signRuleUses (used : Name) : MetaM Bool := do
  let session ← Roundoff.Session.prepare
  let applied ← Roundoff.Analyze.realRule session.seed true ``mul_nonneg_of_nonpos_of_nonpos
  return applied.getUsedConstants.contains used

-- The rule is found with the preorder of the reals that Mathlib declares, and the process
-- keeps it with that instance.
run_meta do
  Roundoff.preparedRules.set {}
  discard keptForNow
  unless ← signRuleUses ``Real.instPreorder do
    throwError "the sign rule of a product does not hold the preorder of the reals"

section Removed

attribute [-instance] Real.instPreorder

-- The instance is removed in this section. What the process kept before is not read: the
-- rules are prepared again, and the sign rule is found again, with another preorder.
run_meta do
  if (← keptForNow).1 then throwError "the rules kept before an instance was removed are read"
  if ← signRuleUses ``Real.instPreorder then
    throwError "the sign rule holds an instance that is removed"

end Removed

-- After the section the instance is in effect again, and what the process kept before the
-- section is read again.
run_meta do
  unless (← keptForNow).1 do
    throwError "the rules kept before the section are not read after it"
  unless ← signRuleUses ``Real.instPreorder do
    throwError "the sign rule does not hold the instance that is in effect again"

section Added

attribute [local instance] Classical.propDecidable

-- An instance is added in this section: what the process kept before is not read.
run_meta do
  if (← keptForNow).1 then throwError "the rules kept before an instance was added are read"

end Added

open Lean Meta in
-- A set kept under the same hash for other terms is not read, and is replaced. The new set has
-- a seed of its own, so nothing that the process kept under the seed of the other set is read:
-- no sign rule with its instances, no indexed rule and no index. A set prepared after the
-- process dropped the ones it kept has a new seed too.
run_meta do
  let key ← Roundoff.rulesKey
  let hash := Roundoff.rulesKeyHash key
  let rule := ``mul_nonneg_of_nonpos_of_nonpos
  let other ← Roundoff.Session.prepare
  discard <| Roundoff.Analyze.realRule other.seed true rule
  unless (← Roundoff.Analyze.realRules.get).contains (other.seed, rule) do
    throwError "the sign rule is not kept under the seed of its set"
  Roundoff.preparedRules.modify fun sets => sets.modify hash fun prepared =>
    { prepared with key := prepared.key.push (`other, mkNatLit 0), boundaries := {} }
  let session ← Roundoff.Session.prepare
  unless ((← Roundoff.preparedRules.get).get? hash).any (·.key == key) do
    throwError "a set of the same hash and another key is kept"
  if session.boundaries.isEmpty then throwError "a set of another key is read"
  if session.seed == other.seed then throwError "the new set has the seed of the other one"
  if (← Roundoff.Analyze.realRules.get).contains (session.seed, rule) then
    throwError "a sign rule of the other set is kept under the seed of the new one"
  if (← Roundoff.indexedRules.get).contains session.seed then
    throwError "indexed rules of the other set are kept under the seed of the new one"
  if (← Roundoff.indexedSessions.get).contains (session.seed, true) ||
      (← Roundoff.indexedSessions.get).contains (session.seed, false) then
    throwError "an index of the other set is kept under the seed of the new one"
  Roundoff.preparedRules.set {}
  let next ← Roundoff.Session.prepare
  if next.seed == session.seed || next.seed == other.seed then
    throwError "a set prepared after the kept ones were dropped has the seed of an earlier one"

/-! ## Two instances of one priority, activated in opposite orders -/

/-- A class of this file with two scoped instances of the same priority. -/
class Pick where
  /-- The instance's choice. -/
  choice : Nat

namespace PickFirst
/-- An instance that only `open PickFirst` activates. -/
scoped instance first : Pick := ⟨1⟩
end PickFirst

namespace PickSecond
/-- An instance that only `open PickSecond` activates. -/
scoped instance second : Pick := ⟨2⟩
end PickSecond

open Lean Meta in
-- Type class resolution tries the instance activated last first, so the two orders select
-- different instances, and the instances of rule preparation have different keys for them. An
-- activation repeated in between leaves the state, and the key, as they are.
run_meta do
  let base ← getEnv
  let activate (namespaces : List Name) : Environment :=
    namespaces.foldl (instanceExtension.activateScoped · ·) base
  let first := (``PickFirst.first).getPrefix
  let second := (``PickSecond.second).getPrefix
  let chosen (environment : Environment) : MetaM Lean.Expr :=
    withEnv environment do instantiateMVars (← synthInstance (mkConst ``Pick))
  let keyAt (environment : Environment) : MetaM (Array (Name × Lean.Expr)) :=
    withEnv environment Roundoff.instancesKey
  if (← chosen (activate [first, second])) == (← chosen (activate [second, first])) then
    throwError "the two activation orders select the same instance"
  if (← keyAt (activate [first, second])) == (← keyAt (activate [second, first])) then
    throwError "two activation orders that select different instances have the same key"
  unless (← keyAt (activate [first, first, second])) == (← keyAt (activate [first, second])) do
    throwError "the same instances in the same order give two keys"

open Lean Meta in
-- Type class resolution does not use private instances while the environment is exporting, and
-- a smaller result size, depth or recursion limit can prune an answer, so the export mode, the
-- limits and the compatibility option of backtracking are in the key.
run_meta do
  let base ← getEnv
  if (← withEnv (base.setExporting true) Roundoff.instancesKey) ==
      (← withEnv (base.setExporting false) Roundoff.instancesKey) then
    throwError "the key does not tell the two export modes apart"
  if (← withOptions (synthInstance.maxSize.set · 8) Roundoff.instancesKey) ==
      (← Roundoff.instancesKey) then
    throwError "the key does not tell two limits of the result size apart"
  if (← withOptions (maxSynthPendingDepth.set · 2) Roundoff.instancesKey) ==
      (← withOptions (maxSynthPendingDepth.set · 1) Roundoff.instancesKey) then
    throwError "the key does not tell two depths of pending instances apart"
  if (← withOptions (backward.synthInstance.canonInstances.set · false) Roundoff.instancesKey) ==
      (← withOptions (backward.synthInstance.canonInstances.set · true) Roundoff.instancesKey) then
    throwError "the key does not tell the two settings of canonInstances apart"
  if (← withOptions (maxRecDepth.set · 2000) Roundoff.instancesKey) ==
      (← withOptions (maxRecDepth.set · 1000) Roundoff.instancesKey) then
    throwError "the key does not tell two recursion limits apart"

end FloatLibTests.Conformance.BinaryInterchange.RoundoffSessions
