/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Instances
public import FloatLib

/-!
# Tagged capabilities and their compiled dependencies

A candidate tagged `@[compiler_optimize]` reaches a format only through a capability instance
whose arguments collect the tagged candidates of its reference operation: a
`Backend.Portfolio`, or the class `Backend.Collected` of the collection, by which
`Capability.ofStatic` chooses between a family's static kernel and the planner. A family with a
static form declares a `Capability.Static` and gets its capability from `ofStatic`. This check runs
at build time over every instance of `ExecFloat.Capability` that the public root of the library
declares, and fails on one that collects nothing: such an instance would fix its candidates
where it was written and ignore a candidate tagged later.

The build log counts the compiled backends by role. A nested branch calls one version of doubling
from a definition compiled before the second compiler equation was registered. The dependency
check must report both equations, and `requireCompiled` must accept the definition. A separate
check follows fixed-point text conversion into the compiler equation for `String.toList`. The
parser must have no unproved replacement on the visible paths. Exchanging a pair tests
a replacement equality with two independent universes.
-/

@[expose] public section

namespace FloatLibTests.CompilerEquations

universe u v

def exchange {α : Type u} {β : Type v} (pair : α × β) : β × α := (pair.2, pair.1)

def exchangePair {α : Type u} {β : Type v} (pair : α × β) : β × α := pair.swap

theorem exchange_eq_exchangePair {α : Type u} {β : Type v} (pair : α × β) :
    exchange pair = exchangePair pair := rfl

def double (value : Nat) := value + value
def twice (value : Nat) := 2 * value
def timesTwo (value : Nat) := value * 2

@[csimp] theorem double_eq_twice : double = twice := funext fun value => (Nat.two_mul value).symm

def fourTimes (value : Nat) := double (double value)

@[csimp] theorem double_eq_timesTwo : double = timesTwo :=
  funext fun value => (Nat.mul_two value).symm

def fourTimesHead : List Nat → Nat
  | [] => 0
  | value :: _ => Bool.casesOn (motive := fun _ => Nat) (value == 0) (fourTimes value) 0

open Lean FloatLib.Numerics.Provenance in
run_meta do
  let paths ← compiledDependencies ``fourTimesHead
  unless [``double_eq_twice, ``double_eq_timesTwo].all paths.equations.contains do
    throwError "missing a compiler equation for doubling in the nonempty, nonzero branch"
  requireCompiled `compiler_optimize ``fourTimesHead
  checkReplacementEquality ``exchangePair ``exchange ``exchange_eq_exchangePair
  let parser := ``FloatLib.Floats.Formats.FixedPoint.Embedded.Text.convert
  let parserPaths ← compiledDependencies parser
  unless parserPaths.equations.contains ``String.toList_eq_toListImpl do
    throwError "the fixed-point parser did not reach the compiler equation for String.toList"
  unless parserPaths.unproved.isEmpty do
    throwError "unproved compiler replacement in the fixed-point text parser"

end FloatLibTests.CompilerEquations

end

public meta section

namespace FloatLibTests.Conformance.Execution.TaggedCapabilities

open Lean Meta Elab Command

/-- The capability instances of the environment whose type collects no tagged candidate. -/
def instancesWithoutPortfolio : MetaM (Array Name) := do
  let capability := ``FloatLib.Floats.ExecFloat.Capability
  let portfolio := ``FloatLib.Floats.ExecFloat.Backend.Portfolio
  let tagged := ``FloatLib.Floats.ExecFloat.Backend.Collected
  let mut missing := #[]
  for name in (instanceExtension.getState (← getEnv)).instanceNames.toList.map (·.1) do
    let type := (← getConstInfo name).type
    let isCapability ← forallTelescopeReducing type fun _ body => do
      let body ← whnfR body
      return body.getAppFn.isConstOf capability
    if isCapability &&
        !(type.find? fun sub => sub.isConstOf portfolio || sub.isConstOf tagged).isSome then
      missing := missing.push name
  return missing

/--
Fail unless every capability instance collects the tagged candidates, and report the tagged
compiled backends by role.
-/
elab "#check_tagged_capabilities" : command => do
  let missing ← liftTermElabM instancesWithoutPortfolio
  unless missing.isEmpty do
    throwError "capability instances that do not read the tagged candidates: {missing}"
  let backends ← liftCoreM FloatLib.Floats.ExecFloat.Backend.Tag.compilerBackends
  let count (role : FloatLib.Floats.ExecFloat.Backend.Tag.Role) :=
    (backends.filter fun backend => backend.role == role).size
  let rules ← liftCoreM FloatLib.Floats.ExecFloat.Backend.Tag.kernelRules
  logInfo m!"every capability instance collects the tagged candidates; tagged compiled \
    backends: \
    {count .alternative} alternatives, {count .direct} direct, {count .baseline} baselines, \
    {count .reference} shared references; \
    tagged kernel rules: {rules.size}"

#check_tagged_capabilities

end FloatLibTests.Conformance.Execution.TaggedCapabilities
