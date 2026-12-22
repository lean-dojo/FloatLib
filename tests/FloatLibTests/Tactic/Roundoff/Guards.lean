/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Configured
public import FloatLib.Tactic.Roundoff

/-!
# Branch guards that a registered theorem refutes

A theorem concluding that a Boolean test is false, such as the NaN test of a finite value, decides
a branch guard on that test. These checks read the generated statements: a guard that a registered
theorem refutes from the context leaves one branch, while one it refutes only with an open
obligation leaves both. A refutation whose premise is an automatic argument, as configured theorems
take their format proof, is read as the proposition the premise states. A registered rule stated
like a generated theorem whose finiteness part normalization decides is not indexed by that part,
and a rule whose input premise bounds every entry of the container a read reads is not applied to
that read. A guard chosen by other guards is simplified once at each level: the analysis under
twelve nested guards costs about what it costs under four. Without the import of the model rules,
the refusals of a scaling and of a cast into a destination that is not IEEE name that import.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.RoundoffGuards

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

variable {format : FloatFormat} {plan : Configured.StoragePlan format} {code : Type}
  [ExecFloat.ModelCodec plan (Model format) code]

local notation "Value" => ExecFloat (Configured.Family format code plan)

/-- A finite configured value is not a NaN: a refutation of the guard `isNaN x = true`. -/
theorem isNaN_eq_false_of_isFinite {x : Value} (hx : ExecFloat.Binary.isFinite x = true) :
    ExecFloat.Binary.isNaN x = false :=
  Model.isNaN_eq_false_of_isFinite_eq_true _ hx

/-- The same refutation with its premise an automatic argument. -/
theorem Automatic.isNaN_eq_false_of_isFinite {x : Value}
    (hx : ExecFloat.Binary.isFinite x = true := by assumption) : ExecFloat.Binary.isNaN x = false :=
  Model.isNaN_eq_false_of_isFinite_eq_true _ hx

/-- A rule stated like a generated theorem whose finiteness part is its own premise: normalizing
that part with the premise leaves no equality to index it by. -/
theorem entry_mixedError (xs : Array Value) (i : Nat) (h : i < xs.size)
    (hfinite : ExecFloat.Binary.isFinite xs[i] = true) :
    ExecFloat.Binary.isFinite xs[i] = true ∧
      MixedError (ExecFloat.Binary.toReal xs[i]) (ExecFloat.Binary.toReal xs[i]) 0 0 :=
  ⟨hfinite, MixedError.of_eq rfl⟩

/-- The entries of a pair in the other order. -/
def flip (xs : Vector Value 2) : Vector Value 2 := xs.reverse

/-- Entry `i` of a flipped pair is within the budget of entry `i.rev` of its input. -/
theorem flip_error (xs : Vector Value 2) (reference error : Fin 2 → ℝ)
    (h : ∀ i : Fin 2, |ExecFloat.Binary.toReal xs[i] - reference i| ≤ error i) (i : Fin 2) :
    |ExecFloat.Binary.toReal (flip xs)[i] - reference i.rev| ≤ error i.rev := by
  simpa [flip, Fin.rev] using h i.rev

/-- A rule that bounds a read of a vector by a bound on every entry of the same vector. -/
theorem entry_error (xs : Vector Value 2) (reference error : Fin 2 → ℝ)
    (h : ∀ i : Fin 2, |ExecFloat.Binary.toReal xs[i] - reference i| ≤ error i) (i : Fin 2) :
    |ExecFloat.Binary.toReal xs[i] - reference i| ≤ error i :=
  h i

variable [ExecFloat.Backend.PolicyFor (Configured.Family format code plan)]

/-- The square of a value, and zero at a NaN. -/
def squareOrZero (x : Value) : Value := if ExecFloat.Binary.isNaN x then 0 else x * x

section Stated

attribute [local roundoff_rule] isNaN_eq_false_of_isFinite

/-- A finite input refutes the guard, so the statement is the square's, with no branch. -/
roundoff mixed theorem square_or_zero_mixedError :=
  fun (x : Value) (hformat : format.isIEEE = true) (hx : ExecFloat.Binary.isFinite x = true) =>
    ExecFloat.Binary.toReal (squareOrZero x)

example (x : Value) (hformat : format.isIEEE = true) (hx : ExecFloat.Binary.isFinite x = true) :=
  show _ → ExecFloat.Binary.isFinite (squareOrZero x) = true ∧
    MixedError (ExecFloat.Binary.toReal (squareOrZero x))
      (ExecFloat.Binary.toReal x * ExecFloat.Binary.toReal x) _ _ from
    square_or_zero_mixedError x hformat hx

/-- Without it the refutation would leave the input's finiteness open, so both branches stay. -/
roundoff mixed theorem square_or_zero_open_mixedError :=
  fun (x : Value) (hformat : format.isIEEE = true) => ExecFloat.Binary.toReal (squareOrZero x)

example (x : Value) (hformat : format.isIEEE = true) :=
  show _ → ExecFloat.Binary.isFinite (squareOrZero x) = true ∧
    MixedError (ExecFloat.Binary.toReal (squareOrZero x))
      (if ExecFloat.Binary.isNaN x = true then 0 else _) _ _ from
    square_or_zero_open_mixedError x hformat

end Stated

section Automatic

attribute [local roundoff_rule] Automatic.isNaN_eq_false_of_isFinite

/-- The refutation with an automatic premise decides the guard from the context as well. -/
roundoff mixed theorem square_or_zero_automatic_mixedError :=
  fun (x : Value) (hformat : format.isIEEE = true) (hx : ExecFloat.Binary.isFinite x = true) =>
    ExecFloat.Binary.toReal (squareOrZero x)

example (x : Value) (hformat : format.isIEEE = true) (hx : ExecFloat.Binary.isFinite x = true) :=
  show _ → ExecFloat.Binary.isFinite (squareOrZero x) = true ∧
    MixedError (ExecFloat.Binary.toReal (squareOrZero x))
      (ExecFloat.Binary.toReal x * ExecFloat.Binary.toReal x) _ _ from
    square_or_zero_automatic_mixedError x hformat hx

end Automatic

section Index

attribute [local roundoff_rule] entry_mixedError

/-- Its finiteness part is not indexed, and the mixed analysis of another computation still
succeeds. -/
roundoff mixed theorem index_guard_mixedError :=
  fun (x y : Value) (hformat : format.isIEEE = true) => ExecFloat.Binary.toReal (x + y)

end Index

section Pointwise

attribute [local roundoff_rule] flip_error

open Lean Elab Command in
-- With `entry_error` registered too, the analysis of a flipped pair's sum rejects it at each read
-- instead of supplying its premise from an analysis of the same read, so it costs about the same.
run_cmd do
  let analyze (name : Name) : CommandElabM Nat := do
    let start ← IO.getNumHeartbeats
    elabCommand (← `(command| roundoff theorem $(mkIdent name) :=
      fun (x : Vector Value 2) =>
        ExecFloat.Binary.toReal ((flip x)[(0 : Fin 2)] + (flip x)[(1 : Fin 2)])))
    return ((← IO.getNumHeartbeats) - start) / 1000
  let alone ← analyze `flip_sum_error
  elabCommand (← `(command| attribute [local roundoff_rule] entry_error))
  let both ← analyze `flip_sum_entry_error
  if both > 2 * alone then
    throwError "flip_sum_entry_error used {both} heartbeats, flip_sum_error {alone}"

/-- Both analyses state the same theorem. -/
example : @flip_sum_error = @flip_sum_entry_error := rfl

end Pointwise

section Nested

/-- `guard% n f` is `f 0` under `n` conditionals `if · then f 1 else f 2`, written out. -/
local syntax "guard% " num ident : term

local macro_rules
  | `(guard% $depth $flags) => do
      let mut guard ← `($flags 0)
      for _ in [:depth.getNat] do
        guard ← `(if $guard then $flags 1 else $flags 2)
      return guard

/-- A square or a double, by a guard that guards choose, four deep. -/
def gated4 (f : Fin 3 → Bool) (x : Value) : Value := if guard% 4 f then x * x else x + x

/-- The same with the guards twelve deep. -/
def gated12 (f : Fin 3 → Bool) (x : Value) : Value := if guard% 12 f then x * x else x + x

open Lean Elab Command in
-- Each guard is simplified once, in the caches of the normalizer, so eight more levels add
-- little. Conditional rewrites that select a branch simplify its guard for their own premises
-- and made the deeper analysis several times the shallow one. The first analysis of the
-- section prepares the rules and is not measured.
run_cmd do
  let analyze (name program : Name) : CommandElabM Nat := do
    let start ← IO.getNumHeartbeats
    elabCommand (← `(command| roundoff theorem $(mkIdent name) :=
      fun (f : Fin 3 → Bool) (x : Value) (hformat : format.isIEEE = true) =>
        ExecFloat.Binary.toReal ($(mkIdent program) f x)))
    return ((← IO.getNumHeartbeats) - start) / 1000
  let _ ← analyze `gated4_first_error `gated4
  let shallow ← analyze `gated4_error `gated4
  let deep ← analyze `gated12_error `gated12
  if deep > 2 * shallow then
    throwError "gated12_error used {deep} heartbeats, gated4_error {shallow}"

/-- Both cases stay in the statement, under the guard as the program writes it. -/
example (f : Fin 3 → Bool) (x : Value) (hformat : format.isIEEE = true) :=
  show _ → |ExecFloat.Binary.toReal (gated4 f x) - _| ≤ _ from gated4_error f x hformat

end Nested

/-! ## Closed conditions on literals

A literal's range is decided: one that holds leaves no premise, and one that fails, like a division
by the literal `0`, stops the analysis instead of producing a theorem with a false premise. -/

namespace Literals

/-- `1e40` lies above the largest finite binary32 value. -/
def big (x : Binary32) : Binary32 := x + 1e40

/--
error: roundoff: a required numerical condition is false: |↑1e40| ≤
  (Model.posMaxFinite
      (ExecFloat.Binary.descriptor 8 23 FloatFormat.Encoding.ieee (FloatFormat.Encoding.ieee.defaultBias 8)
        ExecFloat.Binary.descriptor_binary32._proof_1 ExecFloat.Binary.descriptor_binary32._proof_2
        ExecFloat.Binary.descriptor_binary32._proof_3 ExecFloat.Binary.descriptor_binary32._proof_4)).toReal
-/
#guard_msgs (error) in
roundoff mixed theorem big_error := fun (x : Binary32) => ExecFloat.Binary.toReal (big x)

/--
error: roundoff: a required numerical condition is false: Model.isFinite
    (Model.ofRat
      (ExecFloat.Binary.descriptor 8 23 FloatFormat.Encoding.ieee (FloatFormat.Encoding.ieee.defaultBias 8)
        ExecFloat.Binary.descriptor_binary32._proof_1 ExecFloat.Binary.descriptor_binary32._proof_2
        ExecFloat.Binary.descriptor_binary32._proof_3 ExecFloat.Binary.descriptor_binary32._proof_4)
      1e40) =
  true
-/
#guard_msgs (error) in
roundoff theorem big_absolute := fun (x : Binary32) => ExecFloat.Binary.toReal (big x)

/-- Division by the literal `0`. -/
def byZero (x : Binary32) : Binary32 := x / 0

/-- error: roundoff: a required numerical condition is false: 0 < 0 -/
#guard_msgs (error) in
roundoff mixed theorem byZero_error := fun (x : Binary32) => ExecFloat.Binary.toReal (byZero x)

/-- `1.5` is in range, a fact the comparison with one alone does not establish. -/
def shift (x : Binary32) : Binary32 := x + 1.5

roundoff mixed theorem shift_error := fun (x : Binary32) => ExecFloat.Binary.toReal (shift x)

/-- The theorem keeps no premise about the literal. -/
example (x : Binary32) (hx : ExecFloat.Binary.isFinite x = true)
    (hrange : |ExecFloat.Binary.toReal x + 1.5| ≤
        (Model.posMaxFinite FloatFormat.binary32).toReal) :
    ExecFloat.Binary.isFinite (shift x) = true :=
  (shift_error x ⟨hx, hrange⟩).1

end Literals

/-! ## Rules that come with an import

This module does not import `Analysis.MixedError.Rounding`, which registers the only rules of a
scaling and of a cast into a destination that is not IEEE. The refusals of both name that import,
in every mode. A sum of E4M3 values, whose rules need an IEEE format with the import too, is
refused without the note. -/

namespace ModelRules

/--
error: roundoff: no numerical rule for x.scale 3; expose its arithmetic or supply an explicit bound
in the context
The rules for a scaling come with the import
`FloatLib.Floats.Formats.BinaryInterchange.Analysis.MixedError.Rounding`.
-/
#guard_msgs (whitespace := lax) in
roundoff mixed theorem scaled_mixedError :=
  fun (x : Model FloatFormat.binary32) => Model.toReal (Model.scale x 3)

/--
error: roundoff: `(ExecFloat.Binary.toModel x).scale e` has no closed forward bound: no rule of
`roundoff` bounds it, in the closed forward mode or in the forward analysis. Expose its
arithmetic, or give `roundoff mixed theorem` its bound as a hypothesis.
The rules for a scaling come with the import
`FloatLib.Floats.Formats.BinaryInterchange.Analysis.MixedError.Rounding`.
-/
#guard_msgs (whitespace := lax) in
roundoff closed theorem scaled_closed :=
  fun (x : Binary32) (e : ℤ) => ExecFloat.Binary.toReal (ExecFloat.Binary.scale x e)

/--
error: roundoff: a required numerical condition is false: FloatFormat.e4m3.isIEEE = true
The rules for a cast into `FloatFormat.e4m3`, a destination that is not IEEE, come with the import
`FloatLib.Floats.Formats.BinaryInterchange.Analysis.MixedError.Rounding`.
-/
#guard_msgs (whitespace := lax) in
roundoff mixed theorem narrowed_mixedError :=
  fun (x : Model FloatFormat.binary32) => Model.toReal (Model.cast _ FloatFormat.e4m3 x)

/--
error: roundoff: a required numerical condition is false: FloatFormat.e4m3.isIEEE = true
-/
#guard_msgs (whitespace := lax) in
roundoff mixed theorem e4m3Sum_mixedError :=
  fun (x y : Model FloatFormat.e4m3) => Model.toReal (Model.add x y)

end ModelRules

end FloatLibTests.Conformance.BinaryInterchange.RoundoffGuards
