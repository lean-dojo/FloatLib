/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Configured
public import FloatLib.Tactic.Roundoff

/-!
# `nextUp`, `nextDown` and `copySign` in `roundoff`

`nextUp` and `nextDown` move a value to its neighbour, a perturbation of at most one ulp: the
analysis states relative error `2 u` and absolute error `2 η` against the operand and then
propagates the operand's own error. `copySign` is exact, and its reference keeps the sign bit of
the sign source as a branch. These checks read the generated statements for configured values
and for the descriptor model, and C's `nextafter`, a branch between the two neighbours.

The last section checks what the analysis reports when an operand of a real `min`, `max` or
absolute value has no rule: the operand's own message.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.RoundoffAdjacent

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics

variable {format : FloatFormat} {plan : Configured.StoragePlan format} {code : Type}
  [ExecFloat.ModelCodec plan (Model format) code]
  [ExecFloat.Backend.PolicyFor (Configured.Family format code plan)]

local notation "Value" => ExecFloat (Configured.Family format code plan)

local notation "real" => ExecFloat.Binary.toReal

local notation "finite " x => ExecFloat.Binary.isFinite x = true

local notation "u" => Model.unitRoundoffAt format

local notation "η" => Model.underflowErrorAt format

local notation "Ω" => Model.toReal (Model.posMaxFinite format)

/-! ## One step to a neighbour -/

/-- The neighbour above a rounded product. -/
roundoff mixed theorem nextUp_mul_mixedError :=
  fun (x y : Value) (hformat : format.isIEEE = true) => real (ExecFloat.Binary.nextUp (x * y))

/-- The step adds `2 u` and `2 η` to the error of the product, against the exact product. The
premise asks that the computed product be strictly below the largest finite value. -/
example (x y : Value) (hformat : format.isIEEE = true) (hx : finite x) (hy : finite y)
    (hrange : |real x * real y| ≤ Ω) (hbelow : real (x * y) < Ω) :
    (finite (ExecFloat.Binary.nextUp (x * y))) ∧
      MixedError (real (ExecFloat.Binary.nextUp (x * y))) (real x * real y)
        ((1 + 2 * u) * u + 2 * u) ((1 + 2 * u) * η + 2 * η) :=
  nextUp_mul_mixedError x y hformat ⟨hx, hy, hrange, hbelow⟩

/-- The absolute analysis adds one ulp at the computed product. -/
roundoff theorem nextUp_mul_error :=
  fun (x y : Value) (hformat : format.isIEEE = true) => real (ExecFloat.Binary.nextUp (x * y))

example (x y : Value) (hformat : format.isIEEE = true) :=
  show _ → |real (ExecFloat.Binary.nextUp (x * y)) - real x * real y| ≤
      0 + Model.halfUlpAt format (real x * real y) + Model.ulpAt format (real (x * y)) from
    nextUp_mul_error x y hformat

/-- The neighbour below a stored value: the premise is on the stored value itself. -/
roundoff mixed theorem nextDown_mixedError :=
  fun (x : Value) (hformat : format.isIEEE = true) => real (ExecFloat.Binary.nextDown x)

example (x : Value) (hformat : format.isIEEE = true) (hx : finite x) (habove : -Ω < real x) :
    (finite (ExecFloat.Binary.nextDown x)) ∧
      MixedError (real (ExecFloat.Binary.nextDown x)) (real x) (2 * u) (2 * η) :=
  nextDown_mixedError x hformat ⟨hx, habove⟩

/-- C's `nextafter`: the sum of the operands where one is a NaN, `y` where they compare equal,
and otherwise the neighbour of `x` toward `y`. -/
def nextafter (x y : Value) : Value :=
  if ExecFloat.Binary.isNaN x || ExecFloat.Binary.isNaN y then x + y
  else if x == y then y
  else if x < y then ExecFloat.Binary.nextUp x else ExecFloat.Binary.nextDown x

/-- The reference keeps the program's choices, and both neighbours have the reference `x`. -/
roundoff mixed theorem nextafter_mixedError :=
  fun (x y : Value) (hformat : format.isIEEE = true) => real (nextafter x y)

example (x y : Value) (hformat : format.isIEEE = true) :=
  show _ → _ ∧ MixedError _
    (if (ExecFloat.Binary.isNaN x || ExecFloat.Binary.isNaN y) = true then real x + real y
      else if (x == y) = true then real y else real x)
    (if (ExecFloat.Binary.isNaN x || ExecFloat.Binary.isNaN y) = true then u
      else if (x == y) = true then 0 else 2 * u)
    (if (ExecFloat.Binary.isNaN x || ExecFloat.Binary.isNaN y) = true then 0
      else if (x == y) = true then 0 else 2 * η) from
    nextafter_mixedError x y hformat

/-! ## Copying a sign -/

/-- A rounded product under the sign of `s`. -/
roundoff mixed theorem copySign_mul_mixedError :=
  fun (x y s : Value) (hformat : format.isIEEE = true) =>
    real (ExecFloat.Binary.copySign (x * y) s)

/-- The reference is the magnitude of the exact product under the sign bit of `s`, with the
error of the product alone. -/
example (x y s : Value) (hformat : format.isIEEE = true) :=
  show _ → _ ∧ MixedError (real (ExecFloat.Binary.copySign (x * y) s))
    (if ExecFloat.Binary.signBit s = true then -|real x * real y| else |real x * real y|) u η from
    copySign_mul_mixedError x y s hformat

/-- The absolute analysis reads it too. -/
roundoff theorem copySign_mul_error :=
  fun (x y s : Value) (hformat : format.isIEEE = true) =>
    real (ExecFloat.Binary.copySign (x * y) s)

/-- The two sign bits compared as Booleans: the value or its negation, for a finite value. -/
example (x y : Value) (hx : finite x) :
    real (ExecFloat.Binary.copySign x y) =
      if ExecFloat.Binary.signBit x == ExecFloat.Binary.signBit y then real x else -real x := by
  simpa using ExecFloat.Binary.toReal_copySign_eq_ite hx

/-- The neighbours of a finite configured value are those of its real value on the grid. -/
example (x : Value) (hformat : format.isIEEE = true) (hx : finite x)
    (hup : finite (ExecFloat.Binary.nextUp x)) (hdown : finite (ExecFloat.Binary.nextDown x)) :
    real (ExecFloat.Binary.nextUp x) =
        Flocq.succ (β := binaryRadix) (fexp := Model.fexpOf format) (real x) ∧
      real (ExecFloat.Binary.nextDown x) =
        Flocq.pred (β := binaryRadix) (fexp := Model.fexpOf format) (real x) :=
  ⟨ExecFloat.Binary.toReal_nextUp hx hup, ExecFloat.Binary.toReal_nextDown hx hdown⟩

/-! ## The descriptor model -/

/-- The same rules read the operations of the descriptor model. -/
roundoff mixed theorem model_nextUp_mixedError :=
  fun (x y : Model format) (hformat : format.isIEEE = true) =>
    Model.toReal (Model.nextUp (Model.mul x y))

example (x y : Model format) (hformat : format.isIEEE = true) :=
  show _ → MixedError (Model.toReal (Model.nextUp (Model.mul x y)))
    (Model.toReal x * Model.toReal y) (2 * u) _ from
    model_nextUp_mixedError x y hformat

roundoff mixed theorem model_copySign_mixedError :=
  fun (x y s : Model format) (hformat : format.isIEEE = true) =>
    Model.toReal (Model.copySign (Model.mul x y) s)

example (x y s : Model format) (hformat : format.isIEEE = true) :=
  show _ → MixedError (Model.toReal (Model.copySign (Model.mul x y) s))
    (if Model.signBit s = true then -|Model.toReal x * Model.toReal y|
      else |Model.toReal x * Model.toReal y|) 0 _ from
    model_copySign_mixedError x y s hformat

/-! ## An operand without a rule

A real `min`, `max` or absolute value whose operand has no rule is refused with the operand's
message, as a sum is, and not with one about the order of the reals.
-/

/--
error: roundoff: no numerical rule for f x; expose its arithmetic or supply an explicit bound in
the context
-/
#guard_msgs (whitespace := lax) in
roundoff mixed theorem clipped_mixedError :=
  fun (f : Value → Value) (x y : Value) (hformat : format.isIEEE = true) =>
    min (real (f x)) (real y)

/--
error: roundoff: no numerical rule for f x; expose its arithmetic or supply an explicit bound in
the context
-/
#guard_msgs (whitespace := lax) in
roundoff theorem floor_error :=
  fun (f : Value → Value) (x y : Value) (hformat : format.isIEEE = true) =>
    max (real y) (real (f x))

/--
error: roundoff: no numerical rule for f x; expose its arithmetic or supply an explicit bound in
the context
-/
#guard_msgs (whitespace := lax) in
roundoff mixed theorem magnitude_mixedError :=
  fun (f : Value → Value) (x : Value) (hformat : format.isIEEE = true) => |real (f x)|

/-- With operands the analysis reads, the real minimum has its rule. -/
roundoff mixed theorem min_mixedError :=
  fun (x y : Value) (hformat : format.isIEEE = true) => min (real (x * y)) (real y)

example (x y : Value) (hformat : format.isIEEE = true) :=
  show _ → MixedError (min (real (x * y)) (real y)) (min (real x * real y) (real y)) 0 _ from
    min_mixedError x y hformat

end FloatLibTests.Conformance.BinaryInterchange.RoundoffAdjacent
