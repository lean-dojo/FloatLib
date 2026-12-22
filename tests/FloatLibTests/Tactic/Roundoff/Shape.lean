/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Configured
public import FloatLib.Tactic.Roundoff

/-!
# The shape of a generated bound

`#roundoff_shape` reads a generated mixed bound and says whether it is relative: whether its
absolute part is zero once the underflow allowance is. The two schedules of the target gradient of
cross-entropy are the motivating pair. `1 / (1 + s) - 1` keeps the absolute term
`(2 u + …) * |1 / (1 + s)|`, which does not shrink with the gradient, and the computed gradient is
exactly zero once `s` is below the unit roundoff. `-(s / (1 + s))` is relative. A dot product is
relative when its factors are nonnegative and not otherwise, a softmax weight is relative, and a
log-sum-exp is not, since the logarithm of a sum near one is small. A product, a fused
multiply-add and a dot product in another rounding attribute are relative too: the underflow
allowance of their attribute is read as zero like that of the default one. So is a model product
whose bound, without the model rules, is its half ulp or a multiple of the magnitude of the
reference. A product or a quotient scales only by a factor that reads no input value:
`|r| * (1 / |r|)` and `|r| / |y|` do not scale, and a numeral factor does.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.RoundoffShape

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

variable {format : FloatFormat} {plan : Configured.StoragePlan format} {code : Type}
  [ExecFloat.ModelCodec plan (Model format) code]
  [ExecFloat.Backend.PolicyFor (Configured.Family format code plan)]

local notation "Value" => ExecFloat (Configured.Family format code plan)

/-- The target gradient of cross-entropy as `1 / (1 + s) - 1`. -/
roundoff mixed theorem gradient_subtracted :=
  fun (s : Value) (_hformat : format.isIEEE = true) (_hs : ExecFloat.Binary.isFinite s = true)
    (_hpos : 0 < ExecFloat.Binary.toReal s) =>
    ExecFloat.Binary.toReal (1 / (1 + s) - 1)

/-- The same gradient as `-(s / (1 + s))`. -/
roundoff mixed theorem gradient_divided :=
  fun (s : Value) (_hformat : format.isIEEE = true) (_hs : ExecFloat.Binary.isFinite s = true)
    (_hpos : 0 < ExecFloat.Binary.toReal s) =>
    ExecFloat.Binary.toReal (-(s / (1 + s)))

/--
info: `gradient_subtracted`: not relative. Without the underflow allowance its absolute part keeps a term that does not scale with the exact result:
  (1 + Model.unitRoundoffAt format) *
    (((1 + Model.unitRoundoffAt format) * (Model.unitRoundoffAt format / (1 - Model.unitRoundoffAt format)) +
        Model.unitRoundoffAt format) *
      |1 / (1 + ExecFloat.Binary.toReal s)|)
-/
#guard_msgs (info, whitespace := lax) in
#roundoff_shape gradient_subtracted

/--
info: `gradient_divided`: relative. Without the underflow allowance its absolute part is zero, so the bound scales with the exact result.
-/
#guard_msgs (info, whitespace := lax) in
#roundoff_shape gradient_divided

/-- A dot product of factors of any sign. -/
roundoff mixed theorem dot_signed :=
  fun {n : Nat} (x y : Fin n → Value) (hformat : format.isIEEE = true) =>
    ExecFloat.Binary.toReal (Fin.foldl n (fun s j => s + x j * y j) (0 : Value))

/-- A dot product of nonnegative factors. -/
roundoff mixed theorem dot_nonneg :=
  fun {n : Nat} (x y : Fin n → Value) (hformat : format.isIEEE = true)
    (hx : ∀ j, 0 ≤ ExecFloat.Binary.toReal (x j)) (hy : ∀ j, 0 ≤ ExecFloat.Binary.toReal (y j)) =>
    ExecFloat.Binary.toReal (Fin.foldl n (fun s j => s + x j * y j) (0 : Value))

/--
info: `dot_signed`: not relative. Without the underflow allowance its absolute part keeps a term that does not scale with the exact result:
  List.foldAbsolute (fun s j => s + x j * y j)
    (fun reference value => reference + ExecFloat.Binary.toReal (x value) * ExecFloat.Binary.toReal (y value))
    (fun accumulator reference relative absolute value => Model.unitRoundoffAt format)
    (fun accumulator reference relative absolute value =>
      (1 + Model.unitRoundoffAt format) *
        (relative * |reference| + absolute +
          Model.unitRoundoffAt format * |ExecFloat.Binary.toReal (x value) * ExecFloat.Binary.toReal (y value)|))
    0 0 0 0 (List.finRange n)
-/
#guard_msgs (info, whitespace := lax) in
#roundoff_shape dot_signed

/--
info: `dot_nonneg`: relative. Without the underflow allowance its absolute part is zero, so the bound scales with the exact result.
-/
#guard_msgs (info, whitespace := lax) in
#roundoff_shape dot_nonneg

/-- The sum of the correctly rounded exponentials of a function on `Fin n`. -/
def expSum {n : Nat} (x : Fin n → Value) : Value :=
  Fin.foldl n (fun s i => s + ExecFloat.Binary.CorrectlyRounded.exp (x i)) 0

/-- A softmax weight: a quotient of positive values. -/
roundoff mixed theorem softmax_weight :=
  fun {n : Nat} (x : Fin (n + 1) → Value) (hformat : format.isIEEE = true) =>
    ExecFloat.Binary.toReal (ExecFloat.Binary.CorrectlyRounded.exp (x 0) / expSum x)

/--
info: `softmax_weight`: relative. Without the underflow allowance its absolute part is zero, so the bound scales with the exact result.
-/
#guard_msgs (info, whitespace := lax) in
#roundoff_shape softmax_weight

/-- A product rounded away from zero, whose bound has the underflow allowance of its attribute. -/
roundoff mixed theorem awayProduct_mixedError :=
  fun (x y : Value) (hformat : format.isIEEE = true) =>
    ExecFloat.Binary.toReal (ExecFloat.Binary.mul x y (mode := .nearestAway))

/--
info: `awayProduct_mixedError`: relative. Without the underflow allowance its absolute part is zero, so the bound scales with the exact result.
-/
#guard_msgs (info, whitespace := lax) in
#roundoff_shape awayProduct_mixedError

/-- A fused multiply-add rounded downward. -/
roundoff mixed theorem lowerFused_mixedError :=
  fun (x y z : Value) (hformat : format.isIEEE = true) =>
    ExecFloat.Binary.toReal (ExecFloat.Binary.fma x y z (mode := .down))

/--
info: `lowerFused_mixedError`: relative. Without the underflow allowance its absolute part is zero, so the bound scales with the exact result.
-/
#guard_msgs (info, whitespace := lax) in
#roundoff_shape lowerFused_mixedError

/-- A dot product of nonnegative factors rounded upward. -/
roundoff mixed theorem upperDot_mixedError :=
  fun {n : Nat} (x y : Fin n → Value) (hformat : format.isIEEE = true)
    (hx : ∀ j, 0 ≤ ExecFloat.Binary.toReal (x j)) (hy : ∀ j, 0 ≤ ExecFloat.Binary.toReal (y j)) =>
    ExecFloat.Binary.toReal (Fin.foldl n (fun s j =>
      ExecFloat.Binary.add s (ExecFloat.Binary.mul (x j) (y j) (mode := .up)) (mode := .up))
      (0 : Value))

/--
info: `upperDot_mixedError`: relative. Without the underflow allowance its absolute part is zero, so the bound scales with the exact result.
-/
#guard_msgs (info, whitespace := lax) in
#roundoff_shape upperDot_mixedError

/-- A model product without the model rules of `Analysis.MixedError.Rounding`: its mixed bound
is its half ulp, which scales with the reference. -/
roundoff mixed theorem modelProduct_mixedError :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x y : Model fmt) =>
    Model.toReal (Model.mul x y)

/--
info: `modelProduct_mixedError`: relative. Without the underflow allowance its absolute part is a multiple of the magnitude of the reference or of its half ulp, so the bound scales with the exact result:
  Model.halfUlpAt fmt (x.toReal * y.toReal)
-/
#guard_msgs (info, whitespace := lax) in
#roundoff_shape modelProduct_mixedError

/-- The same product rounded downward: its absolute part is the unit roundoff of the attribute
times the magnitude of the reference. -/
roundoff mixed theorem modelLowerProduct_mixedError :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x y : Model fmt) =>
    Model.toReal (Model.mul x y (mode := .down))

/--
info: `modelLowerProduct_mixedError`: relative. Without the underflow allowance its absolute part is a multiple of the magnitude of the reference or of its half ulp, so the bound scales with the exact result:
  Model.unitRoundoffIn fmt Model.IEEERoundingMode.down * |x.toReal * y.toReal|
-/
#guard_msgs (info, whitespace := lax) in
#roundoff_shape modelLowerProduct_mixedError

/-- An absolute part `|r| * (1 / |r|)`, which is one at every `r ≠ 0`: its factor reads `r`, so
it does not scale with the reference. -/
theorem unitPart_mixedError (r : ℝ) : MixedError r r 0 (|r| * (1 / |r|)) :=
  ⟨le_rfl, by positivity, by rw [sub_self, abs_zero]; positivity⟩

/--
info: `unitPart_mixedError`: not relative. Without the underflow allowance its absolute part keeps a term that does not scale with the exact result:
  |r| * (1 / |r|)
-/
#guard_msgs (info, whitespace := lax) in
#roundoff_shape unitPart_mixedError

/-- An absolute part `|r| / |y|`, a quotient by a factor that reads another input. -/
theorem ratioPart_mixedError (r y : ℝ) : MixedError r r 0 (|r| / |y|) :=
  ⟨le_rfl, by positivity, by rw [sub_self, abs_zero]; positivity⟩

/--
info: `ratioPart_mixedError`: not relative. Without the underflow allowance its absolute part keeps a term that does not scale with the exact result:
  |r| / |y|
-/
#guard_msgs (info, whitespace := lax) in
#roundoff_shape ratioPart_mixedError

/-- An absolute part `(1 + 2 ^ -24) * |r| / 3`, whose factors are numerals: it scales. -/
theorem numeralPart_mixedError (r : ℝ) : MixedError r r 0 ((1 + 1 / 2 ^ 24) * |r| / 3) :=
  ⟨le_rfl, by positivity, by rw [sub_self, abs_zero]; positivity⟩

/--
info: `numeralPart_mixedError`: relative. Without the underflow allowance its absolute part is a multiple of the magnitude of the reference or of its half ulp, so the bound scales with the exact result:
  (1 + 1 / 2 ^ 24) * |r| / 3
-/
#guard_msgs (info, whitespace := lax) in
#roundoff_shape numeralPart_mixedError

open Lean Elab Command in
-- The shape is also a value that a harness can read.
run_cmd do
  let shape (name : Name) : CommandElabM Bool := do
    let info ← getConstInfo name
    return (← liftTermElabM <| Roundoff.boundShape info.type) matches .relative
  unless (← shape ``gradient_divided) && !(← shape ``gradient_subtracted) &&
      (← shape ``dot_nonneg) && !(← shape ``dot_signed) && (← shape ``softmax_weight) &&
      (← shape ``awayProduct_mixedError) do
    throwError "unexpected shape of a generated bound"
  let scaled (name : Name) : CommandElabM Bool := do
    let info ← getConstInfo name
    return (← liftTermElabM <| Roundoff.boundShape info.type) matches .scaled _
  unless (← scaled ``modelProduct_mixedError) && !(← scaled ``gradient_subtracted) &&
      !(← scaled ``unitPart_mixedError) && !(← scaled ``ratioPart_mixedError) &&
      (← scaled ``numeralPart_mixedError) do
    throwError "unexpected shape of a model bound that scales with its reference"

end FloatLibTests.Conformance.BinaryInterchange.RoundoffShape
