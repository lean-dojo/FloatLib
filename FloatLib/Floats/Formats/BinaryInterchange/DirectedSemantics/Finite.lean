/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Runtime
public import FloatLib.Floats.Formats.BinaryInterchange.Model.ERealSemantics

import FloatLib.Floats.ExecFloat.Backends.Compiled.Dispatch.Sqrt.Proof
import FloatLib.Floats.Formats.BinaryInterchange.Operations.TotalOrder.Encoding
import FloatLib.Floats.Formats.BinaryInterchange.Operations.Compare.Classification

/-!
# Finite-operand helpers for directed arithmetic

This module collects the classification facts about finite operands that the format-generic
directed arithmetic proofs use.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

/-- Unary NaN selection is inactive for a finite operand. -/
theorem chooseNaN1_none_of_isFinite
    {fmt : FloatFormat} (x : Model fmt) (hx : isFinite x = true) :
    chooseNaN1 x = none := by
  simp [chooseNaN1, isNaN_eq_false_of_isFinite_eq_true x hx]

/-- NaN selection is inactive when both operands are finite. -/
theorem chooseNaN2_none_of_isFinite
    {fmt : FloatFormat} (x y : Model fmt)
    (hx : isFinite x = true) (hy : isFinite y = true) :
    chooseNaN2 x y = none :=
  chooseNaN2_none_of_not_isNaN x y
    (isNaN_eq_false_of_isFinite_eq_true x hx)
    (isNaN_eq_false_of_isFinite_eq_true y hy)

/-- Ternary NaN selection is inactive when all three operands are finite. -/
theorem chooseNaN3_none_of_isFinite
    {fmt : FloatFormat} (x y z : Model fmt) (hx : isFinite x = true)
    (hy : isFinite y = true) (hz : isFinite z = true) : chooseNaN3 x y z = none :=
  (chooseNaN3_eq_none_iff x y z).2
    ⟨isNaN_eq_false_of_isFinite_eq_true x hx, isNaN_eq_false_of_isFinite_eq_true y hy,
      isNaN_eq_false_of_isFinite_eq_true z hz⟩

/-! ## Exact intermediates of finite operands -/

/-- The exact dyadic sum of two finite values denotes their real sum. -/
theorem toReal_addDyadic_of_toDyadic?_some
    {fmt : FloatFormat} {x y : Model fmt} {dx dy : Numerics.Dyadic}
    (hdx : toDyadic? x = some dx) (hdy : toDyadic? y = some dy) :
    (addDyadic dx dy).toReal = toReal x + toReal y := by
  rw [Dyadic.toReal_addDyadic]
  simp [toReal_eq, hdx, hdy]

/-- The exact dyadic product of two finite values denotes their real product. -/
theorem toReal_mulDyadic_of_toDyadic?_some
    {fmt : FloatFormat} {x y : Model fmt} {dx dy : Numerics.Dyadic}
    (hdx : toDyadic? x = some dx) (hdy : toDyadic? y = some dy) :
    ({ negative := Bool.xor dx.negative dy.negative
       significand := dx.significand * dy.significand
       exponent := dx.exponent + dy.exponent } : Numerics.Dyadic).toReal =
      toReal x * toReal y := by
  rw [Dyadic.toReal_mul]
  simp [toReal_eq, hdx, hdy]

/-! ## Signed zero of an exactly cancelling sum -/

/-- The signed zero chosen for an exact zero sum denotes zero. -/
@[simp] theorem toReal_zeroForExactSum
    (fmt : FloatFormat) (mode : IEEERoundingMode) (leftSign rightSign : Bool) :
    toReal (zeroForExactSum fmt mode leftSign rightSign) = 0 := by
  cases mode <;> simp [zeroForExactSum]

/-- The signed zero chosen for an exact zero sum is not a NaN. -/
@[simp] theorem isNaN_zeroForExactSum_eq_false
    (fmt : FloatFormat) (mode : IEEERoundingMode) (leftSign rightSign : Bool) :
    isNaN (zeroForExactSum fmt mode leftSign rightSign) = false := by
  cases mode <;> simp [zeroForExactSum]

/-- The signed zero chosen for an exact zero sum denotes zero in the extended reals. -/
@[simp] theorem toEReal_zeroForExactSum
    (fmt : FloatFormat) (mode : IEEERoundingMode) (leftSign rightSign : Bool) :
    toEReal (zeroForExactSum fmt mode leftSign rightSign) = 0 := by
  cases mode <;> simp [zeroForExactSum]

/-! ## Directed operations on finite operands

In modes other than nearest-even, finite addition, multiplication and fused multiply-add reduce to
rounding an exact dyadic intermediate, and finite division by a nonzero divisor rounds an exact
scaled rational.
Exact cancellation has its own signed-zero rule. Square root works differently: a directed mode
rounds the appropriate endpoint of a dyadic bracket around the exact root, and both nearest modes
use the nearest-even `sqrt`. These characterisations are shared by the enclosure, non-NaN and
finite-format proofs.
-/

/--
For finite operands, a directed addition is the directed rounding of the exact dyadic sum, or the
rounding direction's signed zero when the exact sum is zero.
-/
theorem add_eq_of_toDyadic?_some
    {fmt : FloatFormat} (mode : IEEERoundingMode) (hmode : mode ≠ .nearest)
    {x y : Model fmt} {dx dy : Numerics.Dyadic}
    (hdx : toDyadic? x = some dx) (hdy : toDyadic? y = some dy) :
    add x y (mode := mode) =
      if (addDyadic dx dy).significand = 0 then
        zeroForExactSum fmt mode dx.negative dy.negative
      else
        Internal.Directed.roundDyadic fmt mode (addDyadic dx dy) := by
  have hx := isFinite_eq_true_of_toDyadic?_some hdx
  have hy := isFinite_eq_true_of_toDyadic?_some hdy
  have hchoose := chooseNaN2_none_of_isFinite x y hx hy
  have hxInf := isInfinite_eq_false_of_isFinite_eq_true x hx
  have hyInf := isInfinite_eq_false_of_isFinite_eq_true y hy
  cases mode <;> first
    | exact absurd rfl hmode
    | simp [add, Internal.Directed.add, hchoose, hxInf, hyInf, hdx, hdy]

/-- For finite operands, a directed multiplication rounds the exact dyadic product. -/
theorem mul_eq_of_toDyadic?_some
    {fmt : FloatFormat} (mode : IEEERoundingMode) (hmode : mode ≠ .nearest)
    {x y : Model fmt} {dx dy : Numerics.Dyadic}
    (hdx : toDyadic? x = some dx) (hdy : toDyadic? y = some dy) :
    mul x y (mode := mode) =
      Internal.Directed.roundDyadic fmt mode
        { negative := Bool.xor dx.negative dy.negative
          significand := dx.significand * dy.significand
          exponent := dx.exponent + dy.exponent } := by
  have hx := isFinite_eq_true_of_toDyadic?_some hdx
  have hy := isFinite_eq_true_of_toDyadic?_some hdy
  have hchoose := chooseNaN2_none_of_isFinite x y hx hy
  have hxInf := isInfinite_eq_false_of_isFinite_eq_true x hx
  have hyInf := isInfinite_eq_false_of_isFinite_eq_true y hy
  cases mode <;> first
    | exact absurd rfl hmode
    | simp [mul, Internal.Directed.mul, hchoose, hxInf, hyInf, hdx, hdy]

/--
For a finite dividend and a finite nonzero divisor, a directed division rounds the exact scaled
rational quotient.
-/
theorem div_eq_of_toDyadic?_some
    {fmt : FloatFormat} (mode : IEEERoundingMode) (hmode : mode ≠ .nearest)
    {x y : Model fmt} {dx dy : Numerics.Dyadic}
    (hdx : toDyadic? x = some dx) (hdy : toDyadic? y = some dy)
    (hy0 : isZero y = false) :
    div x y (mode := mode) =
      Internal.Directed.roundRatScaled fmt mode (Bool.xor dx.negative dy.negative)
        dx.significand dy.significand (dx.exponent - dy.exponent) := by
  have hx := isFinite_eq_true_of_toDyadic?_some hdx
  have hy := isFinite_eq_true_of_toDyadic?_some hdy
  have hchoose := chooseNaN2_none_of_isFinite x y hx hy
  have hxInf := isInfinite_eq_false_of_isFinite_eq_true x hx
  have hyInf := isInfinite_eq_false_of_isFinite_eq_true y hy
  have hdyMant := significand_ne_zero_of_toDyadic?_some_of_isZero_eq_false hdy hy0
  by_cases hdxMant : dx.significand = 0
  · cases mode <;> first
      | exact absurd rfl hmode
      | simp [div, Internal.Directed.div, hchoose, hxInf, hyInf, hy0, hdx, hdy, hdxMant, hdyMant,
          Internal.Directed.roundRatScaled, roundRatMagnitudeDirectedScaled,
            roundRatNearestAwayScaled,
          rationalIsGridTieScaled, roundRatScaled_num_zero fmt _ _ _ hdyMant]
  · cases mode <;> first
      | exact absurd rfl hmode
      | simp [div, Internal.Directed.div, hchoose, hxInf, hyInf, hy0, hdx, hdy, hdxMant]

/--
For finite operands, a directed fused multiply-add is the directed rounding of the exact dyadic
`x * y + z`, or the rounding direction's signed zero when that exact value is zero. The product
is not rounded.
-/
theorem fma_eq_of_toDyadic?_some
    {fmt : FloatFormat} (mode : IEEERoundingMode) (hmode : mode ≠ .nearest)
    {x y z : Model fmt} {dx dy dz : Numerics.Dyadic}
    (hdx : toDyadic? x = some dx) (hdy : toDyadic? y = some dy) (hdz : toDyadic? z = some dz) :
    fma x y z (mode := mode) =
      if (addDyadic ⟨Bool.xor dx.negative dy.negative, dx.significand * dy.significand,
          dx.exponent + dy.exponent⟩ dz).significand = 0 then
        zeroForExactSum fmt mode (Bool.xor dx.negative dy.negative) dz.negative
      else
        Internal.Directed.roundDyadic fmt mode
          (addDyadic ⟨Bool.xor dx.negative dy.negative, dx.significand * dy.significand,
            dx.exponent + dy.exponent⟩ dz) := by
  have hx := isFinite_eq_true_of_toDyadic?_some hdx
  have hy := isFinite_eq_true_of_toDyadic?_some hdy
  have hz := isFinite_eq_true_of_toDyadic?_some hdz
  have hchoose := chooseNaN3_none_of_isFinite x y z hx hy hz
  have hxInf := isInfinite_eq_false_of_isFinite_eq_true x hx
  have hyInf := isInfinite_eq_false_of_isFinite_eq_true y hy
  have hzInf := isInfinite_eq_false_of_isFinite_eq_true z hz
  cases mode <;> first
    | exact absurd rfl hmode
    | simp [fma, Internal.Directed.fma, hchoose, hxInf, hyInf, hzInf, hdx, hdy, hdz]

/--
Square root fixes a finite zero of either sign in every rounding direction, for every descriptor.
-/
theorem sqrt_of_isZero {fmt : FloatFormat} {mode : IEEERoundingMode} {x : Model fmt}
    (hzero : isZero x = true) :
    sqrt x (mode := mode) = x := by
  have hfinite := isFinite_eq_true_of_isZero_eq_true x hzero
  have hchoose := chooseNaN1_none_of_isFinite x hfinite
  have hinf := isInfinite_eq_false_of_isFinite_eq_true x hfinite
  cases mode
  case nearest | nearestAway =>
    change Internal.Nearest.sqrt x = x
    rw [show Internal.Nearest.sqrt x = Spec.sqrt x from SqrtBackend.dispatch_eq_spec x]
    simp [Spec.sqrt, hchoose, hinf, hzero]
  all_goals simp [sqrt, Internal.Directed.sqrt, hchoose, hinf, hzero]

/-- For a finite input with clear sign and dyadic value `d`, downward square root rounds the
lower bracket endpoint down; upward square root rounds the upper endpoint up. -/
theorem sqrt_down_up_eq_of_toDyadic?_some {fmt : FloatFormat} {x : Model fmt} {d : Numerics.Dyadic}
    (hd : toDyadic? x = some d) (hsign : signBit x = false) :
    sqrt x (mode := .down) = roundDyadicDown fmt (sqrtDyadicBracket fmt d).lower ∧
      sqrt x (mode := .up) = roundDyadicUp fmt (sqrtDyadicBracket fmt d).upper := by
  have hfinite := isFinite_eq_true_of_toDyadic?_some hd
  cases hzero : isZero x
  · simp [sqrt, Internal.Directed.sqrt, chooseNaN1_none_of_isFinite x hfinite,
      isInfinite_eq_false_of_isFinite_eq_true x hfinite, hzero, hsign, hd]
  · have hdZero := toDyadic?_eq_zero_of_isZero_eq_true x hzero
    rw [hd, hsign] at hdZero
    obtain rfl := Option.some.inj hdZero
    rw [sqrt_of_isZero hzero, sqrt_of_isZero hzero]
    constructor <;> apply eq_of_toDyadic?_eq_some hd <;>
      simp [sqrtDyadicBracket, roundDyadicDown, roundDyadicUp]

/--
On a finite operand with a clear sign bit, downward square root rounds the lower bracket downward.
Positive zero gives positive zero on both sides.
-/
theorem sqrt_down_eq_roundDyadicDown_of_toDyadic?_some
    {fmt : FloatFormat} {x : Model fmt} {d : Numerics.Dyadic}
    (hd : toDyadic? x = some d) (hsign : signBit x = false) :
    sqrt x (mode := .down) = roundDyadicDown fmt (sqrtDyadicBracket fmt d).lower :=
  (sqrt_down_up_eq_of_toDyadic?_some hd hsign).1

/--
On a finite operand with a clear sign bit, upward square root rounds the upper bracket upward.
Positive zero gives positive zero on both sides.
-/
theorem sqrt_up_eq_roundDyadicUp_of_toDyadic?_some
    {fmt : FloatFormat} {x : Model fmt} {d : Numerics.Dyadic}
    (hd : toDyadic? x = some d) (hsign : signBit x = false) :
    sqrt x (mode := .up) = roundDyadicUp fmt (sqrtDyadicBracket fmt d).upper :=
  (sqrt_down_up_eq_of_toDyadic?_some hd hsign).2

end Model
end FloatLib.Floats.Formats.BinaryInterchange
