/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Complex.Elementary.Roundoff
public import FloatLib.Floats.Formats.BinaryInterchange.Complex.Roundoff
public import FloatLib.Tactic.Roundoff

/-!
# Accuracy of the complex elementary functions and of programs that call them

The bounds of `Complex.Elementary.Accuracy` at named formats and on a concrete value, and the
bounds that `roundoff` derives through the rules of `Complex.Elementary.Roundoff` for programs
of the complex functions and the complex arithmetic.

* One rounding of each part of a complex number is within `u ‖w‖ + √2 η`, in every direction.
* A finite `exp`, `asin` or certified `pow` to nearest is within that bound of its exact
  result, and within the range the value holds in every direction.
* `exp (1 + i)` in binary32 is an instance of the premises.
* A part of a power with a certificate is the exact part rounded once whatever the other part
  is: `(-1) ^ i` with no level of enclosures has an exactly zero imaginary part with a
  certificate and a real part without one.
* `roundoff` bounds a part of the closed form of the derivative of each of the eighteen
  functions of one argument and of the power: `exp z`, `1 / z`, `1 / (1 + z)`, `rsqrt z / 2`,
  `-(rsqrt z / (2 z))`, `cos z`, `-sin z`, `1 + tan z * tan z`, `cosh z`, `sinh z`,
  `1 - tanh z * tanh z`, `rsqrt (1 - z z)`, `-rsqrt (1 - z z)`, `1 / (1 + z z)`,
  `rsqrt (1 + z z)`, `rsqrt (z - 1) * rsqrt (z + 1)`, `1 / (1 - z z)`, `w * pow z (w - 1)` and
  `pow z w * log z`. A reciprocal square root or a power of a computed argument is bounded
  through the real expression of its parts.

The instances are single values. The bounds they instantiate hold for every IEEE descriptor and
all finite arguments that meet the stated conditions.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.ComplexAccuracy

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics ExecComplex

/-! ## The bounds at named formats -/

/-- In binary32, rounding each part upward is within `2u ‖w‖ + 2 √2 η`: a directed rounding has
twice the unit roundoff and twice the underflow allowance of the format. -/
example (w : ℂ) :
    ‖roundedValue FloatFormat.binary32 w .up - w‖ ≤
      Model.unitRoundoffIn FloatFormat.binary32 .up * ‖w‖ +
        √2 * Model.underflowErrorIn FloatFormat.binary32 .up :=
  norm_roundedValue_sub_le _ w .up

/-- In binary64, a finite `exp` to nearest is within `u ‖exp z‖ + √2 η` of Mathlib's complex
exponential. -/
example (z : ExecComplex FloatFormat.binary64) (hz : isFinite z = true)
    (hfinite : isFinite (exp z) = true) :
    ‖toComplex (exp z) - Complex.exp (toComplex z)‖ ≤
      Model.unitRoundoffAt FloatFormat.binary64 * ‖Complex.exp (toComplex z)‖ +
        √2 * Model.underflowErrorAt FloatFormat.binary64 := by
  rw [exp_eq (by decide) hz] at hfinite ⊢
  simpa [expExact_value hz] using
    Exact.norm_toComplex_round_sub_le (by decide) (Or.inl rfl) (expExact z) hfinite

/-- In bfloat16, each part of a finite `asin` to nearest is within `u` times the exact part plus
`η`. -/
example (z : ExecComplex FloatFormat.bfloat16) (hz : isFinite z = true)
    (hfinite : isFinite (asin z) = true) :
    |(toComplex (asin z)).re - (asinExact z).value.re| ≤
        Model.unitRoundoffIn FloatFormat.bfloat16 .nearest * |(asinExact z).value.re| +
          Model.underflowErrorIn FloatFormat.bfloat16 .nearest ∧
      |(toComplex (asin z)).im - (asinExact z).value.im| ≤
        Model.unitRoundoffIn FloatFormat.bfloat16 .nearest * |(asinExact z).value.im| +
          Model.underflowErrorIn FloatFormat.bfloat16 .nearest := by
  rw [asin_eq (by decide) hz] at hfinite ⊢
  exact Exact.abs_toComplex_round_sub_le (by decide) (Or.inl rfl) (asinExact z) hfinite

/-- In binary32, a finite certified power to nearest of a base off the cut is within
`u ‖z ^ w‖ + √2 η` of Mathlib's complex power. -/
example (z w : ExecComplex FloatFormat.binary32) (hz : isFinite z = true)
    (hw : isFinite w = true) (hne : toComplex z ≠ 0) (hcut : (toComplex z).arg ≠ Real.pi)
    (hcertified : powCertified z w = true) (hfinite : isFinite (pow z w) = true) :
    ‖toComplex (pow z w) - toComplex z ^ toComplex w‖ ≤
      Model.unitRoundoffIn FloatFormat.binary32 .nearest * ‖toComplex z ^ toComplex w‖ +
        √2 * Model.underflowErrorIn FloatFormat.binary32 .nearest := by
  rw [pow_eq (by decide) hz hw hne .nearest _ hcertified] at hfinite ⊢
  rw [← powExact_value hz hw hcut]
  exact Exact.norm_toComplex_round_sub_le (by decide) (Or.inl rfl) (powExact z w) hfinite

/-- For a finite binary64 argument whose exact hyperbolic tangent has both parts within the
finite range, the result is finite and each part is the grid rounding of the exact part, in
every direction. -/
example (z : ExecComplex FloatFormat.binary64) (hz : isFinite z = true)
    (mode : Model.IEEERoundingMode)
    (hre : |(Complex.tanh (toComplex z)).re| ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64))
    (him : |(Complex.tanh (toComplex z)).im| ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    isFinite (tanh z mode) = true ∧
      toComplex (tanh z mode) =
        roundedValue FloatFormat.binary64 (Complex.tanh (toComplex z)) mode := by
  rw [tanh_eq (by decide) hz mode, ← tanhExact_value hz]
  exact Exact.round_finite_toComplex _ mode (tanhExact z)
    (by rwa [tanhExact_value hz]) (by rwa [tanhExact_value hz])

/-- A real within the range rounds to a finite value in every direction, in a format without an
infinity as well. -/
example (x : ℝ) (hx : |x| ≤ Model.toReal (Model.posMaxFinite FloatFormat.e4m3)) :
    Model.isFinite (Model.roundReal FloatFormat.e4m3 .towardZero x) = true :=
  (Model.roundReal_finite_roundAt .towardZero hx).1

/-! ## A concrete binary32 value -/

/-- `1 + i` in binary32. -/
def onePlusI : ExecComplex FloatFormat.binary32 :=
  ⟨Model.ofNatBits 0x3F800000, Model.ofNatBits 0x3F800000⟩

/-- The argument is finite. -/
theorem onePlusI_finite : isFinite onePlusI = true := by
  decide +kernel

/-- `exp (1 + i)` is finite: the kernel evaluates it. -/
theorem exp_onePlusI_finite : isFinite (exp onePlusI) = true := by
  decide +kernel

/-- `exp (1 + i)` in binary32 is within `u ‖exp (1 + i)‖ + √2 η` of the exact value. -/
example :
    ‖toComplex (exp onePlusI) - Complex.exp (toComplex onePlusI)‖ ≤
      Model.unitRoundoffIn FloatFormat.binary32 .nearest * ‖Complex.exp (toComplex onePlusI)‖ +
        √2 * Model.underflowErrorIn FloatFormat.binary32 .nearest := by
  have hfinite := exp_onePlusI_finite
  rw [exp_eq (by decide) onePlusI_finite] at hfinite ⊢
  rw [← expExact_value onePlusI_finite]
  exact Exact.norm_toComplex_round_sub_le (by decide) (Or.inl rfl) (expExact onePlusI) hfinite

/-! ## The parts of a power, each on its own -/

/-- In binary64 and every direction, a part of a power with a certificate is the exact part
rounded once, whatever the other part is, and the certificate of the power is the conjunction
of the two. -/
example (z w : ExecComplex FloatFormat.binary64) (hz : isFinite z = true)
    (hw : isFinite w = true) (hne : toComplex z ≠ 0) (mode : Model.IEEERoundingMode)
    (hre : (powCertifiedParts z w mode).1 = true) :
    (pow z w mode).re =
        Model.roundReal FloatFormat.binary64 mode (powExact z w).value.re (powExact z w).reZero ∧
      powCertified z w mode = ((powCertifiedParts z w mode).1 && (powCertifiedParts z w mode).2) :=
  ⟨(pow_parts_eq (by decide) hz hw hne mode).1 hre, powCertified_eq_and (by decide) hz hw hne mode⟩

/-- A zero exponent is certified at every base, a NaN included. -/
example (z w : ExecComplex FloatFormat.binary32) (hw : isFinite w = true)
    (hzero : toComplex w = 0) : powCertified z w = true :=
  powCertified_of_exponent_zero z hw hzero

/-- `-1` in binary32. -/
def minusOne : ExecComplex FloatFormat.binary32 := ⟨Model.ofNatBits 0xBF800000, Model.ofNatBits 0⟩

/-- `i` in binary32. -/
def imaginaryUnit : ExecComplex FloatFormat.binary32 :=
  ⟨Model.ofNatBits 0, Model.ofNatBits 0x3F800000⟩

/-- Both are finite. -/
theorem minusOne_finite : isFinite minusOne = true ∧ isFinite imaginaryUnit = true := by
  decide +kernel

/-- `-1` is not zero. -/
theorem minusOne_ne_zero : toComplex minusOne ≠ 0 := fun h =>
  absurd ((Model.isZero_eq_true_iff_toReal_eq_zero minusOne.re (by decide +kernel)).2
    (congrArg Complex.re h)) (by decide +kernel)

/-- `(-1) ^ i = exp (-π)` is real. With no level of enclosures to decide the real part, its
certificate is missing, and the imaginary part, an exact zero, keeps its own. -/
theorem minusOne_pow_i_parts :
    powCertifiedParts minusOne imaginaryUnit .nearest 0 = (false, true) := by
  decide +kernel

/-- So the imaginary part of that power is the exact part rounded once, and the real part is
the rounding of the midpoint of an enclosure of `exp (-π)`, or a NaN. -/
example :
    (pow minusOne imaginaryUnit .nearest 0).im =
        Model.roundReal FloatFormat.binary32 .nearest (powExact minusOne imaginaryUnit).value.im
          (powExact minusOne imaginaryUnit).imZero ∧
      RoundsMidpoint FloatFormat.binary32 .nearest (powExact minusOne imaginaryUnit).value.re
        (pow minusOne imaginaryUnit .nearest 0).re :=
  ⟨(pow_parts_eq (by decide) minusOne_finite.1 minusOne_finite.2 minusOne_ne_zero .nearest 0).2
      (by rw [minusOne_pow_i_parts]),
    (pow_parts_of_not_certified (by decide) minusOne_finite.1 minusOne_finite.2 minusOne_ne_zero
      .nearest 0).1 (by rw [minusOne_pow_i_parts])⟩

/-- With the default levels the same power is certified in both parts. -/
example : powCertifiedParts minusOne imaginaryUnit = (true, true) := by
  decide +kernel

/-! ## `roundoff` on the closed forms of the derivatives -/

/-- The complex number one. -/
def one (fmt : FloatFormat) : ExecComplex fmt := ⟨Model.ofRat fmt 1, Model.ofRat fmt 0⟩

/-- The complex number two. -/
def two (fmt : FloatFormat) : ExecComplex fmt := ⟨Model.ofRat fmt 2, Model.ofRat fmt 0⟩

/-- `exp z`, the derivative of `exp` and of `expm1`: one rounding of `exp a * cos b`. -/
roundoff theorem exp_re :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (exp z).re

example (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) :=
  show _ → |_ - Real.exp z.re.toReal * Real.cos z.im.toReal| ≤
    0 + Model.halfUlpAt fmt (Real.exp z.re.toReal * Real.cos z.im.toReal) + 0 from
    exp_re fmt hfmt z

/-- `1 / z`, the derivative of `log`. -/
roundoff theorem log_derivative :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (one fmt / z).im

/-- `1 / (1 + z)`, the derivative of `log1p`. -/
roundoff theorem log1p_derivative :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (one fmt / (one fmt + z)).re

/-- `rsqrt z / 2`, the derivative of `sqrt`. -/
roundoff theorem sqrt_derivative :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (rsqrt z / two fmt).re

/-- `-(rsqrt z / (2 z))`, the derivative of `rsqrt`. -/
roundoff theorem rsqrt_derivative :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (-(rsqrt z / (two fmt * z))).im

/-- `cos z`, the derivative of `sin`. -/
roundoff theorem sin_derivative :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (cos z).im

/-- `-sin z`, the derivative of `cos`. -/
roundoff theorem cos_derivative :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (-(sin z)).im

example (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) :=
  show _ → |_ - -(Real.cos z.re.toReal * Real.sinh z.im.toReal)| ≤ _ from
    cos_derivative fmt hfmt z

/-- `1 + tan z * tan z`, the derivative of `tan`. -/
roundoff theorem tan_derivative :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (one fmt + tan z * tan z).re

/-- `cosh z`, the derivative of `sinh`. -/
roundoff theorem sinh_derivative :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (cosh z).re

/-- `sinh z`, the derivative of `cosh`. -/
roundoff theorem cosh_derivative :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (sinh z).im

/-- `1 - tanh z * tanh z`, the derivative of `tanh`, in the mixed form. -/
roundoff mixed theorem tanh_derivative :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (one fmt - tanh z * tanh z).im

/-- `rsqrt (1 - z z)`, the derivative of `asin`: the reciprocal square root of a computed
argument, real part. -/
roundoff theorem asin_derivative_re :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (rsqrt (one fmt - z * z)).re

/-- The imaginary part of `rsqrt (1 - z z)`. -/
roundoff theorem asin_derivative_im :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (rsqrt (one fmt - z * z)).im

/-- `-rsqrt (1 - z z)`, the derivative of `acos`. -/
roundoff theorem acos_derivative :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (-(rsqrt (one fmt - z * z))).re

/-- `1 / (1 + z z)`, the derivative of `atan`. -/
roundoff theorem atan_derivative :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (one fmt / (one fmt + z * z)).re

/-- `rsqrt (1 + z z)`, the derivative of `asinh`. -/
roundoff theorem asinh_derivative :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (rsqrt (one fmt + z * z)).im

/-- `rsqrt (z - 1) * rsqrt (z + 1)`, the derivative of `acosh`. -/
roundoff theorem acosh_derivative :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (rsqrt (z - one fmt) * rsqrt (z + one fmt)).re

/-- `1 / (1 - z z)`, the derivative of `atanh`. -/
roundoff theorem atanh_derivative :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (one fmt / (one fmt - z * z)).im

/-- `w * pow z (w - 1)`, the derivative of the power in its base: the power of a computed
exponent, whose certificate is a condition of the bound. -/
roundoff theorem pow_base_derivative :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z w : ExecComplex fmt) =>
    Model.toReal (w * pow z (w - one fmt)).re

/-- `pow z w * log z`, the derivative of the power in its exponent. -/
roundoff theorem pow_exponent_derivative :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z w : ExecComplex fmt) =>
    Model.toReal (pow z w * log z).im

/-- The imaginary part of a logarithm in the mixed form: the principal argument has its own
mixed rule. -/
roundoff mixed theorem log_im_mixed :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (log z).im

/-- The logarithm of a computed product in the mixed form: the error of the product is
propagated through the principal argument. -/
roundoff mixed theorem log_of_product_mixed :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x y : ExecComplex fmt) =>
    Model.toReal (log (x * y)).im

/-- A function of a computed argument: the error of the product is propagated through the real
exponential and sine. -/
roundoff theorem exp_of_product :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x y : ExecComplex fmt) =>
    Model.toReal (exp (x * y)).im

/-- `expm1` and `sqrt` are read the same way. -/
roundoff theorem expm1_times_sqrt :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (expm1 z * sqrt z).re

-- The bounds, the rules and the generated theorems rest on the three standard axioms only.
run_cmd do
  for name in [``norm_roundedValue_sub_le, ``Exact.norm_toComplex_round_sub_le,
      ``Exact.abs_toComplex_round_sub_le, ``Exact.round_finite_toComplex,
      ``Model.roundReal_finite_roundAt, ``Model.toReal_roundReal_of_isFinite,
      ``toReal_exp_re, ``toReal_exp_im, ``isFinite_exp_re, ``isFinite_exp_im,
      ``toReal_expm1_re, ``toReal_expm1_im, ``isFinite_expm1_re, ``isFinite_expm1_im,
      ``toReal_tanh_re, ``toReal_tan_im, ``toReal_sin_re, ``toReal_cos_im, ``toReal_sinh_re,
      ``toReal_cosh_im, ``toReal_sqrt_re, ``toReal_rsqrt_im, ``toReal_log_im, ``isFinite_log_re,
      ``toReal_pow_re, ``toReal_pow_im, ``isFinite_pow_re, ``isFinite_pow_im, ``arg_error,
      ``mixedError_arg, ``log_im_mixed, ``log_of_product_mixed,
      ``powExact_value, ``pow_parts_eq, ``pow_parts_of_not_certified, ``powCertified_eq_and,
      ``powCertified_of_exponent_zero, ``minusOne_pow_i_parts,
      ``exp_onePlusI_finite, ``exp_re, ``log_derivative, ``log1p_derivative,
      ``sqrt_derivative, ``rsqrt_derivative, ``sin_derivative, ``cos_derivative,
      ``tan_derivative, ``sinh_derivative, ``cosh_derivative, ``tanh_derivative,
      ``asin_derivative_re, ``asin_derivative_im, ``acos_derivative, ``atan_derivative,
      ``asinh_derivative, ``acosh_derivative, ``atanh_derivative, ``pow_base_derivative,
      ``pow_exponent_derivative, ``exp_of_product, ``expm1_times_sqrt] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.ComplexAccuracy
