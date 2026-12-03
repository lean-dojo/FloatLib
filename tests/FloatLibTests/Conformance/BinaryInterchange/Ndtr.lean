/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Ndtr
public import FloatLib.Tactic.Roundoff

/-!
# The normal distribution function at named formats

`Model.ndtr` rounds `Numerics.ndtr x`, Mathlib's distribution function of the standard normal
distribution, once where the result is certified, for every IEEE descriptor and every finite
argument. Its enclosures are a composition: the series `₁F₁ (1 / 2; 3 / 2; -x² / 2)` of the
series family, times `x` and a constant, which is `erf (x / √2)`.

* The real function with its series, and the theorems in binary32 and binary64.
* Values in binary32 with their certificates: at `±1` and `1 / 2`, in the lower tail at `-5`,
  `-10`, `-14` (a subnormal result) and `-15` (below the least positive number), deep in the
  tail of binary64 down to the subnormal `ndtr (-38)`, far in the tails up to the largest
  finite numbers, at `10`, where the result rounds to one, in three directions at `-1`, and in
  binary64.
* The special values, and the bounds that `roundoff` derives.

The kernel evaluates the function at the listed words. A listed certificate makes the word the
real result rounded once, by `ndtr_eq_roundReal`.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.Ndtr

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics Model

/-- A binary32 word. -/
def single (bits : Nat) : Model FloatFormat.binary32 := Model.ofNatBits bits

/-- A binary64 word. -/
def double (bits : Nat) : Model FloatFormat.binary64 := Model.ofNatBits bits

/-! ## The real function -/

/-- The normal distribution function is Mathlib's `ProbabilityTheory.cdf` of the standard
normal distribution, by definition, and it is `(1 + erf (x / √2)) / 2`. -/
example (x : ℝ) :
    FloatLib.Numerics.ndtr x =
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x ∧
      FloatLib.Numerics.ndtr x = (1 + FloatLib.Numerics.erf (x / √2)) / 2 :=
  ⟨rfl, ndtr_eq_erf x⟩

/-- The error function is `2 / √π * y * ₁F₁ (1 / 2; 3 / 2; -y²)` at a real `y` with a rational
square `z`, and the terms of that series are `w ^ k / (k ! (2 k + 1))`. -/
example (y : ℝ) (z w : ℚ) (hz : y ^ 2 = (z : ℝ)) (k : ℕ) :
    FloatLib.Numerics.erf y =
        2 / √Real.pi * (y * FloatLib.Numerics.hypergeometric [1 / 2] [3 / 2] ((-z : ℚ) : ℝ)) ∧
      ∏ j ∈ Finset.range k, hypergeometricRatio [1 / 2] [3 / 2] w j =
        w ^ k / ((k.factorial : ℚ) * (2 * (k : ℚ) + 1)) :=
  ⟨erf_eq_hypergeometric hz, prod_hypergeometricRatio_half w k⟩

/-- `ndtr 0 = 1 / 2`, `ndtr (-x) = 1 - ndtr x`, and the function strictly increases between `0`
and `1`, continuously. In the lower tail it is at most `exp (-x² / 2) / 2`. -/
example (x y : ℝ) (hxy : x < y) (hy : y ≤ -√2) :
    FloatLib.Numerics.ndtr 0 = 1 / 2 ∧
      FloatLib.Numerics.ndtr (-x) = 1 - FloatLib.Numerics.ndtr x ∧
      0 < FloatLib.Numerics.ndtr x ∧ FloatLib.Numerics.ndtr x < FloatLib.Numerics.ndtr y ∧
      FloatLib.Numerics.ndtr y < 1 ∧ Continuous FloatLib.Numerics.ndtr ∧
      FloatLib.Numerics.ndtr y ≤ Real.exp (-y ^ 2 / 2) / 2 :=
  ⟨ndtr_zero, FloatLib.Numerics.ndtr_neg x, ndtr_pos x, strictMono_ndtr hxy, ndtr_lt_one y,
    continuous_ndtr, ndtr_le_exp hy⟩

/-! ## The theorems at named formats -/

/-- In binary64 and in every direction, a certified `ndtr` of a finite argument is
`Numerics.ndtr q` rounded once, and it meets the contract of one rounding. -/
example (x : Model FloatFormat.binary64) (q : ℚ) (hq : toRat? x = some q)
    (mode : IEEERoundingMode) (hcertified : ndtrCertified x mode = true) :
    ndtr x mode = roundReal FloatFormat.binary64 mode (FloatLib.Numerics.ndtr q) ∧
      RoundsTo FloatFormat.binary64 mode (FloatLib.Numerics.ndtr q) false (ndtr x mode) :=
  ⟨ndtr_eq_roundReal (by decide) hq mode hcertified,
    ndtr_roundsTo (by decide) hq mode hcertified⟩

/-- In binary32 and in every direction, `ndtr` of a finite argument is finite and within
`u |v| + 2 η` of `v = ndtr x`, certified or not. -/
example (x : Model FloatFormat.binary32) (hx : isFinite x = true) (mode : IEEERoundingMode) :
    isFinite (ndtr x mode) = true ∧
      MixedError (toReal (ndtr x mode)) (FloatLib.Numerics.ndtr (toReal x))
        (unitRoundoffIn FloatFormat.binary32 mode)
        (2 * underflowErrorIn FloatFormat.binary32 mode) :=
  ndtr_finite_rounding (by decide) hx mode

/-- The enclosures behind the function converge to `Numerics.ndtr q` at every rational, and they
stay within `[0, 1]`. -/
example (q : ℚ) (n : ℕ) :
    RationalInterval.Converges (Enclosure.ndtr q) (FloatLib.Numerics.ndtr q) ∧
      0 ≤ (Enclosure.ndtr q n).lo ∧ (Enclosure.ndtr q n).hi ≤ 1 :=
  ⟨Enclosure.converges_ndtr q, Enclosure.ndtr_bounds q n⟩

/-! ## Values -/

/-- `ndtr 1 = 0.84134477`, `ndtr (-1) = 0.15865526` and `ndtr (1 / 2) = 0.69146246`, each
certified. -/
example :
    ndtrChecked (single 0x3F800000) = (single 0x3F57625F, true) ∧
      ndtrChecked (single 0xBF800000) = (single 0x3E227686, true) ∧
      ndtrChecked (single 0x3F000000) = (single 0x3F3103AF, true) := by
  decide +kernel

/-- The lower tail: `ndtr (-5) = 2.8665157e-7` and `ndtr (-10) = 7.6198530e-24`. At `-14` the
result is the subnormal number `6 * 2 ^ -149`, and at `-15` it is below half the least positive
number and rounds to zero. All four are certified. -/
example :
    ndtrChecked (single 0xC0A00000) = (single 0x3499E518, true) ∧
      ndtrChecked (single 0xC1200000) = (single 0x191363AF, true) ∧
      ndtrChecked (single 0xC1600000) = (single 0x00000006, true) ∧
      ndtrChecked (single 0xC1700000) = (single 0x00000000, true) := by
  decide +kernel

/-- Deep in the lower tail the result comes from the asymptotic expansion of `erfc`, with its
full relative precision: the subnormal `ndtr (-13) = 6.1171644e-39` in binary32, and in binary64
`ndtr (-20) = 2.7536241e-89`, `ndtr (-30) = 4.9067139e-198` and the subnormal
`ndtr (-38) = 2.8854284e-316`. Each is certified. -/
example :
    ndtrChecked (single 0xC1500000) = (single 0x00429C2A, true) ∧
      ndtrChecked (double 0xC034000000000000) = (double 0x2D8C0BD0F1880783, true) ∧
      ndtrChecked (double 0xC03E000000000000) = (double 0x16F7795AD05EA397, true) ∧
      ndtrChecked (double 0xC043000000000000) = (double 0x00000000037B23B8, true) := by
  decide +kernel

/-- Far in the tails the bound `ndtr x ≤ exp (-x² / 2) / 2` for `x ≤ -2`, and its mirror image
for `x ≥ 2`, decide the result, and no exponential is evaluated: `+0` at `-448`, at `-57344`, at
`-10 ^ 19` and at the least finite number, and one at `10 ^ 19` and at the largest finite
number, in binary32 and at the two ends of binary64. Each is certified. -/
example :
    ndtrChecked (single 0xC3E00000) = (single 0x00000000, true) ∧
      ndtrChecked (single 0xC7600000) = (single 0x00000000, true) ∧
      ndtrChecked (single 0xDF0AC723) = (single 0x00000000, true) ∧
      ndtrChecked (single 0xFF7FFFFF) = (single 0x00000000, true) ∧
      ndtrChecked (single 0x5F0AC723) = (single 0x3F800000, true) ∧
      ndtrChecked (single 0x7F7FFFFF) = (single 0x3F800000, true) ∧
      ndtrChecked (double 0xFFEFFFFFFFFFFFFF) = (double 0x0000000000000000, true) ∧
      ndtrChecked (double 0x7FEFFFFFFFFFFFFF) = (double 0x3FF0000000000000, true) := by
  decide +kernel

/-- At `10` the result rounds to one, and at the least positive number to `1 / 2`, both
certified. The directions at `-1`, and binary64 at `±1` and `-10`. -/
example :
    ndtrChecked (single 0x41200000) = (single 0x3F800000, true) ∧
      ndtrChecked (single 0x00000001) = (single 0x3F000000, true) ∧
      ndtrChecked (single 0xBF800000) .down = (single 0x3E227685, true) ∧
      ndtrChecked (single 0xBF800000) .up = (single 0x3E227686, true) ∧
      ndtrChecked (double 0x3FF0000000000000) = (double 0x3FEAEC4BD120D37D, true) ∧
      ndtrChecked (double 0xBFF0000000000000) = (double 0x3FC44ED0BB7CB20B, true) ∧
      ndtrChecked (double 0xC024000000000000) = (double 0x3B226C75E84FB10D, true) := by
  decide +kernel

/-- Special values: `ndtr (±0) = 1 / 2`, `ndtr (+∞) = 1`, `ndtr (-∞) = +0`, and a NaN gives that
NaN quieted. -/
example :
    ndtr (single 0x00000000) = single 0x3F000000 ∧
      ndtr (single 0x80000000) = single 0x3F000000 ∧
      ndtr (single 0x7F800000) = single 0x3F800000 ∧
      ndtr (single 0xFF800000) = single 0x00000000 ∧
      ndtr (single 0x7FA00001) = single 0x7FE00001 := by
  decide +kernel

/-! ## `roundoff` -/

/-- One call of `ndtr`, in the mixed form: the unit roundoff of the format times `ndtr x`, plus
twice the underflow allowance. The result is finite at every finite argument. -/
roundoff mixed theorem ndtr_mixed :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt) =>
    Model.toReal (ndtr x)

/-- The same call in the absolute analysis. -/
roundoff theorem ndtr_bound :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt) =>
    Model.toReal (ndtr x)

/-- `ndtr` of a computed sum: the error of the sum is propagated with the Lipschitz constant
`1 / √(2 π)`. -/
roundoff theorem ndtr_of_sum :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x y : Model fmt) =>
    Model.toReal (ndtr (Model.add x y))

-- The theorems and the generated bounds rest on the three standard axioms only.
run_cmd do
  for name in [``ndtr_eq_roundReal, ``ndtr_roundsTo, ``ndtr_finite_rounding, ``ndtr_rounding,
      ``abs_toReal_ndtr_sub_le, ``isFinite_ndtr, ``FloatLib.Numerics.ndtr_error,
      ``FloatLib.Numerics.MixedError.ndtr, ``Enclosure.converges_ndtr,
      ``ndtr_eq_erf, ``erf_eq_hypergeometric, ``abs_ndtr_sub_ndtr_le, ``ndtr_mixed,
      ``ndtr_bound, ``ndtr_of_sum] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.Ndtr
