/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Ndtri
public import FloatLib.Tactic.Roundoff

/-!
# The inverse of the normal distribution function at named formats

`Model.ndtri` rounds `Numerics.ndtri x`, the inverse of the normal distribution function, once
where the result is certified, for every IEEE descriptor and every finite argument strictly
between zero and one. Its enclosures are the second instance of
`Enclosure.Increasing.inverseNear`, after the inverse error function.

* The real function, and the theorems in binary32 and binary64.
* Values in binary32 with their certificates: at `1 / 4`, `3 / 4`, `0.1` and `0.9`, at the
  neighbours of `1 / 2`, where the result is near `7.5e-8`, at the largest number below one, at
  the least normal and the least positive numbers of binary32 and of binary64, in three
  directions at `1 / 4`, and in binary64.
* The special values, and the bounds that `roundoff` derives.

The kernel evaluates the function at the listed words. A listed certificate makes the word the
real result rounded once, by `ndtri_eq_roundReal`.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.Ndtri

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics Model

/-- A binary32 word. -/
def single (bits : Nat) : Model FloatFormat.binary32 := Model.ofNatBits bits

/-- A binary64 word. -/
def double (bits : Nat) : Model FloatFormat.binary64 := Model.ofNatBits bits

/-! ## The real function -/

/-- The inverse of the normal distribution function is Mathlib's `Function.invFun` of it, by
definition. The two are inverse to each other on `(0, 1)` and on the reals,
`ndtri (1 - p) = -ndtri p`, and `ndtri p` is negative exactly below a half. -/
example (x p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    FloatLib.Numerics.ndtri p = Function.invFun FloatLib.Numerics.ndtr p ∧
      FloatLib.Numerics.ndtr (FloatLib.Numerics.ndtri p) = p ∧
      FloatLib.Numerics.ndtri (FloatLib.Numerics.ndtr x) = x ∧
      FloatLib.Numerics.ndtri (1 - p) = -FloatLib.Numerics.ndtri p ∧
      (FloatLib.Numerics.ndtri p < 0 ↔ p < 1 / 2) ∧ (0 < FloatLib.Numerics.ndtri p ↔ 1 / 2 < p) :=
  ⟨rfl, ndtr_ndtri h0 h1, ndtri_ndtr x, ndtri_one_sub h0 h1, ndtri_neg_iff h0 h1,
    ndtri_pos_iff h0 h1⟩

/-- The inverse strictly increases on `(0, 1)`, and the normal distribution function has the
density `exp (-x² / 2) / √(2 π)` as its derivative. -/
example (u v x : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) (huv : u < v) :
    FloatLib.Numerics.ndtri u < FloatLib.Numerics.ndtri v ∧
      HasDerivAt FloatLib.Numerics.ndtr (Real.exp (-x ^ 2 / 2) / √(2 * Real.pi)) x :=
  ⟨(ndtri_lt_iff hu0 hu1).mpr (by rw [ndtr_ndtri hv0 hv1]; exact huv), hasDerivAt_ndtr x⟩

/-! ## The theorems at named formats -/

/-- In binary64 and in every direction, a certified `ndtri` of a finite argument strictly
between zero and one is `Numerics.ndtri q` rounded once, and it meets the contract of one
rounding, negative below a half. -/
example (x : Model FloatFormat.binary64) (q : ℚ) (hq : toRat? x = some q) (h0 : 0 < q)
    (h1 : q < 1) (mode : IEEERoundingMode) (hcertified : ndtriCertified x mode = true) :
    ndtri x mode = roundReal FloatFormat.binary64 mode (FloatLib.Numerics.ndtri q) ∧
      RoundsTo FloatFormat.binary64 mode (FloatLib.Numerics.ndtri q) (decide (q < 1 / 2))
        (ndtri x mode) :=
  ⟨ndtri_eq_roundReal (by decide) hq h0 h1 mode hcertified,
    ndtri_roundsTo (by decide) hq h0 h1 mode hcertified⟩

/-- In binary32 and in every direction, `ndtri` is finite and within `u |v| + 2 η` of
`v = ndtri x` where `v` is at least half of `limitTolerance` below the largest finite number in
magnitude. -/
example (x : Model FloatFormat.binary32) (hx : isFinite x = true) (h0 : 0 < toReal x)
    (h1 : toReal x < 1) (mode : IEEERoundingMode)
    (hrange : |FloatLib.Numerics.ndtri (toReal x)| +
      (AlgebraicRounding.limitTolerance FloatFormat.binary32 : ℝ) / 2 ≤
        toReal (posMaxFinite FloatFormat.binary32)) :
    isFinite (ndtri x mode) = true ∧
      MixedError (toReal (ndtri x mode)) (FloatLib.Numerics.ndtri (toReal x))
        (unitRoundoffIn FloatFormat.binary32 mode)
        (2 * underflowErrorIn FloatFormat.binary32 mode) :=
  ndtri_finite_rounding (by decide) hx h0 h1 hrange mode

/-- The enclosures behind the function converge to `Numerics.ndtri q` at every rational strictly
between zero and one. -/
example (q : ℚ) (h0 : 0 < q) (h1 : q < 1) :
    RationalInterval.Converges (Enclosure.ndtri q) (FloatLib.Numerics.ndtri q) :=
  Enclosure.converges_ndtri h0 h1

/-! ## Values -/

/-- `ndtri (1 / 4) = -0.67448975`, `ndtri (3 / 4) = 0.67448975`, `ndtri 0.1 = -1.2815516` and
`ndtri 0.9 = 1.2815515`, each certified. -/
example :
    ndtriChecked (single 0x3E800000) = (single 0xBF2CAB5C, true) ∧
      ndtriChecked (single 0x3F400000) = (single 0x3F2CAB5C, true) ∧
      ndtriChecked (single 0x3DCCCCCD) = (single 0xBFA409E2, true) ∧
      ndtriChecked (single 0x3F666666) = (single 0x3FA409E1, true) := by
  decide +kernel

/-- At the neighbours of `1 / 2` the result is `∓7.47e-8`, and at the largest number below one it
is `5.2945`. All three are certified. -/
example :
    ndtriChecked (single 0x3EFFFFFF) = (single 0xB3A06C99, true) ∧
      ndtriChecked (single 0x3F000001) = (single 0x34206C99, true) ∧
      ndtriChecked (single 0x3F7FFFFF) = (single 0x40A96E37, true) := by
  decide +kernel

/-- The ends of the domain: at the least normal and the least positive binary32 numbers the
result is `-12.949953` and `-14.121427`, and at the least normal and the least positive binary64
numbers `-37.519379347144500` and `-38.467405617144346`. Each is certified. -/
example :
    ndtriChecked (single 0x00800000) = (single 0xC14F3302, true) ∧
      ndtriChecked (single 0x00000001) = (single 0xC161F15D, true) ∧
      ndtriChecked (double 0x0010000000000000) = (double 0xC042C27B05BF1A0B, true) ∧
      ndtriChecked (double 0x0000000000000001) = (double 0xC0433BD3F27FCD03, true) := by
  decide +kernel

/-- The directions at `1 / 4`, where the result is negative, and binary64 at `1 / 4` and at
`0.1`. -/
example :
    ndtriChecked (single 0x3E800000) .down = (single 0xBF2CAB5D, true) ∧
      ndtriChecked (single 0x3E800000) .up = (single 0xBF2CAB5C, true) ∧
      ndtriChecked (double 0x3FD0000000000000) = (double 0xBFE5956B87528A49, true) ∧
      ndtriChecked (double 0x3FB999999999999A) = (double 0xBFF4813C36E26D32, true) := by
  decide +kernel

/-- Special values: `ndtri (1 / 2) = +0`, `ndtri (±0) = -∞`, `ndtri 1 = +∞`, the default NaN at
`2`, at `-1 / 2` and at `+∞`, and a NaN gives that NaN quieted. -/
example :
    ndtri (single 0x3F000000) = single 0x00000000 ∧
      ndtri (single 0x00000000) = single 0xFF800000 ∧
      ndtri (single 0x80000000) = single 0xFF800000 ∧
      ndtri (single 0x3F800000) = single 0x7F800000 ∧
      ndtri (single 0x40000000) = single 0x7FC00000 ∧
      ndtri (single 0xBF000000) = single 0x7FC00000 ∧
      ndtri (single 0x7F800000) = single 0x7FC00000 ∧
      ndtri (single 0x7FA00001) = single 0x7FE00001 := by
  decide +kernel

/-! ## `roundoff` -/

/-- One call of `ndtri` at an argument strictly between zero and one, in the mixed form: the
unit roundoff of the format times `|ndtri x|`, plus twice the underflow allowance, for a finite
result. -/
roundoff mixed theorem ndtri_mixed :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt)
      (hpos : 0 < Model.toReal x) (hone : Model.toReal x < 1)
      (hout : isFinite (ndtri x) = true) =>
    Model.toReal (ndtri x)

/-- The same call in the absolute analysis. -/
roundoff theorem ndtri_bound :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt)
      (hpos : 0 < Model.toReal x) (hone : Model.toReal x < 1)
      (hout : isFinite (ndtri x) = true) =>
    Model.toReal (ndtri x)

/-- `ndtri` of a computed product: the error of the product is propagated with the slope bound
`4 / m` of `abs_ndtri_sub_ndtri_le`. -/
roundoff theorem ndtri_of_product :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x y : Model fmt)
      (hcomputed : 0 < Model.toReal (Model.mul x y))
      (hcomputedOne : Model.toReal (Model.mul x y) < 1)
      (hexact : 0 < Model.toReal x * Model.toReal y)
      (hexactOne : Model.toReal x * Model.toReal y < 1)
      (hout : isFinite (ndtri (Model.mul x y)) = true) =>
    Model.toReal (ndtri (Model.mul x y))

-- The theorems and the generated bounds rest on the three standard axioms only.
run_cmd do
  for name in [``ndtri_eq_roundReal, ``ndtri_roundsTo, ``ndtri_finite_rounding,
      ``ndtri_rounding, ``abs_toReal_ndtri_sub_le, ``isFinite_ndtri_of_mixedError,
      ``FloatLib.Numerics.ndtri_error, ``FloatLib.Numerics.MixedError.ndtri,
      ``Enclosure.converges_ndtri, ``abs_ndtri_sub_ndtri_le, ``hasDerivAt_ndtr,
      ``ndtri_mixed, ``ndtri_bound, ``ndtri_of_product] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.Ndtri
