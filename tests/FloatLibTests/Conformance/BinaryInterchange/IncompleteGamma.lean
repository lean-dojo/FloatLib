/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.IncompleteGammaThrough
public import FloatLib.Tactic.Roundoff

/-!
# The regularized incomplete gamma functions at named formats

`Model.igamma` and `Model.igammac` round `Numerics.igamma a x = P (a, x)` and
`Numerics.igammac a x = Q (a, x)`, defined with Mathlib's `Real.Gamma`, once where the result is
certified, for every IEEE descriptor and finite arguments `a > 0` and `x ≥ 0`. They are the
first functions of two operands of `LimitRounding`.

* The real functions with their series, and the exponential of a real known by enclosures.
* The theorems in binary32 and binary64.
* Values in binary32 with their certificates: `P (1 / 2, 1) = erf 1`, `P (1, 1) = 1 - 1 / e`,
  `P` and `Q` at `(3, 2)`, `Q (1, 50) = exp (-50)`, two directions, and binary64.
* The special values, the bounds to nearest even, and the functions of E4M3 through binary32
  on a block of sixteen pairs.
* The bounds that `roundoff` derives, at arguments that are data and at a computed argument.

The kernel evaluates the functions at the listed words. A listed certificate makes the word the
real result rounded once, by `igamma_eq_roundReal` and `igammac_eq_roundReal`.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.IncompleteGamma

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics Model

/-- A binary32 word. -/
def single (bits : Nat) : Model FloatFormat.binary32 := Model.ofNatBits bits

/-- A binary64 word. -/
def double (bits : Nat) : Model FloatFormat.binary64 := Model.ofNatBits bits

/-! ## The real functions -/

/-- `P (a, x)` is the integral of `t ^ (a - 1) exp (-t)` over `[0, x]` divided by Mathlib's
`Real.Gamma a`, by definition, and `Q (a, x) = 1 - P (a, x)`. For `0 < a` and `0 < x` both lie
strictly between zero and one. -/
example (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    FloatLib.Numerics.igamma a x =
        (∫ t in (0 : ℝ)..x, t ^ (a - 1) * Real.exp (-t)) / Real.Gamma a ∧
      FloatLib.Numerics.igammac a x = 1 - FloatLib.Numerics.igamma a x ∧
      0 < FloatLib.Numerics.igamma a x ∧ FloatLib.Numerics.igamma a x < 1 ∧
      0 < FloatLib.Numerics.igammac a x ∧ FloatLib.Numerics.igammac a x ≤ 1 :=
  ⟨rfl, rfl, igamma_pos ha hx, igamma_lt_one ha hx.le, igammac_pos ha hx.le,
    igammac_le_one ha hx.le⟩

/-- At rationals `a > 0` and `x > 0`, `P (a, x) = exp (a log x - lgamma (a + 1)) *
₁F₁ (a; a + 1; -x)`, and the terms of that series at a rational `w` are
`w ^ k a / (k ! (a + k))`. -/
example (a x w : ℚ) (ha : 0 < a) (hx : 0 < x) (k : ℕ) :
    FloatLib.Numerics.igamma (a : ℝ) (x : ℝ) =
        Real.exp ((a : ℝ) * Real.log (x : ℝ) - FloatLib.Numerics.lgamma ((a : ℝ) + 1)) *
          FloatLib.Numerics.hypergeometric [a] [a + 1] ((-x : ℚ) : ℝ) ∧
      ∏ j ∈ Finset.range k, hypergeometricRatio [a] [a + 1] w j =
        w ^ k * a / ((k.factorial : ℚ) * (a + (k : ℚ))) :=
  ⟨igamma_eq_exp_mul ha hx, prod_hypergeometricRatio_succ ha w k⟩

/-- The images under `exp` of enclosures that converge to a real converge to its exponential:
here `exp (log 2 / 2) = √2` from the enclosures of `log 2`. -/
example :
    RationalInterval.Converges
      (Enclosure.expImage fun n => (Enclosure.log 2 n).scale (1 / 2))
      (Real.exp (((1 / 2 : ℚ) : ℝ) * Real.log ((2 : ℚ) : ℝ))) :=
  ((Enclosure.converges_log (by norm_num)).scale (1 / 2)).exp

/-! ## The theorems at named formats -/

/-- In binary64 and in every direction, certified results of finite arguments `a > 0` and
`x ≥ 0` are `P (p, q)` and `Q (p, q)` rounded once, and they meet the contract of one
rounding. -/
example (a x : Model FloatFormat.binary64) (p q : ℚ) (ha : toRat? a = some p)
    (hx : toRat? x = some q) (hp : 0 < p) (hq : 0 ≤ q) (mode : IEEERoundingMode)
    (hlower : igammaCertified a x mode = true) (hupper : igammacCertified a x mode = true) :
    igamma a x mode = roundReal FloatFormat.binary64 mode (FloatLib.Numerics.igamma p q) ∧
      igammac a x mode = roundReal FloatFormat.binary64 mode (FloatLib.Numerics.igammac p q) ∧
      RoundsTo FloatFormat.binary64 mode (FloatLib.Numerics.igamma p q) false
        (igamma a x mode) ∧
      RoundsTo FloatFormat.binary64 mode (FloatLib.Numerics.igammac p q) false
        (igammac a x mode) :=
  ⟨igamma_eq_roundReal (by decide) ha hx hp hq mode hlower,
    igammac_eq_roundReal (by decide) ha hx hp hq mode hupper,
    igamma_roundsTo (by decide) ha hx hp hq mode hlower,
    igammac_roundsTo (by decide) ha hx hp hq mode hupper⟩

/-- In binary32 and in every direction, `igamma` and `igammac` of finite arguments `a > 0` and
`x ≥ 0` are finite and within `u |v| + 2 η` of the real results, certified or not. -/
example (a x : Model FloatFormat.binary32) (ha : isFinite a = true) (hx : isFinite x = true)
    (hpos : 0 < toReal a) (hnonneg : 0 ≤ toReal x) (mode : IEEERoundingMode) :
    (isFinite (igamma a x mode) = true ∧
        MixedError (toReal (igamma a x mode))
          (FloatLib.Numerics.igamma (toReal a) (toReal x))
          (unitRoundoffIn FloatFormat.binary32 mode)
          (2 * underflowErrorIn FloatFormat.binary32 mode)) ∧
      (isFinite (igammac a x mode) = true ∧
        MixedError (toReal (igammac a x mode))
          (FloatLib.Numerics.igammac (toReal a) (toReal x))
          (unitRoundoffIn FloatFormat.binary32 mode)
          (2 * underflowErrorIn FloatFormat.binary32 mode)) :=
  ⟨igamma_finite_rounding (by decide) ha hx hpos hnonneg mode,
    igammac_finite_rounding (by decide) ha hx hpos hnonneg mode⟩

/-! ## Values -/

/-- `P (1 / 2, 1) = erf 1 = 0.84270078`, `Q (1 / 2, 1) = 0.15729921`,
`P (1, 1) = 1 - 1 / e = 0.63212055` and `Q (1, 1) = 1 / e = 0.36787945`, each certified. -/
example :
    igammaChecked (single 0x3F000000) (single 0x3F800000) = (single 0x3F57BB3D, true) ∧
      igammacChecked (single 0x3F000000) (single 0x3F800000) = (single 0x3E21130B, true) ∧
      igammaChecked (single 0x3F800000) (single 0x3F800000) = (single 0x3F21D2A7, true) ∧
      igammacChecked (single 0x3F800000) (single 0x3F800000) = (single 0x3EBC5AB2, true) := by
  decide +kernel

/-- `P (3, 2) = 0.32332358` and `Q (3, 2) = 0.67667642`, the directions of `P (1, 1)`, and
binary64 at `(1 / 2, 1)`. All are certified. -/
example :
    igammaChecked (single 0x40400000) (single 0x40000000) = (single 0x3EA58AAB, true) ∧
      igammacChecked (single 0x40400000) (single 0x40000000) = (single 0x3F2D3AAA, true) ∧
      igammaChecked (single 0x3F800000) (single 0x3F800000) .down = (single 0x3F21D2A7, true) ∧
      igammaChecked (single 0x3F800000) (single 0x3F800000) .up = (single 0x3F21D2A8, true) ∧
      igammaChecked (double 0x3FE0000000000000) (double 0x3FF0000000000000) =
        (double 0x3FEAF767A741088B, true) ∧
      igammacChecked (double 0x3FE0000000000000) (double 0x3FF0000000000000) =
        (double 0x3FC4226162FBDDD5, true) := by
  decide +kernel

/-- Special values: `P (a, 0) = +0` and `Q (a, 0) = 1`, `P (a, +∞) = 1` and `Q (a, +∞) = +0`,
`P (+∞, x) = +0` and `Q (+∞, x) = 1`, the default NaN at `a = 0`, `a < 0` and `x < 0`, and a
NaN operand gives that NaN quieted. -/
example :
    igamma (single 0x3F800000) (single 0x00000000) = single 0x00000000 ∧
      igammac (single 0x3F800000) (single 0x00000000) = single 0x3F800000 ∧
      igamma (single 0x3F800000) (single 0x7F800000) = single 0x3F800000 ∧
      igammac (single 0x3F800000) (single 0x7F800000) = single 0x00000000 ∧
      igamma (single 0x7F800000) (single 0x3F800000) = single 0x00000000 ∧
      igammac (single 0x7F800000) (single 0x3F800000) = single 0x3F800000 ∧
      igamma (single 0x00000000) (single 0x3F800000) = single 0x7FC00000 ∧
      igamma (single 0xBF800000) (single 0x3F800000) = single 0x7FC00000 ∧
      igamma (single 0x3F800000) (single 0xBF800000) = single 0x7FC00000 ∧
      igamma (single 0x7FA00001) (single 0x3F800000) = single 0x7FE00001 ∧
      igamma (single 0x3F800000) (single 0x7FA00001) = single 0x7FE00001 := by
  decide +kernel

/-! ## Through binary32 -/

/-- At the sixteen pairs of the words `0x30`, `0x34`, `0x38` and `0x3C` of E4M3, the arguments
`1 / 2`, `3 / 4`, `1` and `3 / 2`, the binary32 results of `igamma` and `igammac` pass
`throughChecked₂`: they are certified and finite, and their two neighbours round alike in
E4M3. -/
theorem igamma_sixteen_pairs :
    [0x30, 0x34, 0x38, 0x3C].all (fun first => [0x30, 0x34, 0x38, 0x3C].all fun second =>
      throughChecked₂ FloatFormat.e4m3 FloatFormat.binary32 (fun u v => igammaChecked u v)
          (Model.ofNatBits first) (Model.ofNatBits second) &&
        throughChecked₂ FloatFormat.e4m3 FloatFormat.binary32 (fun u v => igammacChecked u v)
          (Model.ofNatBits first) (Model.ofNatBits second)) = true := by
  decide +kernel

/-- In E4M3, `igamma (1 / 2) 1` computed in binary32 and rounded back is `P (1 / 2, 1)` rounded
once. -/
theorem igamma_half_one_e4m3 :
    RoundsTo FloatFormat.e4m3 .nearest
      (FloatLib.Numerics.igamma ((1 / 2 : ℚ) : ℝ) ((1 : ℚ) : ℝ)) false
      (through₂ FloatFormat.e4m3 FloatFormat.binary32 (fun u v => igamma u v)
        (Model.ofNatBits 0x30) (Model.ofNatBits 0x38)) := by
  have ha : toRat? (Model.ofNatBits 0x30 : Model FloatFormat.e4m3) = some (1 / 2) := by
    decide +kernel
  have hx : toRat? (Model.ofNatBits 0x38 : Model FloatFormat.e4m3) = some 1 := by
    decide +kernel
  exact through_igamma_roundsTo (by decide) (by decide) (by decide) ha hx (by norm_num)
    (by norm_num) (by decide +kernel)

/-- A condition on pairs gives the check at every pair of finite words that satisfy it: here the
pairs with `a = 1` and `x = 1 / 2` or `x = 1`. -/
theorem igammac_checked_where :
    LimitRounding.throughCheckedWhere₂ FloatFormat.e4m3 FloatFormat.binary32
      (fun u v => igammacChecked u v)
      (fun a x => decide (a = 1 ∧ (x = 1 / 2 ∨ x = 1))) = true := by
  decide +kernel

/-- So `igammac 1 1` of E4M3 through binary32 is `Q (1, 1) = 1 / e` rounded once. -/
example {a x : Model FloatFormat.e4m3} (ha : toRat? a = some 1) (hx : toRat? x = some 1) :
    RoundsTo FloatFormat.e4m3 .nearest
      (FloatLib.Numerics.igammac ((1 : ℚ) : ℝ) ((1 : ℚ) : ℝ)) false
      (through₂ FloatFormat.e4m3 FloatFormat.binary32 (fun u v => igammac u v) a x) :=
  through_igammac_roundsTo (by decide) (by decide) (by decide) ha hx (by norm_num)
    (by norm_num)
    (LimitRounding.throughChecked₂_of_throughCheckedWhere₂ igammac_checked_where ha hx
      (decide_eq_true ⟨rfl, Or.inr rfl⟩))

/-! ## The bounds to nearest even -/

/-- For every IEEE descriptor and finite arguments `a > 0` and `x ≥ 0`, `igamma` and `igammac` to
nearest even are finite and within `u |v| + 2 η` of the real results. -/
example (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (a x : Model fmt)
    (ha : isFinite a = true) (hx : isFinite x = true) (hpos : 0 < toReal a)
    (hnonneg : 0 ≤ toReal x) :
    isFinite (igamma a x) = true ∧ isFinite (igammac a x) = true ∧
      |toReal (igamma a x) - FloatLib.Numerics.igamma (toReal a) (toReal x)| ≤
        unitRoundoffAt fmt * |FloatLib.Numerics.igamma (toReal a) (toReal x)| +
          2 * underflowErrorAt fmt ∧
      |toReal (igammac a x) - FloatLib.Numerics.igammac (toReal a) (toReal x)| ≤
        unitRoundoffAt fmt * |FloatLib.Numerics.igammac (toReal a) (toReal x)| +
          2 * underflowErrorAt fmt :=
  ⟨isFinite_igamma a x hfmt ha hx hpos hnonneg, isFinite_igammac a x hfmt ha hx hpos hnonneg,
    abs_toReal_igamma_sub_le a x hfmt ha hx hpos hnonneg,
    abs_toReal_igammac_sub_le a x hfmt ha hx hpos hnonneg⟩

/-! ## `roundoff` -/

/-- One call of `igamma` at positive arguments, in the mixed form. -/
roundoff mixed theorem igamma_mixed :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (a x : Model fmt)
      (hpos : 0 < Model.toReal a) (hxpos : 0 < Model.toReal x) =>
    Model.toReal (igamma a x)

/-- One call of `igammac` in the absolute analysis. -/
roundoff theorem igammac_bound :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (a x : Model fmt)
      (hpos : 0 < Model.toReal a) (hxpos : 0 < Model.toReal x) =>
    Model.toReal (igammac a x)

/-- `igamma` at a computed second argument: the error of the sum is carried with the slope
`max (x ^ (a - 1)) (x₀ ^ (a - 1)) / Γ a` of `abs_igamma_sub_igamma_right_le`. -/
roundoff theorem igamma_of_sum :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (a x y : Model fmt)
      (hpos : 0 < Model.toReal a)
      (hcomputed : 0 < Model.toReal (Model.add x y))
      (hexact : 0 < Model.toReal x + Model.toReal y) =>
    Model.toReal (igamma a (Model.add x y))

-- The theorems and the generated bounds rest on the three standard axioms only.
run_cmd do
  for name in [``igamma_mixed, ``igammac_bound, ``igamma_of_sum,
      ``igamma_eq_roundReal, ``igamma_roundsTo, ``igamma_finite_rounding,
      ``igamma_rounding, ``abs_toReal_igamma_sub_le, ``isFinite_igamma,
      ``igammac_eq_roundReal, ``igammac_roundsTo, ``igammac_finite_rounding,
      ``igammac_rounding, ``abs_toReal_igammac_sub_le, ``isFinite_igammac,
      ``Enclosure.converges_igamma, ``Enclosure.converges_igammac, ``igamma_eq_exp_mul,
      ``through_igamma_roundsTo, ``through_igammac_roundsTo,
      ``LimitRounding.through_binary_roundsTo_of_throughChecked₂,
      ``LimitRounding.throughChecked₂_of_throughCheckedWhere₂, ``igamma_sixteen_pairs,
      ``igamma_half_one_e4m3, ``igammac_checked_where] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.IncompleteGamma
