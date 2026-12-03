/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.IncompleteBetaThrough
public import FloatLib.Tactic.Roundoff

/-!
# The regularized incomplete beta function at named formats

`Model.betainc` rounds `Numerics.betainc a b x = I_x (a, b)`, defined with Mathlib's beta
function, once where the result is certified, and every result of finite arguments `a > 0`,
`b > 0` and `0 ≤ x ≤ 1` is finite and within `u |v| + 2 η` of the real value, for every IEEE
descriptor. It is a function of three operands. This module states that at named formats and
evaluates values in Lean's kernel with their certificates.

* The real function: its definition, the complete integral, the reflection, and the series that
  is evaluated.
* The theorems in binary32 and binary64.
* Values in binary32 with their certificates: at small and large parameters, where the result
  is an exact rational, where it rounds to one, and where it is below the least positive number.
* The directions, values in binary64, the special values, and the function of E4M3 through
  binary32 on twelve triples.
* The bounds that `roundoff` derives, at arguments that are data and at a computed argument.

The kernel evaluates the function at the listed words. A listed certificate makes the word the
real result rounded once, by `betainc_eq_roundReal`.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.IncompleteBeta

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics Model

/-- A binary32 word. -/
def single (bits : Nat) : Model FloatFormat.binary32 := Model.ofNatBits bits

/-- A binary64 word. -/
def double (bits : Nat) : Model FloatFormat.binary64 := Model.ofNatBits bits

/-! ## The real function -/

/-- The regularized incomplete beta function is the integral over `[0, x]` divided by Mathlib's
beta function `Γ a Γ b / Γ (a + b)`, by definition, and the integral over `[0, 1]` is that beta
function. -/
example (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) :
    FloatLib.Numerics.betainc a b x =
        (∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) / ProbabilityTheory.beta a b ∧
      ProbabilityTheory.beta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) ∧
      ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) = ProbabilityTheory.beta a b :=
  ⟨rfl, rfl, integral_beta ha hb⟩

/-- For `0 < a`, `0 < b` and `0 ≤ x ≤ 1`: the function is in `[0, 1]`, `I_0 = 0`, `I_1 = 1`, and
`I_x (a, b) + I_{1 - x} (b, a) = 1`. -/
example (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ FloatLib.Numerics.betainc a b x ∧ FloatLib.Numerics.betainc a b x ≤ 1 ∧
      FloatLib.Numerics.betainc a b 0 = 0 ∧ FloatLib.Numerics.betainc a b 1 = 1 ∧
      FloatLib.Numerics.betainc a b x + FloatLib.Numerics.betainc b a (1 - x) = 1 :=
  ⟨betainc_nonneg ha hb hx0 hx1, betainc_le_one ha hb hx0 hx1, betainc_zero a b,
    betainc_one ha hb, betainc_add_betainc ha hb hx0 hx1⟩

/-- For `0 < x < 1` the series with the positive terms `∏ j < k, x (a + b + j) / (a + 1 + j)`
sums to `a ∫₀ˣ t ^ (a - 1) (1 - t) ^ (b - 1) dt / (x ^ a (1 - x) ^ b)`, and the function is
`exp (a log x + b log (1 - x) + lgamma (a + b) - lgamma (a + 1) - lgamma b)` times that sum. -/
example (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun k : ℕ => ∏ j ∈ Finset.range k, (x * (a + b + j) / (a + 1 + j)))
        (a * (∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) / (x ^ a * (1 - x) ^ b)) ∧
      FloatLib.Numerics.betainc a b x =
        Real.exp (a * Real.log x + b * Real.log (1 - x) + FloatLib.Numerics.lgamma (a + b) -
          FloatLib.Numerics.lgamma (a + 1) - FloatLib.Numerics.lgamma b) *
          (a * (∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) / (x ^ a * (1 - x) ^ b)) :=
  ⟨hasSum_betaincTerm ha hb hx0 hx1,
    betainc_eq_exp_mul ha hb hx0 hx1 (hasSum_betaincTerm ha hb hx0 hx1)⟩

/-- The enclosures behind the function converge to `I_x (a, b)` at rationals `a > 0`, `b > 0`
and `0 < x < 1`, and they stay within `[0, 1]`. -/
example (a b x : ℚ) (ha : 0 < a) (hb : 0 < b) (hx0 : 0 < x) (hx1 : x < 1) (n : ℕ) :
    RationalInterval.Converges (Enclosure.betainc a b x ha hb hx0 hx1)
        (FloatLib.Numerics.betainc a b x) ∧
      0 ≤ (Enclosure.betainc a b x ha hb hx0 hx1 n).lo ∧
      (Enclosure.betainc a b x ha hb hx0 hx1 n).hi ≤ 1 :=
  ⟨Enclosure.converges_betainc ha hb hx0 hx1, Enclosure.betainc_bounds a b x ha hb hx0 hx1 n⟩

/-! ## The theorems at named formats -/

/-- In binary64 and in every direction, a certified `betainc` of finite arguments `a > 0`,
`b > 0` and `0 ≤ x ≤ 1` is `I_r (p, q)` rounded once, and it meets the contract of one rounding
with a clear sign bit. -/
example (a b x : Model FloatFormat.binary64) (p q r : ℚ) (ha : toRat? a = some p)
    (hb : toRat? b = some q) (hx : toRat? x = some r) (hp : 0 < p) (hq : 0 < q) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (mode : IEEERoundingMode) (hcertified : betaincCertified a b x mode = true) :
    betainc a b x mode =
        roundReal FloatFormat.binary64 mode (FloatLib.Numerics.betainc p q r) ∧
      RoundsTo FloatFormat.binary64 mode (FloatLib.Numerics.betainc p q r) false
        (betainc a b x mode) :=
  ⟨betainc_eq_roundReal (by decide) ha hb hx hp hq hr0 hr1 mode hcertified,
    betainc_roundsTo (by decide) ha hb hx hp hq hr0 hr1 mode hcertified⟩

/-- For every IEEE descriptor, finite arguments `a > 0`, `b > 0` and `0 ≤ x ≤ 1` and every
direction, `betainc` is finite and within `u |v| + 2 η` of `v = I_x (a, b)`, certified or not,
and to nearest even that is the absolute bound below. -/
example (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (a b x : Model fmt)
    (ha : isFinite a = true) (hb : isFinite b = true) (hx : isFinite x = true)
    (hapos : 0 < toReal a) (hbpos : 0 < toReal b) (hx0 : 0 ≤ toReal x) (hx1 : toReal x ≤ 1)
    (mode : IEEERoundingMode) :
    (isFinite (betainc a b x mode) = true ∧
        MixedError (toReal (betainc a b x mode))
          (FloatLib.Numerics.betainc (toReal a) (toReal b) (toReal x))
          (unitRoundoffIn fmt mode) (2 * underflowErrorIn fmt mode)) ∧
      isFinite (betainc a b x) = true ∧
      |toReal (betainc a b x) - FloatLib.Numerics.betainc (toReal a) (toReal b) (toReal x)| ≤
        unitRoundoffAt fmt * |FloatLib.Numerics.betainc (toReal a) (toReal b) (toReal x)| +
          2 * underflowErrorAt fmt :=
  ⟨betainc_finite_rounding hfmt ha hb hx hapos hbpos hx0 hx1 mode,
    isFinite_betainc a b x hfmt ha hb hx hapos hbpos hx0 hx1,
    abs_toReal_betainc_sub_le a b x hfmt ha hb hx hapos hbpos hx0 hx1⟩

/-! ## Values -/

/-- `I_{0.3} (5 / 2, 3 / 2) = 0.088943732`, `I_{0.6} (100, 50) = 0.044424152` and
`I_{0.01} (1 / 3, 7) = 0.44748459` at the binary32 arguments nearest to these, each
certified. -/
example :
    betaincChecked (single 0x40200000) (single 0x3FC00000) (single 0x3E99999A) =
        (single 0x3DB62822, true) ∧
      betaincChecked (single 0x42C80000) (single 0x42480000) (single 0x3F19999A) =
        (single 0x3D35F61A, true) ∧
      betaincChecked (single 0x3EAAAAAB) (single 0x40E00000) (single 0x3C23D70A) =
        (single 0x3EE51CB3, true) := by
  decide +kernel

/-- Exact results: `I_{1/4} (2, 3) = 67 / 256`, `I_{1/2} (1 / 2, 1 / 2) = 1 / 2`,
`I_x (1, 1) = x` and `I_{1/2} (1000, 1000) = 1 / 2`, each certified to nearest. -/
example :
    betaincChecked (single 0x40000000) (single 0x40400000) (single 0x3E800000) =
        (single 0x3E860000, true) ∧
      betaincChecked (single 0x3F000000) (single 0x3F000000) (single 0x3F000000) =
        (single 0x3F000000, true) ∧
      betaincChecked (single 0x3F800000) (single 0x3F800000) (single 0x3E99999A) =
        (single 0x3E99999A, true) ∧
      betaincChecked (single 0x447A0000) (single 0x447A0000) (single 0x3F000000) =
        (single 0x3F000000, true) := by
  decide +kernel

/-- `I_{0.9} (10, 20)` and `I_x (2, 3)` at the number below one round to `1`. `I_{0.1} (50, 1)`
is `10 ^ -50` and `I_x (2, 3)` at the least positive number is `10 ^ -89`, both below half the
least positive number: `+0`. Each is certified. -/
example :
    betaincChecked (single 0x41200000) (single 0x41A00000) (single 0x3F666666) =
        (single 0x3F800000, true) ∧
      betaincChecked (single 0x40000000) (single 0x40400000) (single 0x3F7FFFFF) =
        (single 0x3F800000, true) ∧
      betaincChecked (single 0x42480000) (single 0x3F800000) (single 0x3DCCCCCD) =
        (single 0x00000000, true) ∧
      betaincChecked (single 0x40000000) (single 0x40400000) (single 0x00000001) =
        (single 0x00000000, true) := by
  decide +kernel

/-- The directions at `I_{0.3} (5 / 2, 3 / 2)`, and binary64 at `(2, 3, 1 / 4)`,
`(5 / 2, 3 / 2, 0.3)` and `(100, 50, 0.6)`. -/
example :
    betaincChecked (single 0x40200000) (single 0x3FC00000) (single 0x3E99999A) .down =
        (single 0x3DB62821, true) ∧
      betaincChecked (single 0x40200000) (single 0x3FC00000) (single 0x3E99999A) .up =
        (single 0x3DB62822, true) ∧
      betaincChecked (double 0x4000000000000000) (double 0x4008000000000000)
          (double 0x3FD0000000000000) = (double 0x3FD0C00000000000, true) ∧
      betaincChecked (double 0x4004000000000000) (double 0x3FF8000000000000)
          (double 0x3FD3333333333333) = (double 0x3FB6C5040E33D622, true) ∧
      betaincChecked (double 0x4059000000000000) (double 0x4049000000000000)
          (double 0x3FE3333333333333) = (double 0x3FA6BEC15A08268B, true) := by
  decide +kernel

/-- Special values: `I_0 (2, 3) = +0` and `I_1 (2, 3) = 1`; the default NaN at `a = 0`, at
`x = 3 / 2` and at `x = -1 / 2`; `I_x (+∞, 3)` is `+0` at `x = 1 / 2` and `1` at `x = 1`;
`I_x (2, +∞)` is `1` at `x = 1 / 2` and `+0` at `x = 0`; the default NaN at `a = b = +∞`; and a
NaN gives that NaN quieted. -/
example :
    betainc (single 0x40000000) (single 0x40400000) (single 0x00000000) = single 0x00000000 ∧
      betainc (single 0x40000000) (single 0x40400000) (single 0x3F800000) = single 0x3F800000 ∧
      betainc (single 0x00000000) (single 0x40400000) (single 0x3F000000) = single 0x7FC00000 ∧
      betainc (single 0x40000000) (single 0x40400000) (single 0x3FC00000) = single 0x7FC00000 ∧
      betainc (single 0x40000000) (single 0x40400000) (single 0xBF000000) = single 0x7FC00000 ∧
      betainc (single 0x7F800000) (single 0x40400000) (single 0x3F000000) = single 0x00000000 ∧
      betainc (single 0x7F800000) (single 0x40400000) (single 0x3F800000) = single 0x3F800000 ∧
      betainc (single 0x40000000) (single 0x7F800000) (single 0x3F000000) = single 0x3F800000 ∧
      betainc (single 0x40000000) (single 0x7F800000) (single 0x00000000) = single 0x00000000 ∧
      betainc (single 0x7F800000) (single 0x7F800000) (single 0x3F000000) = single 0x7FC00000 ∧
      betainc (single 0x40000000) (single 0x40400000) (single 0x7FA00001) =
        single 0x7FE00001 := by
  decide +kernel

/-! ## Through binary32 -/

/-- The words of E4M3 with the value `1 / 2` or `3 / 2`. -/
def halfOrThreeHalves (q : ℚ) : Bool :=
  decide (q = 1 / 2 ∨ q = 3 / 2)

/-- The words of E4M3 with the value `1 / 4`, `1 / 2` or `3 / 4`. -/
def quarters (q : ℚ) : Bool :=
  decide (q = 1 / 4 ∨ q = 1 / 2 ∨ q = 3 / 4)

/-- At the twelve triples of E4M3 with `a` and `b` in `{1 / 2, 3 / 2}` and `x` in
`{1 / 4, 1 / 2, 3 / 4}`, the binary32 result of `betainc` passes `throughChecked₃`: it is
certified and finite, and its two neighbours round alike in E4M3. -/
theorem betainc_twelve_triples :
    LimitRounding.throughCheckedWhere₃ FloatFormat.e4m3 FloatFormat.binary32
      (fun u v w => betaincChecked u v w) halfOrThreeHalves halfOrThreeHalves quarters =
        true := by
  decide +kernel

/-- So in E4M3, `betainc (3 / 2) (1 / 2) (1 / 4)` computed in binary32 and rounded back is
`I_{1/4} (3 / 2, 1 / 2)` rounded once. -/
theorem betainc_e4m3 {a b x : Model FloatFormat.e4m3} (ha : toRat? a = some (3 / 2))
    (hb : toRat? b = some (1 / 2)) (hx : toRat? x = some (1 / 4)) :
    RoundsTo FloatFormat.e4m3 .nearest
      (FloatLib.Numerics.betainc ((3 / 2 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) ((1 / 4 : ℚ) : ℝ)) false
      (through₃ FloatFormat.e4m3 FloatFormat.binary32 (fun u v w => betainc u v w) a b x) :=
  through_betainc_roundsTo (by decide) (by decide) (by decide) ha hb hx (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (LimitRounding.throughChecked₃_of_throughCheckedWhere₃ betainc_twelve_triples ha hb hx
      (decide_eq_true (Or.inr rfl)) (decide_eq_true (Or.inl rfl))
      (decide_eq_true (Or.inl rfl)))

/-- With an integer parameter the function is algebraic in `x`, and its value can be exactly
halfway between two words of the narrow format. `I_x (2, 1) = x²` at `x = 5 / 32` is
`25 / 1024`, halfway between two words of E4M3: binary32 has it exactly and the result is the
right word, the even one, but the check, which asks the two neighbours of the binary32 result to
round alike, does not hold. -/
example :
    throughChecked₃ FloatFormat.e4m3 FloatFormat.binary32 (fun u v w => betaincChecked u v w)
        (Model.ofNatBits 0x40) (Model.ofNatBits 0x38) (Model.ofNatBits 0x22) = false ∧
      betaincChecked (cast FloatFormat.e4m3 FloatFormat.binary32 (Model.ofNatBits 0x40))
          (cast FloatFormat.e4m3 FloatFormat.binary32 (Model.ofNatBits 0x38))
          (cast FloatFormat.e4m3 FloatFormat.binary32 (Model.ofNatBits 0x22)) =
        (single 0x3CC80000, true) := by
  decide +kernel

/-! ## `roundoff` -/

/-- One call of `betainc` at positive parameters and `0 < x < 1`, in the mixed form. -/
roundoff mixed theorem betainc_mixed :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (a b x : Model fmt)
      (ha : 0 < Model.toReal a) (hb : 0 < Model.toReal b) (hx0 : 0 < Model.toReal x)
      (hx1 : Model.toReal x < 1) =>
    Model.toReal (betainc a b x)

/-- `betainc` at a computed third argument: the error of the sum is carried with the largest
density between the computed and the exact sum, by `abs_betainc_sub_betainc_right_le`. -/
roundoff theorem betainc_of_sum :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (a b x y : Model fmt)
      (ha : 0 < Model.toReal a) (hb : 0 < Model.toReal b)
      (hcomputed0 : 0 < Model.toReal (Model.add x y))
      (hcomputed1 : Model.toReal (Model.add x y) < 1)
      (hexact0 : 0 < Model.toReal x + Model.toReal y)
      (hexact1 : Model.toReal x + Model.toReal y < 1) =>
    Model.toReal (betainc a b (Model.add x y))

-- The theorems and the generated bounds rest on the three standard axioms only.
run_cmd do
  for name in [``betainc_mixed, ``betainc_of_sum,
      ``betainc_eq_roundReal, ``betainc_roundsTo, ``betainc_finite_rounding,
      ``betainc_rounding, ``abs_toReal_betainc_sub_le, ``isFinite_betainc,
      ``Enclosure.converges_betainc, ``integral_beta, ``betainc_add_betainc,
      ``hasSum_betaincTerm, ``betainc_eq_exp_mul, ``through_betainc_roundsTo,
      ``LimitRounding.through_ternary_roundsTo_of_throughChecked₃,
      ``LimitRounding.throughChecked₃_of_throughCheckedWhere₃,
      ``LimitRounding.ternary_toReal_finite_rounding, ``betainc_twelve_triples,
      ``betainc_e4m3] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.IncompleteBeta
