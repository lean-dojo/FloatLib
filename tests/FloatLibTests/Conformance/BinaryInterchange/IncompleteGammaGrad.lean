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
# The derivative of the incomplete gamma function in its first argument at named formats

`Model.igammaGradA` rounds `Numerics.igammaGradA a x = ∂P (a, x) / ∂a`, Mathlib's `deriv` of the
regularized lower incomplete gamma function in its first argument, once where the result is
certified, for every IEEE descriptor and finite arguments `a > 0` and `x ≥ 0`. This module
states that at named formats and evaluates values in Lean's kernel with their certificates.

* The real function: its definition as a derivative, the formula that is proved for it, and
  the form that is evaluated.
* The theorems in binary32 and binary64.
* Values in binary32 with their certificates, two directions, values in binary64, the special
  values, and the function of E4M3 through binary32 on sixteen pairs.
* The bound that `roundoff` derives for a call from its rounding bound given as a hypothesis.

The kernel evaluates the function at the listed words. A listed certificate makes the word the
real result rounded once, by `igammaGradA_eq_roundReal`.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.IncompleteGammaGrad

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics Model

/-- A binary32 word. -/
def single (bits : Nat) : Model FloatFormat.binary32 := Model.ofNatBits bits

/-- A binary64 word. -/
def double (bits : Nat) : Model FloatFormat.binary64 := Model.ofNatBits bits

/-! ## The real function -/

/-- The function is Mathlib's derivative of `fun s => igamma s x`, by definition. For `0 < a`
and `0 < x` that derivative exists and is
`P (a, x) (log x - ψ a) - x ^ a / Γ a * ∑ (-x) ^ k / (k ! (a + k)²)`. -/
example (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    FloatLib.Numerics.igammaGradA a x = deriv (fun s : ℝ => FloatLib.Numerics.igamma s x) a ∧
      HasDerivAt (fun s : ℝ => FloatLib.Numerics.igamma s x)
        (FloatLib.Numerics.igamma a x * (Real.log x - FloatLib.Numerics.digamma a) -
          x ^ a / Real.Gamma a *
            ∑' k : ℕ, (-x) ^ k / ((k.factorial : ℝ) * (a + k) ^ 2)) a :=
  ⟨rfl, hasDerivAt_igamma ha hx⟩

/-- At rationals `a > 0` and `x > 0` the series is a hypergeometric one:
`∂P / ∂a = P (a, x) (log x - ψ a) - exp (a log x - lgamma a) / a² * ₂F₂ (a, a; a + 1, a + 1; -x)`.
The series of the lower incomplete gamma function itself holds at real arguments. -/
example (a x : ℚ) (ha : 0 < a) (hx : 0 < x) :
    FloatLib.Numerics.igammaGradA (a : ℝ) (x : ℝ) =
        FloatLib.Numerics.igamma (a : ℝ) (x : ℝ) *
            (Real.log (x : ℝ) - FloatLib.Numerics.digamma (a : ℝ)) -
          Real.exp ((a : ℝ) * Real.log (x : ℝ) - FloatLib.Numerics.lgamma (a : ℝ)) /
              (a : ℝ) ^ 2 * hypergeometric [a, a] [a + 1, a + 1] ((-x : ℚ) : ℝ) ∧
      HasSum (fun k : ℕ => (x : ℝ) ^ (a : ℝ) *
          ((-(x : ℝ)) ^ k / ((k.factorial : ℝ) * ((a : ℝ) + k))))
        (∫ t in (0 : ℝ)..(x : ℝ), t ^ ((a : ℝ) - 1) * Real.exp (-t)) :=
  ⟨igammaGradA_eq_exp_mul ha hx,
    hasSum_integral_rpow_mul_exp_neg (by exact_mod_cast ha) (by exact_mod_cast hx.le)⟩

/-- The enclosures behind the function converge to `∂P / ∂a` at rationals `a > 0` and
`x > 0`. -/
example (a x : ℚ) (ha : 0 < a) (hx : 0 < x) :
    RationalInterval.Converges (Enclosure.igammaGradA a x ha)
      (FloatLib.Numerics.igammaGradA a x) :=
  Enclosure.converges_igammaGradA ha hx

/-! ## The theorems at named formats -/

/-- In binary64 and in every direction, a certified `igammaGradA` of finite arguments `a > 0`
and `x ≥ 0` is `∂P (p, q) / ∂a` rounded once, and it meets the contract of one rounding. -/
example (a x : Model FloatFormat.binary64) (p q : ℚ) (ha : toRat? a = some p)
    (hx : toRat? x = some q) (hp : 0 < p) (hq : 0 ≤ q) (mode : IEEERoundingMode)
    (hcertified : igammaGradACertified a x mode = true) :
    igammaGradA a x mode =
        roundReal FloatFormat.binary64 mode (FloatLib.Numerics.igammaGradA p q) ∧
      RoundsTo FloatFormat.binary64 mode (FloatLib.Numerics.igammaGradA p q)
        (decide (FloatLib.Numerics.igammaGradA p q < 0)) (igammaGradA a x mode) :=
  ⟨igammaGradA_eq_roundReal (by decide) ha hx hp hq mode hcertified,
    igammaGradA_roundsTo (by decide) ha hx hp hq mode hcertified⟩

/-- In binary32 and in every direction, `igammaGradA` is finite and within `u |v| + 2 η` of
`v = ∂P / ∂a` where `v` is at least half of `limitTolerance` below the largest finite number.
To nearest even every finite result has that bound. -/
example (a x : Model FloatFormat.binary32) (ha : isFinite a = true) (hx : isFinite x = true)
    (hpos : 0 < toReal a) (hnonneg : 0 ≤ toReal x) (mode : IEEERoundingMode)
    (hrange : |FloatLib.Numerics.igammaGradA (toReal a) (toReal x)| +
      (AlgebraicRounding.limitTolerance FloatFormat.binary32 : ℝ) / 2 ≤
        toReal (posMaxFinite FloatFormat.binary32)) :
    (isFinite (igammaGradA a x mode) = true ∧
        MixedError (toReal (igammaGradA a x mode))
          (FloatLib.Numerics.igammaGradA (toReal a) (toReal x))
          (unitRoundoffIn FloatFormat.binary32 mode)
          (2 * underflowErrorIn FloatFormat.binary32 mode)) ∧
      (isFinite (igammaGradA a x) = true →
        |toReal (igammaGradA a x) - FloatLib.Numerics.igammaGradA (toReal a) (toReal x)| ≤
          unitRoundoffAt FloatFormat.binary32 *
            |FloatLib.Numerics.igammaGradA (toReal a) (toReal x)| +
              2 * underflowErrorAt FloatFormat.binary32) :=
  ⟨igammaGradA_finite_rounding (by decide) ha hx hpos hnonneg hrange mode,
    abs_toReal_igammaGradA_sub_le a x (by decide) ha hx hpos hnonneg⟩

/-! ## Values -/

/-- `∂P / ∂a` is `-0.43172971` at `(1, 1)`, `-0.13561934` at `(1 / 2, 2)`, `-0.25217540` at
`(5 / 2, 3 / 2)` and `-0.025551998` at `(10, 5)`, each certified. -/
example :
    igammaGradAChecked (single 0x3F800000) (single 0x3F800000) = (single 0xBEDD0BAD, true) ∧
      igammaGradAChecked (single 0x3F000000) (single 0x40000000) = (single 0xBE0ADFCC, true) ∧
      igammaGradAChecked (single 0x40200000) (single 0x3FC00000) = (single 0xBE811D22, true) ∧
      igammaGradAChecked (single 0x41200000) (single 0x40A00000) = (single 0xBCD1526C, true) := by
  decide +kernel

/-- `-2.7761608` at `(0.1, 0.01)`, `-0.0044026432` at `(100, 80)`, `-1.1310081e-10` at `(3, 30)`,
where `P` is next to one, and `-2.3448636e-9` at `(1, 10 ^ -10)`, each certified. -/
example :
    igammaGradAChecked (single 0x3DCCCCCD) (single 0x3C23D70A) = (single 0xC031AC9E, true) ∧
      igammaGradAChecked (single 0x42C80000) (single 0x42A00000) = (single 0xBB90440C, true) ∧
      igammaGradAChecked (single 0x40400000) (single 0x41F00000) = (single 0xAEF8B619, true) ∧
      igammaGradAChecked (single 0x3F800000) (single 0x2EDBE6FF) = (single 0xB1212347, true) := by
  decide +kernel

/-- The directions at `(1, 1)`, where the result is negative, and binary64 at `(1, 1)`,
`(5 / 2, 3 / 2)` and `(10, 5)`. -/
example :
    igammaGradAChecked (single 0x3F800000) (single 0x3F800000) .down =
        (single 0xBEDD0BAE, true) ∧
      igammaGradAChecked (single 0x3F800000) (single 0x3F800000) .up =
        (single 0xBEDD0BAD, true) ∧
      igammaGradAChecked (double 0x3FF0000000000000) (double 0x3FF0000000000000) =
        (double 0xBFDBA175A6F8DC17, true) ∧
      igammaGradAChecked (double 0x4004000000000000) (double 0x3FF8000000000000) =
        (double 0xBFD023A44A6B3640, true) ∧
      igammaGradAChecked (double 0x4024000000000000) (double 0x4014000000000000) =
        (double 0xBF9A2A4D8A3BD35E, true) := by
  decide +kernel

/-- Special values: `+0` at `x = 0` and at `x = +∞`; the default NaN at `a = 0`, at `x = -1` and
at `a = +∞`; and a NaN gives that NaN quieted. -/
example :
    igammaGradA (single 0x3F800000) (single 0x00000000) = single 0x00000000 ∧
      igammaGradA (single 0x3F800000) (single 0x7F800000) = single 0x00000000 ∧
      igammaGradA (single 0x00000000) (single 0x3F800000) = single 0x7FC00000 ∧
      igammaGradA (single 0x3F800000) (single 0xBF800000) = single 0x7FC00000 ∧
      igammaGradA (single 0x7F800000) (single 0x3F800000) = single 0x7FC00000 ∧
      igammaGradA (single 0x7FA00001) (single 0x3F800000) = single 0x7FE00001 := by
  decide +kernel

/-! ## Through binary32 -/

/-- At the sixteen pairs of the words `0x30`, `0x34`, `0x38` and `0x3C` of E4M3, the arguments
`1 / 2`, `3 / 4`, `1` and `3 / 2`, the binary32 result of `igammaGradA` passes
`throughChecked₂`. In E4M3 the result at `(1, 1)` is `-0.4375`, the word nearest to
`-0.4317`. -/
theorem igammaGradA_sixteen_pairs :
    [0x30, 0x34, 0x38, 0x3C].all (fun first => [0x30, 0x34, 0x38, 0x3C].all fun second =>
      throughChecked₂ FloatFormat.e4m3 FloatFormat.binary32 (fun u v => igammaGradAChecked u v)
        (Model.ofNatBits first) (Model.ofNatBits second)) = true ∧
      through₂ FloatFormat.e4m3 FloatFormat.binary32 (fun u v => igammaGradA u v)
        (Model.ofNatBits 0x38) (Model.ofNatBits 0x38) = Model.ofNatBits 0xAE := by
  decide +kernel

/-- In E4M3, `igammaGradA 1 1` computed in binary32 and rounded back is `∂P (1, 1) / ∂a` rounded
once. -/
theorem igammaGradA_one_one_e4m3 :
    RoundsTo FloatFormat.e4m3 .nearest
      (FloatLib.Numerics.igammaGradA ((1 : ℚ) : ℝ) ((1 : ℚ) : ℝ))
      (decide (FloatLib.Numerics.igammaGradA ((1 : ℚ) : ℝ) ((1 : ℚ) : ℝ) < 0))
      (through₂ FloatFormat.e4m3 FloatFormat.binary32 (fun u v => igammaGradA u v)
        (Model.ofNatBits 0x38) (Model.ofNatBits 0x38)) := by
  have ha : toRat? (Model.ofNatBits 0x38 : Model FloatFormat.e4m3) = some 1 := by
    decide +kernel
  exact through_igammaGradA_roundsTo (by decide) (by decide) (by decide) ha ha (by norm_num)
    (by norm_num) (by decide +kernel)

/-! ## `roundoff` -/

/-- `roundoff` has no rule for `Numerics.igammaGradA`. It reads a call of `igammaGradA` from its
rounding bound given as a hypothesis, here in a sum, and the reference is the real function at
the arguments of the call. -/
roundoff mixed theorem igammaGradA_add :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (a x y : Model fmt)
      (hrounding : MixedError (Model.toReal (igammaGradA a x))
        (FloatLib.Numerics.igammaGradA (Model.toReal a) (Model.toReal x))
        (unitRoundoffAt fmt) (2 * underflowErrorAt fmt))
      (hfinite : isFinite (igammaGradA a x) = true)
      (hout : isFinite (Model.add (igammaGradA a x) y) = true) =>
    Model.toReal (Model.add (igammaGradA a x) y)

/-- `igammaGradA_rounding` gives the hypothesis at all finite arguments `a > 0` and `x ≥ 0` with a
finite result. -/
example (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (a x y : Model fmt)
    (ha : isFinite a = true) (hx : isFinite x = true)
    (hpos : 0 < toReal a) (hnonneg : 0 ≤ toReal x)
    (hfinite : isFinite (igammaGradA a x) = true)
    (hout : isFinite (Model.add (igammaGradA a x) y) = true) :
    MixedError (toReal (Model.add (igammaGradA a x) y))
      (FloatLib.Numerics.igammaGradA (toReal a) (toReal x) + toReal y) 0
      (unitRoundoffAt fmt * |FloatLib.Numerics.igammaGradA (toReal a) (toReal x)| +
        2 * underflowErrorAt fmt + halfUlpAt fmt (toReal (igammaGradA a x) + toReal y)) :=
  igammaGradA_add fmt hfmt a x y (igammaGradA_rounding a x hfmt ha hx hpos hnonneg hfinite)
    hfinite hout

-- The theorems and the generated bound rest on the three standard axioms only.
run_cmd do
  for name in [``igammaGradA_add, ``igammaGradA_eq_roundReal, ``igammaGradA_roundsTo,
      ``igammaGradA_finite_rounding, ``igammaGradA_rounding, ``abs_toReal_igammaGradA_sub_le,
      ``Enclosure.converges_igammaGradA, ``hasDerivAt_igamma, ``igammaGradA_eq_exp_mul,
      ``hasSum_integral_rpow_mul_exp_neg, ``through_igammaGradA_roundsTo,
      ``igammaGradA_sixteen_pairs, ``igammaGradA_one_one_e4m3] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.IncompleteGammaGrad
