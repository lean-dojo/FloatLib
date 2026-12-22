/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.IncompleteBetaThrough
public meta import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.IncompleteBeta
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
* Equal parameters at one half: `I_{1/2} (a, a) = 1 / 2` in every direction, with a certificate,
  at `a = 2 ^ 40` in binary64 and `a = 3 / 2` in binary16, and the theorem in E4M3.
* Whole-number parameters: the exact value against the binomial tail, `I_{1/2} (1, 1) = 1 / 2` in
  every direction, an exact tie that rounds to even, and words in binary64, binary32, binary16
  and E4M3 in every direction, computed independently by an exact rational evaluation of the
  binomial tail and an integer rounding. The theorems hold in E4M3 too, which is not an IEEE
  descriptor, a call at moderate parameters returns within a second, and binary64 takes the
  exact rule up to the size bound `betaincExactBits` and the enclosures past it.
* The bounds that `roundoff` derives, at arguments that are data and at a computed argument.

The kernel evaluates the function at the listed words. A listed certificate makes the word the
real result rounded once, by `betainc_eq_roundReal`, and at the listed whole-number parameters,
which are within the size bound, by `betaincChecked_natCast`.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.IncompleteBeta

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics Model

/-- A binary32 word. -/
def single (bits : Nat) : Model FloatFormat.binary32 := Model.ofNatBits bits

/-- A binary64 word. -/
def double (bits : Nat) : Model FloatFormat.binary64 := Model.ofNatBits bits

/-- A binary16 word. -/
def half (bits : Nat) : Model FloatFormat.binary16 := Model.ofNatBits bits

/-- An E4M3 word. -/
def e4m3 (bits : Nat) : Model FloatFormat.e4m3 := Model.ofNatBits bits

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
round alike, does not hold. E4M3 rounds the exact value itself (`betaincChecked_natCast`), as
the next section shows. -/
example :
    throughChecked₃ FloatFormat.e4m3 FloatFormat.binary32 (fun u v w => betaincChecked u v w)
        (Model.ofNatBits 0x40) (Model.ofNatBits 0x38) (Model.ofNatBits 0x22) = false ∧
      betaincChecked (cast FloatFormat.e4m3 FloatFormat.binary32 (Model.ofNatBits 0x40))
          (cast FloatFormat.e4m3 FloatFormat.binary32 (Model.ofNatBits 0x38))
          (cast FloatFormat.e4m3 FloatFormat.binary32 (Model.ofNatBits 0x22)) =
        (single 0x3CC80000, true) := by
  decide +kernel

/-! ## Equal parameters at one half

`I_{1/2} (a, a) = 1 / 2` for every `a > 0`, by the reflection, and the function delivers the
rational `1 / 2` there before any sum or enclosure.
-/

/-- `I_{1/2} (a, a) = 1 / 2` is `0.5` in every direction, with a certificate: in binary64 at
`a = 2 ^ 40`, where the series of the enclosures has more than `2 ^ 41` terms, and in binary16 at
`a = 3 / 2`, which is not a whole number. -/
example : ∀ mode ∈ IEEERoundingMode.all,
    betaincChecked (double 0x4270000000000000) (double 0x4270000000000000)
        (double 0x3FE0000000000000) mode = (double 0x3FE0000000000000, true) ∧
      betaincChecked (half 0x3E00) (half 0x3E00) (half 0x3800) mode = (half 0x3800, true) := by
  decide +kernel

/-- In E4M3, which is not an IEEE descriptor, and in every direction: `betainc` at `x = 1 / 2` and
equal parameters `p > 0` is `I_{1/2} (p, p)` rounded once, with a certificate. -/
example (a b x : Model FloatFormat.e4m3) (p : ℚ) (ha : toRat? a = some p)
    (hb : toRat? b = some p) (hx : toRat? x = some (1 / 2)) (hp : 0 < p)
    (mode : IEEERoundingMode) :
    betaincChecked a b x mode =
      (roundReal FloatFormat.e4m3 mode (FloatLib.Numerics.betainc p p (1 / 2)), true) :=
  betaincChecked_half ha hb hx hp mode

/-! ## Whole-number parameters

At whole numbers `a ≥ 1` and `b ≥ 1`, while `x ^ (a + b - 1)` has at most `betaincExactBits`
bits, the function delivers the rational `Enclosure.betaincNat a b x` and rounds it once. The
words below come from an exact rational evaluation of the binomial tail
`∑_{a ≤ j < a + b} C(a + b - 1, j) x ^ j (1 - x) ^ (a + b - 1 - j)` and an integer rounding to
each format, outside Lean, in the order of `IEEERoundingMode.all`: `nearest`, `nearestAway`,
`towardZero`, `up`, `down`, `away`.
-/

/-- The binomial tail `∑_{a ≤ j < a + b} C(a + b - 1, j) x ^ j (1 - x) ^ (a + b - 1 - j)`, with the
binomial coefficients from factorials: a closed form of `I_x (a, b)` other than the sum that
`Enclosure.betaincNat` adds. -/
def binomialTail (a b : ℕ) (x : ℚ) : ℚ :=
  ((List.range' a b).map fun j =>
    (((a + b - 1).factorial / (j.factorial * (a + b - 1 - j).factorial) : ℕ) : ℚ) * x ^ j *
      (1 - x) ^ (a + b - 1 - j)).sum

/-- `Enclosure.betaincNat` is the binomial tail at six triples, with `a < b`, `a = b` and `a > b`,
`b = 1`, dyadic and other `x`, and `x` next to one. -/
example :
    [(1, 1, 1 / 2), (2, 3, 1 / 4), (7, 5, 2 / 3), (9, 1, 1 / 3), (13, 13, 1 / 7),
        (6, 4, 1 - 1 / 2 ^ 20)].all
      (fun (a, b, x) => Enclosure.betaincNat a b x == binomialTail a b x) = true := by
  decide +kernel

/-- `I_{1/2} (1, 1) = 1 / 2` is `0.5` in every direction, with a certificate, in binary64, binary32,
binary16 and E4M3. -/
example : ∀ mode ∈ IEEERoundingMode.all,
    betaincChecked (double 0x3FF0000000000000) (double 0x3FF0000000000000)
        (double 0x3FE0000000000000) mode = (double 0x3FE0000000000000, true) ∧
      betaincChecked (single 0x3F800000) (single 0x3F800000) (single 0x3F000000) mode =
        (single 0x3F000000, true) ∧
      betaincChecked (half 0x3C00) (half 0x3C00) (half 0x3800) mode = (half 0x3800, true) ∧
      betaincChecked (e4m3 0x38) (e4m3 0x38) (e4m3 0x30) mode = (e4m3 0x30, true) := by
  decide +kernel

/-- `I_x (2, 1) = x ^ 2` at `x = 1 - 2 ^ -27` is `1 - 2 ^ -26 + 2 ^ -54`, exactly halfway between
the binary64 numbers `0x3FEFFFFFF8000000` and `0x3FEFFFFFF8000001`: to nearest it is the even
one, the first. In E4M3, `I_{5/32} (2, 1) = 25 / 1024` is halfway between `0x0C` and `0x0D`, and
to nearest it is `0x0C`. Each word has a certificate. -/
example :
    IEEERoundingMode.all.map (fun mode => betaincChecked (double 0x4000000000000000)
        (double 0x3FF0000000000000) (double 0x3FEFFFFFFC000000) mode) =
      [0x3FEFFFFFF8000000, 0x3FEFFFFFF8000001, 0x3FEFFFFFF8000000, 0x3FEFFFFFF8000001,
        0x3FEFFFFFF8000000, 0x3FEFFFFFF8000001].map (fun bits => (double bits, true)) ∧
    IEEERoundingMode.all.map (fun mode => betaincChecked (e4m3 0x40) (e4m3 0x38) (e4m3 0x22) mode) =
      [0x0C, 0x0D, 0x0C, 0x0D, 0x0C, 0x0D].map (fun bits => (e4m3 bits, true)) := by
  decide +kernel

/-- Binary64 in every direction: `I_{1/4} (2, 3) = 67 / 256`, a binary64 number, `I_{0.3} (5, 7)`,
and `I_x (3, 4)` at the least positive number, about `2 ^ -3218`, which rounds to `+0` or to the
least positive number. -/
example :
    IEEERoundingMode.all.map (fun mode => betaincChecked (double 0x4000000000000000)
        (double 0x4008000000000000) (double 0x3FD0000000000000) mode) =
      List.replicate 6 (double 0x3FD0C00000000000, true) ∧
    IEEERoundingMode.all.map (fun mode => betaincChecked (double 0x4014000000000000)
        (double 0x401C000000000000) (double 0x3FD3333333333333) mode) =
      [0x3FCAEB42FEC02A75, 0x3FCAEB42FEC02A75, 0x3FCAEB42FEC02A75, 0x3FCAEB42FEC02A76,
        0x3FCAEB42FEC02A75, 0x3FCAEB42FEC02A76].map (fun bits => (double bits, true)) ∧
    IEEERoundingMode.all.map (fun mode => betaincChecked (double 0x4008000000000000)
        (double 0x4010000000000000) (double 0x0000000000000001) mode) =
      [0, 0, 0, 1, 0, 1].map (fun bits => (double bits, true)) := by
  decide +kernel

/-- Binary32 at `I_{0.9} (10, 20)`, just below one, and binary16 at `I_{0.1} (3, 5)`, in every
direction. -/
example :
    IEEERoundingMode.all.map (fun mode => betaincChecked (single 0x41200000) (single 0x41A00000)
        (single 0x3F666666) mode) =
      [0x3F800000, 0x3F800000, 0x3F7FFFFF, 0x3F800000, 0x3F7FFFFF, 0x3F800000].map
        (fun bits => (single bits, true)) ∧
    IEEERoundingMode.all.map (fun mode => betaincChecked (half 0x4200) (half 0x4500)
        (half 0x2E66) mode) =
      [0x2693, 0x2693, 0x2692, 0x2693, 0x2692, 0x2693].map (fun bits => (half bits, true)) := by
  decide +kernel

/-- In E4M3, which is not an IEEE descriptor, and in every direction: `betainc` at whole numbers
`m ≥ 1`, `n ≥ 1` and `0 ≤ r ≤ 1` within the size bound is `I_r (m, n)` rounded once, with a
certificate, and it meets the contract of one rounding. -/
example (a b x : Model FloatFormat.e4m3) (m n : ℕ) (r : ℚ) (ha : toRat? a = some (m : ℚ))
    (hb : toRat? b = some (n : ℚ)) (hx : toRat? x = some r) (hm : 0 < m) (hn : 0 < n)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hbits : RationalPower.powerBits r (m + n - 1) ≤ betaincExactBits) (mode : IEEERoundingMode) :
    betaincChecked a b x mode =
        (roundReal FloatFormat.e4m3 mode (FloatLib.Numerics.betainc m n r), true) ∧
      RoundsTo FloatFormat.e4m3 mode (FloatLib.Numerics.betainc m n r) false (betainc a b x mode) :=
  ⟨betaincChecked_natCast ha hb hx hm hn hr0 hr1 hbits mode,
    betainc_roundsTo_natCast ha hb hx hm hn hr0 hr1 hbits mode⟩

/-- So the E4M3 word `0x0C` is `I_{5/32} (2, 1) = 25 / 1024`, a tie, rounded once to nearest
even. -/
theorem betainc_e4m3_tie :
    roundReal FloatFormat.e4m3 .nearest
      (FloatLib.Numerics.betainc ((2 : ℕ) : ℝ) ((1 : ℕ) : ℝ) ((5 / 32 : ℚ) : ℝ)) = e4m3 0x0C := by
  have h := betaincChecked_natCast (a := e4m3 0x40) (b := e4m3 0x38) (x := e4m3 0x22) (m := 2)
    (n := 1) (r := 5 / 32) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) .nearest
  have hvalue :
      betaincChecked (e4m3 0x40) (e4m3 0x38) (e4m3 0x22) .nearest = (e4m3 0x0C, true) := by
    decide +kernel
  rw [hvalue] at h
  exact (congrArg Prod.fst h).symm

-- A call at moderate whole-number parameters returns within a second: binary64 `betainc` at
-- `(20, 30, 1 / 2)`, whose value is a binary64 number, and at `(40, 60, 0.3)`, in every
-- direction, timed when this module is elaborated.
#eval show IO Unit from do
  for (a, b, x, label) in [(0x4034000000000000, 0x403E000000000000, 0x3FE0000000000000,
      "(20, 30, 1/2)"), (0x4044000000000000, 0x404E000000000000, 0x3FD3333333333333,
      "(40, 60, 0.3)")] do
    for mode in IEEERoundingMode.all do
      let start ← IO.monoMsNow
      let result ← IO.lazyPure fun _ => betaincChecked (double a) (double b) (double x) mode
      let stop ← IO.monoMsNow
      unless result.2 do
        throw <| IO.userError s!"betainc {label} {repr mode} has no certificate"
      if 1000 ≤ stop - start then
        throw <| IO.userError s!"betainc {label} {repr mode} took {stop - start} ms"

/-- Whether `betainc` at three binary64 words takes the rule `rational`, the exact value, and not
the enclosures. The rule is formed and its value is not evaluated. -/
def takesRational (a b x : Model FloatFormat.binary64) : Bool :=
  match ComparisonRounding.Operand.of? a, ComparisonRounding.Operand.of? b,
      ComparisonRounding.Operand.of? x with
  | some a, some b, some x =>
    match betaincRule a b x with
    | .rational _ => true
    | _ => false
  | _, _, _ => false

/-- At `x = 1 / 2`, `RationalPower.powerBits` counts `3 (a + b - 1)` bits for `x ^ (a + b - 1)`:
binary64 `betainc` takes the exact rule at `a = 10922` and `b = 10923`, `65532` bits, and the
enclosures at `a = 10923` and `b = 10924`, `65538` bits, past `betaincExactBits = 2 ^ 16`. -/
example :
    takesRational (double 0x40C5550000000000) (double 0x40C5558000000000)
        (double 0x3FE0000000000000) = true ∧
      takesRational (double 0x40C5558000000000) (double 0x40C5560000000000)
        (double 0x3FE0000000000000) = false := by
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
      ``betainc_e4m3, ``betaincChecked_natCast, ``betainc_roundsTo_natCast,
      ``Enclosure.betaincNat_eq, ``betainc_natCast, ``betainc_e4m3_tie, ``betaincChecked_half,
      ``betainc_half_self] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.IncompleteBeta
