/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Tactic.Roundoff.Extension -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Limit.Proof
public import FloatLib.Numerics.Enclosure.Special.IncompleteBeta
public import FloatLib.Numerics.ErrorBound.Algebra
public import FloatLib.Numerics.Exact.RationalPower.Runtime
public import FloatLib.Numerics.MixedError.Basic
public import FloatLib.Tactic.Roundoff.Extension

/-!
# The regularized incomplete beta function

`Model.betainc a b x mode` is the regularized incomplete beta function
`Numerics.betainc a b x = I_x (a, b)`, defined with Mathlib's beta function
`ProbabilityTheory.beta`, for every binary `FloatFormat` and every rounding direction. It is a
function of three operands of `LimitRounding`: the real result is known by the convergent
enclosures `Enclosure.betainc`, and it is rounded once when an enclosure decides the rounding.

For an IEEE descriptor and finite `a > 0`, `b > 0` and `0 ≤ x ≤ 1`:

* `betainc_eq_roundReal`: a certified result (`betaincCertified`) is the real result rounded
  once in the direction `mode`. `betainc_roundsTo` states it as the contract `RoundsTo`.
* `betainc_finite_rounding`: every result, certified or not, is finite and within
  `u |v| + 2 η` of the real result `v`, in every direction.
* `betainc_rounding`, `abs_toReal_betainc_sub_le`, `isFinite_betainc`: those bounds to nearest
  even, in the mixed and the absolute form.

The three are rules of `roundoff`, and `Numerics.betainc_error` and `MixedError.betainc` carry
the errors of the three arguments through the real function, for positive parameters and
`0 < x < 1`: those of `a` and `b` times `betaincShapeSlope`, and that of `x` times a bound of
the density between the computed and the exact `x`.

At `x = 1 / 2` and `a = b > 0` the value is `1 / 2` by the reflection
(`Numerics.betainc_half_self`), and the rule delivers that rational before any sum: for every
binary `FloatFormat` and every direction the result is `I_{1/2} (a, a)` rounded once, with a
certificate (`betaincChecked_half`).

At whole numbers `a ≥ 1` and `b ≥ 1` and `0 < x < 1` the value is a polynomial in `x`
(`Numerics.betainc_natCast`), and the rule delivers the rational `Enclosure.betaincNat a b x`
while `x ^ (a + b - 1)` has at most `betaincExactBits` bits by `RationalPower.powerBits`. That
rational is rounded once, so for every binary `FloatFormat` and every direction, ties to even
included, the result is `I_x (a, b)` rounded once, with a certificate
(`betaincChecked_natCast`), and meets the contract `RoundsTo` (`betainc_roundsTo_natCast`).
Beyond that size the enclosures give the result, as at other parameters. Their cost grows
linearly with the parameters at a fixed `x`, since their series adds more than `2 x b / (1 - x)`
terms (`a` and `1 - x` for `b` and `x` when `x > 1 / 2`): a binary64
`betainc (2^16) (2^16 + 1) (1/2)` takes about six seconds.

Special values: `I_0 (a, b) = +0` and `I_1 (a, b) = 1`. At `a = +∞` and a finite `b > 0` the
result is `+0` for `0 ≤ x < 1` and `1` at `x = 1`, and at `b = +∞` and a finite `a > 0` it is
`1` for `0 < x ≤ 1` and `+0` at `x = 0`: the limits of the function. Every other triple gives
the default NaN: `a ≤ 0`, `b ≤ 0`, `x` outside `[0, 1]`, a negative infinity, or two infinite
operands. A NaN operand gives that NaN quieted.
-/

@[expose] public section

namespace FloatLib.Numerics

/-- For positive `a`, `a₀`, `b`, `b₀` and `x`, `x₀` strictly between `0` and `1`, `I_x (a, b)`
passes on the error of `a` times `betaincShapeSlope a a₀ b`, that of `b` times
`betaincShapeSlope b b₀ a₀`, and that of `x` times a bound of the density between `x` and `x₀`
(the product of the largest values of its two factors there, over `B (a₀, b₀)`), plus the local
error of the result. -/
@[roundoff_rule] theorem betainc_error
    {a b x a₀ b₀ x₀ result firstError secondError thirdError localError : ℝ} (ha : 0 < a)
    (ha₀ : 0 < a₀) (hb : 0 < b) (hb₀ : 0 < b₀) (hx0 : 0 < x) (hx1 : x < 1) (hx0₀ : 0 < x₀)
    (hx1₀ : x₀ < 1) (hfirst : |a - a₀| ≤ firstError) (hsecond : |b - b₀| ≤ secondError)
    (hthird : |x - x₀| ≤ thirdError) (hlocal : |result - betainc a b x| ≤ localError) :
    |result - betainc a₀ b₀ x₀| ≤ betaincShapeSlope a a₀ b * firstError +
        betaincShapeSlope b b₀ a₀ * secondError +
      max (x ^ (a₀ - 1)) (x₀ ^ (a₀ - 1)) * max ((1 - x) ^ (b₀ - 1)) ((1 - x₀) ^ (b₀ - 1)) /
        ProbabilityTheory.beta a₀ b₀ * thirdError + localError :=
  compose_error hlocal ((abs_betainc_sub_betainc_le ha ha₀ hb hb₀ ⟨hx0, hx1⟩ ⟨hx0₀, hx1₀⟩).trans
    (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hfirst (betaincShapeSlope_nonneg ha ha₀ hb))
      (mul_le_mul_of_nonneg_left hsecond (betaincShapeSlope_nonneg hb hb₀ ha₀)))
      (mul_le_mul_of_nonneg_left hthird (div_nonneg (mul_nonneg
        (le_max_of_le_left (Real.rpow_nonneg hx0.le _))
        (le_max_of_le_left (Real.rpow_nonneg (by linarith) _)))
        (ProbabilityTheory.beta_pos ha₀ hb₀).le))))

/-- For positive `a`, `a₀`, `b`, `b₀` and `x`, `x₀` strictly between `0` and `1`, `I_x (a, b)`
turns mixed errors of its three arguments into an absolute error: each bound times its
coefficient in `betainc_error`. -/
@[roundoff_rule] theorem MixedError.betainc {a a₀ ra ea b b₀ rb eb x x₀ rx ex : ℝ}
    (ha : MixedError a a₀ ra ea) (hb : MixedError b b₀ rb eb) (hx : MixedError x x₀ rx ex)
    (hapos : 0 < a) (hapos₀ : 0 < a₀) (hbpos : 0 < b) (hbpos₀ : 0 < b₀) (hx0 : 0 < x)
    (hx1 : x < 1) (hx0₀ : 0 < x₀) (hx1₀ : x₀ < 1) :
    MixedError (Numerics.betainc a b x) (Numerics.betainc a₀ b₀ x₀) 0
      (betaincShapeSlope a a₀ b * (ra * |a₀| + ea) +
          betaincShapeSlope b b₀ a₀ * (rb * |b₀| + eb) +
        max (x ^ (a₀ - 1)) (x₀ ^ (a₀ - 1)) * max ((1 - x) ^ (b₀ - 1)) ((1 - x₀) ^ (b₀ - 1)) /
          ProbabilityTheory.beta a₀ b₀ * (rx * |x₀| + ex)) :=
  MixedError.of_abs_sub_le
    ((abs_betainc_sub_betainc_le hapos hapos₀ hbpos hbpos₀ ⟨hx0, hx1⟩ ⟨hx0₀, hx1₀⟩).trans
      (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left ha.bound (betaincShapeSlope_nonneg hapos hapos₀ hbpos))
        (mul_le_mul_of_nonneg_left hb.bound (betaincShapeSlope_nonneg hbpos hbpos₀ hapos₀)))
        (mul_le_mul_of_nonneg_left hx.bound (div_nonneg (mul_nonneg
          (le_max_of_le_left (Real.rpow_nonneg hx0.le _))
          (le_max_of_le_left (Real.rpow_nonneg (by linarith) _)))
          (ProbabilityTheory.beta_pos hapos₀ hbpos₀).le))))

end FloatLib.Numerics

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics
open ComparisonRounding (Operand)
open LimitRounding (Rule ternary)

variable {fmt : FloatFormat}

/--
The largest size, by `RationalPower.powerBits` of `x ^ (a + b - 1)`, at which `betaincRule`
forms `I_x (a, b)` at whole-number parameters exactly: `2 ^ 16` bits. The value is a polynomial
of degree `a + b - 1` in `x` with integer coefficients, in `[0, 1]`: its denominator divides that
of `x ^ (a + b - 1)` and its numerator is at most its denominator. Its sum has `min a b` terms, so
the bound also bounds the time of a call. In binary64 the longest sums, at `x = 1 / 2` and
`a + b = 21845`, take about 50 ms in Lean's interpreter, and those at `x = 0.3` and
`a + b = 607`, or at the least positive `x` and `a + b = 61`, at most about 3 ms.
-/
def betaincExactBits : Nat := 2 ^ 16

/--
The rules of `I_x (a, b)`: at finite `a > 0` and `b > 0`, `+0` at `x = 0` and `1` at `x = 1`. At
`0 < x < 1`, the rational `1 / 2` at `x = 1 / 2` and `a = b`, the exact rational
`Enclosure.betaincNat a b x` at other whole numbers `a` and `b` while `x ^ (a + b - 1)` has at
most `betaincExactBits` bits by `RationalPower.powerBits`, and the enclosures `Enclosure.betainc`
of `I_x (a, b)` otherwise. At `a = +∞` and a finite `b > 0`, `+0`
for `0 ≤ x < 1` and `1` at `x = 1`. At `b = +∞` and a finite `a > 0`, `1` for `0 < x ≤ 1` and
`+0` at `x = 0`. Every other triple is invalid. From enclosures the result is the real result
rounded once where it is certified, and within the bound of a limit rounding otherwise.
-/
def betaincRule : Operand → Operand → Operand → Rule
  | .finite _ a, .finite _ b, .finite _ x =>
      if ha : 0 < a then
        if hb : 0 < b then
          if hx : 0 < x ∧ x < 1 then
            -- `a = b` as two comparisons, which Lean's kernel decides by evaluating `a` and `b`.
            if x = 1 / 2 ∧ a ≤ b ∧ b ≤ a then .rational (1 / 2)
            else if a.den = 1 ∧ b.den = 1 ∧
                RationalPower.powerBits x (a.num.toNat + b.num.toNat - 1) ≤ betaincExactBits then
              .rational (Enclosure.betaincNat a.num.toNat b.num.toNat x)
            else
              .limit (Enclosure.betainc a b x ha hb hx.1 hx.2)
                ⟨_, Enclosure.converges_betainc ha hb hx.1 hx.2⟩ (some false)
          else if x = 0 then .zero false
          else if x = 1 then .rational 1
          else .invalid
        else .invalid
      else .invalid
  | .infinite negative, .finite _ b, .finite _ x =>
      if negative = false ∧ 0 < b ∧ 0 ≤ x ∧ x < 1 then .zero false
      else if negative = false ∧ 0 < b ∧ x = 1 then .rational 1
      else .invalid
  | .finite _ a, .infinite negative, .finite _ x =>
      if negative = false ∧ 0 < a ∧ 0 < x ∧ x ≤ 1 then .rational 1
      else if negative = false ∧ 0 < a ∧ x = 0 then .zero false
      else .invalid
  | _, _, _ => .invalid

/--
`I_x (a, b)` with its certificate: the value and a flag. For an IEEE descriptor and finite arguments
`a > 0`, `b > 0` and `0 ≤ x ≤ 1`, a true flag makes the value `I_x (a, b)` rounded once
(`betainc_eq_roundReal`). The rules of the special values return `true` too.
-/
def betaincChecked (a b x : Model fmt) (mode : IEEERoundingMode := .nearest) :
    Model fmt × Bool :=
  ternary betaincRule a b x mode

/--
The regularized incomplete beta function `I_x (a, b)` in the direction `mode`: rounded once where
the result is certified, and within the bound of a limit rounding otherwise.

For an IEEE descriptor and finite `a > 0`, `b > 0` and `0 ≤ x ≤ 1`, a certified result is
`Numerics.betainc a b x = (∫₀ˣ t ^ (a - 1) (1 - t) ^ (b - 1) dt) / B (a, b)` rounded once
(`betainc_eq_roundReal`), and every result is finite and within `u |v| + 2 η` of it
(`betainc_finite_rounding`). At `x = 1 / 2` and `a = b > 0` the result is `1 / 2` rounded once,
and at whole numbers `a ≥ 1` and `b ≥ 1`, while `x ^ (a + b - 1)` has at most `betaincExactBits`
bits by `RationalPower.powerBits`, the exact value rounded once, each with a certificate, in every
binary format and direction (`betaincChecked_half`, `betaincChecked_natCast`).
-/
def betainc (a b x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt :=
  (betaincChecked a b x mode).1

/--
The flag of `betaincChecked`: for an IEEE descriptor and finite arguments `a > 0`, `b > 0` and
`0 ≤ x ≤ 1`, `true` makes `betainc a b x mode` `I_x (a, b)` rounded once.
-/
def betaincCertified (a b x : Model fmt) (mode : IEEERoundingMode := .nearest) : Bool :=
  (betaincChecked a b x mode).2

/-- A positive rational with denominator one is the whole number `a.num.toNat`. -/
private theorem natCast_toNat_num {a : ℚ} (ha : 0 < a) (hden : a.den = 1) :
    ((a.num.toNat : ℕ) : ℝ) = (a : ℝ) := by
  have h : ((a.num.toNat : ℕ) : ℚ) = a :=
    calc ((a.num.toNat : ℕ) : ℚ) = ((a.num.toNat : ℤ) : ℚ) := by norm_cast
      _ = (a.num : ℚ) := by rw [Int.toNat_of_nonneg (Rat.num_pos.mpr ha).le]
      _ = a := (Rat.den_eq_one_iff a).mp hden
  exact_mod_cast h

/-- The exact rule of `betaincRule` at whole numbers `a > 0` and `b > 0` and `0 ≤ x ≤ 1` is
`Numerics.betainc a b x`. -/
private theorem betaincNat_toNat_num {a b x : ℚ} (ha : 0 < a) (hb : 0 < b) (hade : a.den = 1)
    (hbde : b.den = 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((Enclosure.betaincNat a.num.toNat b.num.toNat x : ℚ) : ℝ) = Numerics.betainc a b x := by
  rw [Enclosure.betaincNat_eq (Int.lt_toNat.mpr (Rat.num_pos.mpr ha))
    (Int.lt_toNat.mpr (Rat.num_pos.mpr hb)) hx0 hx1, natCast_toNat_num ha hade,
    natCast_toNat_num hb hbde]

/-- At finite operands `a > 0`, `b > 0` and `0 ≤ x ≤ 1` the rule delivers
`Numerics.betainc a b x`. -/
theorem betaincRule_denotes (sa sb sx : Bool) {a b x : ℚ} (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (betaincRule (.finite sa a) (.finite sb b) (.finite sx x)).Denotes
      (Numerics.betainc a b x) := by
  have hareal : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbreal : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  simp only [betaincRule, ha, hb, ↓reduceDIte]
  split_ifs with hinterior hhalf hexact hzero hone
  · obtain ⟨rfl, hab, hba⟩ := hhalf
    obtain rfl := le_antisymm hab hba
    change Numerics.betainc (a : ℝ) (a : ℝ) ((1 / 2 : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ)
    rw [show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num, Numerics.betainc_half_self hareal]
  · exact (betaincNat_toNat_num ha hb hexact.1 hexact.2.1 hx0 hx1).symm
  · have h0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hinterior.1
    have h1 : (x : ℝ) ≤ 1 := by exact_mod_cast hinterior.2.le
    exact ⟨Enclosure.converges_betainc ha hb hinterior.1 hinterior.2,
      AlgebraicRounding.signOf_of_pos (Numerics.betainc_pos hareal hbreal h0 h1)⟩
  · change Numerics.betainc (a : ℝ) (b : ℝ) (x : ℝ) = 0
    rw [hzero, Rat.cast_zero, Numerics.betainc_zero]
  · change Numerics.betainc (a : ℝ) (b : ℝ) (x : ℝ) = ((1 : ℚ) : ℝ)
    rw [hone, Rat.cast_one, Numerics.betainc_one hareal hbreal]
  · exact absurd ⟨lt_of_le_of_ne hx0 (Ne.symm hzero), lt_of_le_of_ne hx1 hone⟩ hinterior

/-- The rule at finite operands `a > 0`, `b > 0` and `0 ≤ x ≤ 1` stays within one in
magnitude. -/
theorem betaincRule_bounded (sa sb sx : Bool) {a b x : ℚ} (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (betaincRule (.finite sa a) (.finite sb b) (.finite sx x)).Bounded 1 := by
  simp only [betaincRule, ha, hb, ↓reduceDIte]
  split_ifs with hinterior hhalf hexact hzero hone
  · change |(1 / 2 : ℚ)| ≤ 1
    norm_num
  · have hvalue := betaincNat_toNat_num ha hb hexact.1 hexact.2.1 hx0 hx1
    have hareal : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hbreal : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hx0real : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx0
    have hx1real : (x : ℝ) ≤ 1 := by exact_mod_cast hx1
    have hlower := Numerics.betainc_nonneg hareal hbreal hx0real hx1real
    have hupper := Numerics.betainc_le_one hareal hbreal hx0real hx1real
    rw [← hvalue] at hlower hupper
    change |Enclosure.betaincNat a.num.toNat b.num.toNat x| ≤ 1
    rw [abs_le]
    exact ⟨by linarith [(by exact_mod_cast hlower :
      (0 : ℚ) ≤ Enclosure.betaincNat a.num.toNat b.num.toNat x)], by exact_mod_cast hupper⟩
  · exact fun n =>
      ⟨by linarith [(Enclosure.betainc_bounds a b x ha hb hinterior.1 hinterior.2 n).1],
        (Enclosure.betainc_bounds a b x ha hb hinterior.1 hinterior.2 n).2⟩
  · trivial
  · change |(1 : ℚ)| ≤ 1
    norm_num
  · exact absurd ⟨lt_of_le_of_ne hx0 (Ne.symm hzero), lt_of_le_of_ne hx1 hone⟩ hinterior

/-- The rule at finite operands `a > 0`, `b > 0` and `0 ≤ x ≤ 1` delivers a positive zero for an
exact zero. -/
theorem zeroSign_betaincRule (sa sb sx : Bool) {a b x : ℚ} (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (betaincRule (.finite sa a) (.finite sb b) (.finite sx x)).zeroSign = false := by
  simp only [betaincRule, ha, hb, ↓reduceDIte]
  split_ifs with hinterior hhalf hexact hzero hone
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd ⟨lt_of_le_of_ne hx0 (Ne.symm hzero), lt_of_le_of_ne hx1 hone⟩ hinterior

/--
**`betainc` at whole-number parameters is correctly rounded, in every format.** For every binary
`FloatFormat`, finite arguments with the exact values `m`, `n` and `0 ≤ r ≤ 1` for whole numbers
`m ≥ 1` and `n ≥ 1` with `r ^ (m + n - 1)` of at most `betaincExactBits` bits by
`RationalPower.powerBits`, and every direction: `betaincChecked` is `I_r (m, n)` rounded once,
with a certificate.
-/
theorem betaincChecked_natCast {a b x : Model fmt} {m n : ℕ} {r : ℚ}
    (ha : toRat? a = some (m : ℚ)) (hb : toRat? b = some (n : ℚ)) (hx : toRat? x = some r)
    (hm : 0 < m) (hn : 0 < n) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hbits : RationalPower.powerBits r (m + n - 1) ≤ betaincExactBits)
    (mode : IEEERoundingMode := .nearest) :
    betaincChecked a b x mode = (roundReal fmt mode (Numerics.betainc m n r), true) := by
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  rw [betaincChecked, LimitRounding.ternary_of_toRat? betaincRule ha hb hx mode]
  simp only [betaincRule, hmq, hnq, ↓reduceDIte, Rat.den_natCast, Rat.num_natCast,
    Int.toNat_natCast, hbits, and_self, ↓reduceIte]
  split_ifs with hinterior hhalf hzero hone
  · obtain ⟨rfl, hmn, hnm⟩ := hhalf
    obtain rfl : m = n := by exact_mod_cast le_antisymm hmn hnm
    change (AlgebraicRounding.roundRat fmt mode _, true) = _
    rw [AlgebraicRounding.roundRat_eq_roundReal, show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num,
      Numerics.betainc_half_self hmreal]
  · change (AlgebraicRounding.roundRat fmt mode _, true) = _
    rw [AlgebraicRounding.roundRat_eq_roundReal, Enclosure.betaincNat_eq hm hn hr0 hr1]
  · change (Model.zero fmt false, true) = _
    rw [hzero, Rat.cast_zero, Numerics.betainc_zero, roundReal_zero]
  · change (AlgebraicRounding.roundRat fmt mode 1, true) = _
    rw [AlgebraicRounding.roundRat_eq_roundReal, hone, Rat.cast_one,
      Numerics.betainc_one hmreal hnreal]
  · exact absurd ⟨lt_of_le_of_ne hr0 (Ne.symm hzero), lt_of_le_of_ne hr1 hone⟩ hinterior

/-- `betainc` at whole-number parameters meets the contract `RoundsTo` of one rounding of
`I_r (m, n)` with a clear sign bit, in every binary format and direction, under the premises of
`betaincChecked_natCast`. -/
theorem betainc_roundsTo_natCast {a b x : Model fmt} {m n : ℕ} {r : ℚ}
    (ha : toRat? a = some (m : ℚ)) (hb : toRat? b = some (n : ℚ)) (hx : toRat? x = some r)
    (hm : 0 < m) (hn : 0 < n) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hbits : RationalPower.powerBits r (m + n - 1) ≤ betaincExactBits)
    (mode : IEEERoundingMode := .nearest) :
    RoundsTo fmt mode (Numerics.betainc m n r) false (betainc a b x mode) := by
  have hnonneg := Numerics.betainc_nonneg (a := (m : ℝ)) (b := (n : ℝ)) (x := (r : ℝ))
    (by exact_mod_cast hm) (by exact_mod_cast hn) (by exact_mod_cast hr0)
    (by exact_mod_cast hr1)
  have h := roundReal_roundsTo_positiveZero (fmt := fmt) mode (Numerics.betainc m n r)
  rw [decide_eq_false (not_lt.mpr hnonneg)] at h
  rwa [betainc, betaincChecked_natCast ha hb hx hm hn hr0 hr1 hbits mode]

/--
**`betainc` at `x = 1 / 2` and equal parameters is correctly rounded, in every format.** For every
binary `FloatFormat`, finite arguments with the exact values `p`, `p` and `1 / 2` for a rational
`p > 0`, and every direction: `betaincChecked` is `I_{1/2} (p, p) = 1 / 2` rounded once, with a
certificate.
-/
theorem betaincChecked_half {a b x : Model fmt} {p : ℚ} (ha : toRat? a = some p)
    (hb : toRat? b = some p) (hx : toRat? x = some (1 / 2)) (hp : 0 < p)
    (mode : IEEERoundingMode := .nearest) :
    betaincChecked a b x mode = (roundReal fmt mode (Numerics.betainc p p (1 / 2)), true) := by
  have hpreal : (0 : ℝ) < p := by exact_mod_cast hp
  rw [betaincChecked, LimitRounding.ternary_of_toRat? betaincRule ha hb hx mode]
  have hinterior : (0 : ℚ) < 1 / 2 ∧ (1 / 2 : ℚ) < 1 := by norm_num
  simp only [betaincRule, hp, hinterior, le_refl, and_self, ↓reduceDIte, ↓reduceIte]
  change (AlgebraicRounding.roundRat fmt mode _, true) = _
  rw [AlgebraicRounding.roundRat_eq_roundReal, Numerics.betainc_half_self hpreal]
  norm_num

/--
**A certified `betainc` is correctly rounded.** For an IEEE descriptor and finite arguments with
the exact values `p > 0`, `q > 0` and `0 ≤ r ≤ 1`, a certified result is `I_r (p, q)` rounded
once in the direction `mode`.
-/
theorem betainc_eq_roundReal (hfmt : fmt.isIEEE = true) {a b x : Model fmt} {p q r : ℚ}
    (ha : toRat? a = some p) (hb : toRat? b = some q) (hx : toRat? x = some r) (hp : 0 < p)
    (hq : 0 < q) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (mode : IEEERoundingMode := .nearest)
    (hcertified : betaincCertified a b x mode = true) :
    betainc a b x mode = roundReal fmt mode (Numerics.betainc p q r) := by
  have h := LimitRounding.ternary_eq_roundReal hfmt ha hb hx
    (betaincRule_denotes (signBit a) (signBit b) (signBit x) hp hq hr0 hr1) mode hcertified
  rw [betainc, betaincChecked, h, zeroSign_betaincRule _ _ _ hp hq hr0 hr1]

/-- A certified `betainc` of finite arguments `a > 0`, `b > 0` and `0 ≤ x ≤ 1` meets the contract
`RoundsTo` of one rounding of `I_r (p, q)`, with a clear sign bit: the value is not negative. -/
theorem betainc_roundsTo (hfmt : fmt.isIEEE = true) {a b x : Model fmt} {p q r : ℚ}
    (ha : toRat? a = some p) (hb : toRat? b = some q) (hx : toRat? x = some r) (hp : 0 < p)
    (hq : 0 < q) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (mode : IEEERoundingMode := .nearest)
    (hcertified : betaincCertified a b x mode = true) :
    RoundsTo fmt mode (Numerics.betainc p q r) false (betainc a b x mode) := by
  have hnonneg := Numerics.betainc_nonneg (a := (p : ℝ)) (b := (q : ℝ)) (x := (r : ℝ))
    (by exact_mod_cast hp) (by exact_mod_cast hq) (by exact_mod_cast hr0)
    (by exact_mod_cast hr1)
  have h := LimitRounding.ternary_roundsTo hfmt ha hb hx
    (betaincRule_denotes (signBit a) (signBit b) (signBit x) hp hq hr0 hr1)
    (Or.inr (zeroSign_betaincRule _ _ _ hp hq hr0 hr1)) mode hcertified
  rwa [decide_eq_false (not_lt.mpr hnonneg)] at h

/-- Finite operands with real values `a > 0`, `b > 0` and `0 ≤ x ≤ 1` have such rational
values. -/
private theorem domain_of_toReal {a b x : Model fmt} {p q r : ℚ} (ha : toRat? a = some p)
    (hb : toRat? b = some q) (hx : toRat? x = some r) (hapos : 0 < toReal a)
    (hbpos : 0 < toReal b) (hx0 : 0 ≤ toReal x) (hx1 : toReal x ≤ 1) :
    0 < p ∧ 0 < q ∧ 0 ≤ r ∧ r ≤ 1 := by
  rw [Algebraic.toReal_of_toRat?_eq_some ha] at hapos
  rw [Algebraic.toReal_of_toRat?_eq_some hb] at hbpos
  rw [Algebraic.toReal_of_toRat?_eq_some hx] at hx0 hx1
  exact ⟨by exact_mod_cast hapos, by exact_mod_cast hbpos, by exact_mod_cast hx0,
    by exact_mod_cast hx1⟩

/--
**Every `betainc` in the domain is finite and accurate.** For an IEEE descriptor, finite
arguments `a > 0`, `b > 0` and `0 ≤ x ≤ 1` and every direction, the result is finite and within
`u |v| + 2 η` of `v = I_x (a, b)`, certified or not.
-/
theorem betainc_finite_rounding (hfmt : fmt.isIEEE = true) {a b x : Model fmt}
    (ha : isFinite a = true) (hb : isFinite b = true) (hx : isFinite x = true)
    (hapos : 0 < toReal a) (hbpos : 0 < toReal b) (hx0 : 0 ≤ toReal x) (hx1 : toReal x ≤ 1)
    (mode : IEEERoundingMode := .nearest) :
    isFinite (betainc a b x mode) = true ∧
      MixedError (toReal (betainc a b x mode))
        (Numerics.betainc (toReal a) (toReal b) (toReal x)) (unitRoundoffIn fmt mode)
        (2 * underflowErrorIn fmt mode) :=
  LimitRounding.ternary_toReal_finite_rounding (F := Numerics.betainc) hfmt mode ha hb hx
    (fun _ _ _ hp hq hr =>
      have hdomain := domain_of_toReal hp hq hr hapos hbpos hx0 hx1
      ⟨betaincRule_denotes _ _ _ hdomain.1 hdomain.2.1 hdomain.2.2.1 hdomain.2.2.2,
        betaincRule_bounded _ _ _ hdomain.1 hdomain.2.1 hdomain.2.2.1 hdomain.2.2.2⟩)
    (by simpa using one_le_toReal_posMaxFinite fmt)

/-- `betainc` of finite arguments `a > 0`, `b > 0` and `0 ≤ x ≤ 1`, to nearest even, is within
`u |v| + 2 η` of `v = I_x (a, b)`, with or without a certificate. -/
@[roundoff_rule] theorem betainc_rounding (a b x : Model fmt) (hfmt : fmt.isIEEE = true)
    (ha : isFinite a = true) (hb : isFinite b = true) (hx : isFinite x = true)
    (hapos : 0 < toReal a) (hbpos : 0 < toReal b) (hx0 : 0 ≤ toReal x) (hx1 : toReal x ≤ 1) :
    MixedError (toReal (betainc a b x)) (Numerics.betainc (toReal a) (toReal b) (toReal x))
      (unitRoundoffAt fmt) (2 * underflowErrorAt fmt) := by
  simpa using (betainc_finite_rounding hfmt ha hb hx hapos hbpos hx0 hx1 .nearest).2

/-- The same bound as an absolute error. -/
@[roundoff_rule] theorem abs_toReal_betainc_sub_le (a b x : Model fmt) (hfmt : fmt.isIEEE = true)
    (ha : isFinite a = true) (hb : isFinite b = true) (hx : isFinite x = true)
    (hapos : 0 < toReal a) (hbpos : 0 < toReal b) (hx0 : 0 ≤ toReal x) (hx1 : toReal x ≤ 1) :
    |toReal (betainc a b x) - Numerics.betainc (toReal a) (toReal b) (toReal x)| ≤
      unitRoundoffAt fmt * |Numerics.betainc (toReal a) (toReal b) (toReal x)| +
        2 * underflowErrorAt fmt :=
  (betainc_rounding a b x hfmt ha hb hx hapos hbpos hx0 hx1).bound

/-- `betainc` of finite arguments `a > 0`, `b > 0` and `0 ≤ x ≤ 1` is finite. -/
@[roundoff_rule] theorem isFinite_betainc (a b x : Model fmt) (hfmt : fmt.isIEEE = true)
    (ha : isFinite a = true) (hb : isFinite b = true) (hx : isFinite x = true)
    (hapos : 0 < toReal a) (hbpos : 0 < toReal b) (hx0 : 0 ≤ toReal x) (hx1 : toReal x ≤ 1) :
    isFinite (betainc a b x) = true :=
  (betainc_finite_rounding hfmt ha hb hx hapos hbpos hx0 hx1 .nearest).1

end Model
end FloatLib.Floats.Formats.BinaryInterchange
