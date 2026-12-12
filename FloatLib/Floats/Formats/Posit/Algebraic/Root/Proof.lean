/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Posit.Algebraic.Root.Runtime
public import FloatLib.Floats.Formats.Posit.Rounding.Comparison.Proof
public import FloatLib.Floats.Formats.Posit.Semantics.Exact.Proof
public import FloatLib.Numerics.Exact.RationalRoot.Proof
public import FloatLib.Numerics.SpecialFunctions.SignedRoot

/-!
# Correct rounding of integer posit roots

On nonnegative values, raising to a positive integer power preserves order. So comparing exact
powers gives the same answer as comparing with the real root, and the shared comparator-rounding
theorem turns that into correct rounding. The root-characterization theorem works for any
nonnegative real root, and its real-power corollary provides one for every nonnegative rational
radicand and positive degree.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Posit.Model.RootRounding

/-- Exact power comparison agrees with every rational comparison against a nonnegative root. -/
theorem compareRoot_eq_real (q : Rat) (n : Nat) (x : ℝ)
    (hx : 0 ≤ x) (hn : n ≠ 0) (heq : x ^ n = (q : ℝ)) (candidate : Rat) :
    compareRoot q n candidate = cmp x (candidate : ℝ) :=
  Numerics.compareRoot_eq_cmp q n x hx hn heq candidate

/-- Model-valued exact root rounding agrees with real rounding of a characterized root. -/
theorem round_eq_real (format : Format) (q : Rat) (n : Nat) (x : ℝ)
    (hx : 0 ≤ x) (hn : n ≠ 0) (heq : x ^ n = (q : ℝ)) :
    round format q n = RealRounding.roundPositive format x := by
  exact ComparisonRounding.round_eq_real format _ x
    (compareRoot_eq_real q n x hx hn heq)

/-- For positive degree and nonnegative radicand, exact root rounding rounds `q ^ (1 / n)`. -/
theorem round_eq_rpow (format : Format) (q : Rat) (n : Nat)
    (hq : 0 ≤ q) (hn : n ≠ 0) :
    round format q n =
      RealRounding.roundPositive format ((q : ℝ) ^ (n : ℝ)⁻¹) := by
  have hqReal : 0 ≤ (q : ℝ) := by exact_mod_cast hq
  exact round_eq_real format q n _ (Real.rpow_nonneg hqReal _) hn
    (Real.rpow_inv_natCast_pow hqReal hn)

end FloatLib.Floats.Formats.Posit.Model.RootRounding

namespace FloatLib.Floats.Formats.Posit.Model

variable {format : Format}

/--
Rounding the degree-adjusted radicand of a nonnegative rational rounds its real root once.
Negative degrees invert the radicand before the positive-degree root.
-/
private theorem round_radicand_eq_roundPositive (r : Rat) (degree : Int)
    (hr : 0 ≤ r) (hdegree : degree ≠ 0) :
    RootRounding.round format (if degree < 0 then r⁻¹ else r) degree.natAbs =
      RealRounding.roundPositive format ((r : ℝ) ^ (degree : ℝ)⁻¹) := by
  have hradicand : 0 ≤ (if degree < 0 then r⁻¹ else r : Rat) := by
    split_ifs
    · exact inv_nonneg.mpr hr
    · exact hr
  rw [RootRounding.round_eq_rpow format _ degree.natAbs hradicand
    (Int.natAbs_ne_zero.mpr hdegree), apply_ite (fun x : ℚ => (x : ℝ)),
    Rat.cast_inv, Numerics.rpow_inv_natAbs]

/--
A nonnegative finite integer root rounds the exact real power `q ^ (1 / degree)`.

The degree is nonzero, and a zero radicand also needs a positive degree. Negative degrees
are covered by inverting the exact rational radicand, before any rounding.
-/
theorem rootN_eq_roundPositive (value : Model format) {q : Rat} (degree : Int)
    (hvalue : value.toRat? = some q) (hq : 0 ≤ q) (hdegree : degree ≠ 0)
    (hdomain : q ≠ 0 ∨ 0 < degree) :
    rootN value degree =
      RealRounding.roundPositive format ((q : ℝ) ^ (degree : ℝ)⁻¹) := by
  have hzero : ¬(q = 0 ∧ degree < 0) := by
    rcases hdomain with hq | hdegree
    · exact fun h => hq h.1
    · exact fun h => (not_lt.mpr hdegree.le) h.2
  simp only [rootN, hvalue, ite_eq_right hdegree, ite_eq_right hzero, not_lt.mpr hq,
    false_and, ite_false, abs_of_nonneg hq]
  exact round_radicand_eq_roundPositive q degree hq hdegree

/--
For a negative finite input and odd integer degree, the signed real root is rounded once.

Its magnitude is `(-q) ^ (1 / degree)`. The statement writes out the real branch, negative odd
degrees included, so it doesn't rely on real powers of a negative base.
-/
theorem rootN_eq_neg_roundPositive (value : Model format) {q : Rat} (degree : Int)
    (hvalue : value.toRat? = some q) (hq : q < 0) (hodd : degree % 2 ≠ 0) :
    rootN value degree =
      negate (RealRounding.roundPositive format ((-(q : ℝ)) ^ (degree : ℝ)⁻¹)) := by
  have hdegree : degree ≠ 0 := by
    intro hzero
    exact hodd (by simp [hzero])
  simp only [rootN, hvalue, ite_eq_right hdegree, ne_of_lt hq, false_and, ite_false,
    hodd, and_false, abs_of_neg hq, ite_eq_left hq]
  rw [round_radicand_eq_roundPositive (-q) degree (neg_nonneg.mpr hq.le) hdegree]
  simp

/-- Integer roots propagate NaR for every degree. -/
@[simp] theorem rootN_nar (degree : Int) : rootN (nar format) degree = nar format := by
  simp [rootN]

/-- Degree zero has no defined integer-root operation. -/
@[simp] theorem rootN_degree_zero (value : Model format) : rootN value 0 = nar format := by
  cases hvalue : value.toRat? <;> simp [rootN, hvalue]

/-- Negative-degree roots of zero are not finite real numbers. -/
theorem rootN_zero_of_neg (degree : Int) (hdegree : degree < 0) :
    rootN (zero format) degree = nar format := by
  simp [rootN, hdegree, ne_of_lt hdegree]

/-- Every positive-degree root of zero is zero. -/
theorem rootN_zero_of_pos (degree : Int) (hdegree : 0 < degree) :
    rootN (zero format) degree = zero format := by
  simp only [rootN, toRat?_zero]
  simp only [ne_of_gt hdegree, ↓reduceIte, hdegree.not_gt, and_false, lt_self_iff_false,
    false_and, RootRounding.round, ComparisonRounding.round, ComparisonRounding.roundCode,
    RootRounding.compareRoot, abs_zero, cmp_self_eq_eq, ne_eq, reduceCtorEq, not_false_eq_true]
  rfl

/-- Even-degree roots of a negative finite input are not real. -/
theorem rootN_eq_nar_of_neg_even (value : Model format) {q : Rat} (degree : Int)
    (hvalue : value.toRat? = some q) (hq : q < 0) (heven : degree % 2 = 0) :
    rootN value degree = nar format := by
  simp [rootN, hvalue, hq, heven]

end FloatLib.Floats.Formats.Posit.Model
