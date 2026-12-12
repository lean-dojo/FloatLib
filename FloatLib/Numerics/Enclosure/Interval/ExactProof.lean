/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Interval.Exact.Bridges
public import FloatLib.Numerics.Enclosure.Interval.Hyperbolic -- shake: keep (public reexport)
public import FloatLib.Numerics.Enclosure.Interval.OperationsProof

/-!
# Real containment for exact rational intervals

The `?_eq` identities in `Exact.Bridges` transfer containment from partial arithmetic to exact
addition, negation, subtraction, multiplication, absolute value, powers, reciprocal and division.
For reciprocal and division, the denominator interval must lie strictly on one side of zero.
The other proofs use endpoints directly: nonnegative scaling preserves the endpoint order;
`divAbsLower` bounds `x / y` given a positive lower bound on `|y|`; the hull contains either
input, and membership in the intersection is membership in both. Importing this module also
exposes the hyperbolic interval enclosures from `Interval.Hyperbolic`.
-/

@[expose] public section

namespace FloatLib.Numerics.Interval.Exact

/-- A sum contains the sum of any two members. -/
theorem containsReal_add {I J : Interval ℚ} {x y : ℝ} (hx : I.ContainsReal some x)
    (hy : J.ContainsReal some y) : (add I J).ContainsReal some (x + y) :=
  containsReal_add? .exact (add?_eq I J) hx hy

/-- A negation contains the negation of every member. -/
theorem containsReal_neg {I : Interval ℚ} {x : ℝ} (hx : I.ContainsReal some x) :
    (neg I).ContainsReal some (-x) :=
  containsReal_neg? .exact (neg?_eq I) hx

/-- A difference contains the difference of any two members. -/
theorem containsReal_sub {I J : Interval ℚ} {x y : ℝ} (hx : I.ContainsReal some x)
    (hy : J.ContainsReal some y) : (sub I J).ContainsReal some (x - y) :=
  containsReal_sub? .exact (sub?_eq I J) hx hy

/-- A product contains the product of any two members. -/
theorem containsReal_mul {I J : Interval ℚ} {x y : ℝ} (hx : I.ContainsReal some x)
    (hy : J.ContainsReal some y) : (mul I J).ContainsReal some (x * y) :=
  containsReal_mul? .exact (mul?_eq I J) hx hy

/-- The absolute-value range contains the absolute value of every member. -/
theorem containsReal_abs {I : Interval ℚ} {x : ℝ} (hx : I.ContainsReal some x) :
    (abs I).ContainsReal some |x| :=
  containsReal_abs? .exact (abs?_eq I) hx

/-- The power range contains the `n`th power of every member. -/
theorem containsReal_powNat {I : Interval ℚ} {x : ℝ} (n : ℕ) (hx : I.ContainsReal some x) :
    (powNat I n).ContainsReal some (x ^ n) :=
  containsReal_pow? .exact n (pow?_eq I n) hx

/-- Scaling by a nonnegative factor contains the scaled value of every member. -/
theorem containsReal_scaleNonneg {q : ℚ} {I : Interval ℚ} {x : ℝ} (hq : 0 ≤ q)
    (hx : I.ContainsReal some x) : (scaleNonneg q I).ContainsReal some (q * x) := by
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  rw [containsReal_some_iff] at hx ⊢
  rw [scaleNonneg_lo, scaleNonneg_hi, Rat.cast_mul, Rat.cast_mul]
  exact ⟨mul_le_mul_of_nonneg_left hx.1 hq', mul_le_mul_of_nonneg_left hx.2 hq'⟩

/-- The reciprocal of an interval strictly on one side of zero contains every reciprocal. -/
theorem containsReal_inv {I : Interval ℚ} (h : I.hi < 0 ∨ 0 < I.lo) {x : ℝ}
    (hx : I.ContainsReal some x) : (inv I).ContainsReal some x⁻¹ :=
  containsReal_inv? Internal.rationalOutwardRounding (by rw [inv?_eq, ite_eq_left h]) hx

/-- A quotient by an interval strictly on one side of zero contains the quotient of any two
members. -/
theorem containsReal_div {I J : Interval ℚ} (h : J.hi < 0 ∨ 0 < J.lo) {x y : ℝ}
    (hx : I.ContainsReal some x) (hy : J.ContainsReal some y) :
    (div I J).ContainsReal some (x / y) :=
  containsReal_div? Internal.rationalOutwardRounding (by rw [div?_eq, ite_eq_left h]) hx hy

/-- Every member of `I` has absolute value at most `absMax I`. -/
theorem abs_le_absMax {I : Interval ℚ} {x : ℝ} (hx : I.ContainsReal some x) :
    |x| ≤ (absMax I : ℝ) := by
  rw [containsReal_some_iff] at hx
  rw [absMax_eq, Rat.cast_max, Rat.cast_abs, Rat.cast_abs]
  exact abs_le_max_abs_abs hx.1 hx.2

/-- For `0 < δ`, the symmetric quotient bound contains `x / y` for every member `x` of `I` and
every real `y` with `δ ≤ |y|`. -/
theorem containsReal_divAbsLower {I : Interval ℚ} {δ : ℚ} (hδ : 0 < δ) {x y : ℝ}
    (hx : I.ContainsReal some x) (hy : (δ : ℝ) ≤ |y|) :
    (divAbsLower I δ).ContainsReal some (x / y) := by
  have hquot : |x / y| ≤ ((absMax I / δ : ℚ) : ℝ) := by
    rw [abs_div, Rat.cast_div]
    exact (div_le_div_of_nonneg_right (abs_le_absMax hx) (abs_nonneg y)).trans
      (div_le_div_of_nonneg_left (Rat.cast_nonneg.mpr (absMax_nonneg I)) (Rat.cast_pos.mpr hδ)
        hy)
  rw [containsReal_some_iff, divAbsLower_lo, divAbsLower_hi, Rat.cast_neg]
  exact abs_le.mp hquot

/-- A hull contains every member of either interval. -/
theorem containsReal_hull {I J : Interval ℚ} {x : ℝ}
    (hx : I.ContainsReal some x ∨ J.ContainsReal some x) : (hull I J).ContainsReal some x := by
  simp only [containsReal_some_iff, hull_lo, hull_hi, Rat.cast_min, Rat.cast_max] at hx ⊢
  rcases hx with hx | hx
  · exact ⟨min_le_of_left_le hx.1, le_max_of_le_left hx.2⟩
  · exact ⟨min_le_of_right_le hx.1, le_max_of_le_right hx.2⟩

/-- A real number belongs to the intersection exactly when it belongs to both intervals. -/
theorem containsReal_intersect_iff (I J : Interval ℚ) (x : ℝ) :
    (intersect I J).ContainsReal some x ↔ I.ContainsReal some x ∧ J.ContainsReal some x := by
  simp only [containsReal_some_iff, intersect_lo, intersect_hi, Rat.cast_max, Rat.cast_min,
    max_le_iff, le_min_iff, and_and_and_comm]

/-- An intersection contains every common member of the two intervals. -/
theorem containsReal_intersect {I J : Interval ℚ} {x : ℝ} (hI : I.ContainsReal some x)
    (hJ : J.ContainsReal some x) : (intersect I J).ContainsReal some x :=
  (containsReal_intersect_iff I J x).2 ⟨hI, hJ⟩

end FloatLib.Numerics.Interval.Exact
