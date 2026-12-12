/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Elementary.Image
public import FloatLib.Numerics.Enclosure.Special.Bernoulli
public import FloatLib.Numerics.SpecialFunctions.Digamma

/-!
# Rational enclosures of the digamma function

`Enclosure.digamma x precision` encloses `Numerics.digamma x`, the real part of Mathlib's
`Complex.digamma x`, at every rational `x` that is not zero or a negative integer, and the
enclosures converge as the precision grows (`converges_digamma`). They are at most
`10 / 2 ^ precision` wide (`digamma_spec`).

## The method

* The recurrence `ψ (x + N) = ψ x + ∑ i < N, 1 / (x + i)` carries the argument to
  `c = x + N ≥ 2 k`, for the order `k = precision / 5 + 2`.
* There the Euler–Maclaurin formula gives `ψ c` within `4 (2 k - 1)! / (6 c) ^ (2 k)` of
  `log c - 1 / (2 c) - ∑ j < 2 k - 1, B_{j+2} / ((j + 2) c ^ (j + 2))`
  (`Numerics.abs_digamma_sub_le`). The Bernoulli numbers come from `Numerics.bernoulliTable`,
  and `log c` from `Enclosure.logInterval`.

An argument of at least `2 k` needs no step of the recurrence, and a negative argument needs
about `|x|` of them.
-/

@[expose] public section

namespace FloatLib.Numerics.Enclosure

open Filter RationalInterval
open scoped Topology Nat

/-- The sum of a function over a list of the first naturals is its sum over the range. -/
theorem sum_map_range (g : ℕ → ℚ) (m : ℕ) :
    ((List.range m).map g).sum = ∑ j ∈ Finset.range m, g j := by
  rw [← List.sum_toFinset g List.nodup_range]
  congr 1
  ext j
  simp

/-- The Bernoulli corrections `∑ j < m, B_{j+2} / ((j + 2) c ^ (j + 2))` of the digamma function
at `c`. -/
def digammaCorrection (c : ℚ) (m : ℕ) : ℚ :=
  ((List.range m).map fun j =>
    (bernoulliTable (m + 2)).getD (j + 2) 0 / (((j + 2 : ℕ) : ℚ) * c ^ (j + 2))).sum

/-- The corrections, with Mathlib's Bernoulli numbers. -/
theorem digammaCorrection_eq (c : ℚ) (m : ℕ) :
    digammaCorrection c m =
      ∑ j ∈ Finset.range m, bernoulli (j + 2) / ((j : ℚ) + 2) / c ^ (j + 2) := by
  rw [digammaCorrection, sum_map_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [getD_bernoulliTable (by have := Finset.mem_range.mp hj; omega),
    bernoulli_eq_bernoulli'_of_ne_one (by omega), div_div]
  push_cast
  rfl

/-- The sum `∑ i < N, 1 / (x + i)` of the recurrence. -/
def harmonicShift (x : ℚ) (count : ℕ) : ℚ :=
  ((List.range count).map fun i : ℕ => 1 / (x + (i : ℚ))).sum

/-- The sum of the recurrence, as a sum over a range. -/
theorem harmonicShift_eq (x : ℚ) (count : ℕ) :
    harmonicShift x count = ∑ i ∈ Finset.range count, 1 / (x + (i : ℚ)) := by
  rw [harmonicShift, sum_map_range]

/-- The order `k` of the Euler–Maclaurin formula at a precision: `precision / 5 + 2`. -/
def digammaOrder (precision : ℕ) : ℕ :=
  precision / 5 + 2

/-- The number of steps of the recurrence that carry `x` to at least `2 k`. -/
def digammaShift (x : ℚ) (k : ℕ) : ℕ :=
  ⌈(2 * k : ℚ) - x⌉.toNat

/-- The shifted argument is at least `2 k`. -/
theorem two_mul_le_add_digammaShift (x : ℚ) (k : ℕ) :
    (2 * k : ℚ) ≤ x + (digammaShift x k : ℚ) := by
  have hceil : (2 * k : ℚ) - x ≤ (⌈(2 * k : ℚ) - x⌉ : ℚ) := Int.le_ceil _
  have hnat : (⌈(2 * k : ℚ) - x⌉ : ℚ) ≤ ((⌈(2 * k : ℚ) - x⌉.toNat : ℕ) : ℚ) := by
    exact_mod_cast Int.self_le_toNat _
  rw [digammaShift]
  linarith

/-- The bound `4 (2 k - 1)! / (6 c) ^ (2 k)` on the remainder at `c`. -/
def digammaBound (c : ℚ) (k : ℕ) : ℚ :=
  4 * ((2 * k - 1)! : ℚ) / (6 * c) ^ (2 * k)

/--
An enclosure of `ψ x` at the precision `precision`, at every rational `x` that is not zero or a
negative integer: the logarithm of the shifted argument `c`, plus the ball of radius
`digammaBound c k` around `-1 / (2 c)` less the Bernoulli corrections and the sum of the
recurrence.
-/
def digamma (x : ℚ) (precision : ℕ) : RationalInterval :=
  (logInterval (point (x + (digammaShift x (digammaOrder precision) : ℚ))) precision).add
    (around
      (-(1 / (2 * (x + (digammaShift x (digammaOrder precision) : ℚ)))) -
        digammaCorrection (x + (digammaShift x (digammaOrder precision) : ℚ))
          (2 * digammaOrder precision - 1) -
        harmonicShift x (digammaShift x (digammaOrder precision)))
      (digammaBound (x + (digammaShift x (digammaOrder precision) : ℚ)) (digammaOrder precision)))

/-- For `2 k ≤ c`, the remainder bound is at most `4 / 36 ^ k`. -/
private theorem digammaBound_le {c : ℚ} {k : ℕ} (hk : k ≠ 0) (hc : (2 * k : ℚ) ≤ c) :
    digammaBound c k ≤ 4 / 36 ^ k := by
  have hkpos : (0 : ℚ) < 2 * k := by positivity
  have hcpos : 0 < c := hkpos.trans_le hc
  have hfactorial : ((2 * k - 1)! : ℚ) ≤ c ^ (2 * k) := by
    have hnat : (2 * k - 1)! ≤ (2 * k) ^ (2 * k) :=
      (Nat.factorial_le_pow (2 * k - 1)).trans
        ((Nat.pow_le_pow_left (Nat.sub_le _ _) _).trans
          (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)))
    calc ((2 * k - 1)! : ℚ) ≤ ((2 * k : ℕ) : ℚ) ^ (2 * k) := by exact_mod_cast hnat
      _ ≤ c ^ (2 * k) := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hc) _
  rw [digammaBound, mul_pow, pow_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have hsix : ((6 : ℚ) ^ 2) ^ k = 36 ^ k := by norm_num
  rw [hsix]
  have hpower : (0 : ℚ) < 36 ^ k := by positivity
  nlinarith

/-- `2 ^ precision ≤ 36 ^ digammaOrder precision`, so a remainder of `8 / 36 ^ k` at the order
of a precision is at most `8 / 2 ^ precision`. -/
theorem two_pow_le_pow_digammaOrder (precision : ℕ) :
    (2 : ℝ) ^ precision ≤ 36 ^ digammaOrder precision := by
  have hnat : 2 ^ precision ≤ 36 ^ digammaOrder precision := by
    rw [digammaOrder]
    calc 2 ^ precision ≤ 2 ^ (5 * (precision / 5) + 4) :=
          Nat.pow_le_pow_right (by decide) (by omega)
      _ = 32 ^ (precision / 5) * 16 := by
          rw [pow_add, pow_mul]
          norm_num
      _ ≤ 36 ^ (precision / 5) * 36 ^ 2 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by decide)
      _ = 36 ^ (precision / 5 + 2) := (pow_add 36 _ 2).symm
  exact_mod_cast hnat

/--
**The enclosures of `ψ` are sound and narrow.** At a rational `x` that is not zero or a negative
integer, `Enclosure.digamma x precision` contains `Numerics.digamma x`, and it is at most
`10 / 2 ^ precision` wide.
-/
theorem digamma_spec {x : ℚ} (hx : ∀ m : ℕ, x ≠ -(m : ℚ)) (precision : ℕ) :
    (digamma x precision).Contains (Numerics.digamma x) ∧
      ((digamma x precision).hi : ℝ) - (digamma x precision).lo ≤ 10 / 2 ^ precision := by
  have hk : digammaOrder precision ≠ 0 := by
    rw [digammaOrder]
    omega
  have hshift := two_mul_le_add_digammaShift x (digammaOrder precision)
  have hpole : ∀ m : ℕ, (x : ℝ) ≠ -(m : ℝ) := fun m h => hx m (by exact_mod_cast h)
  have hrecurrence := digamma_add_natCast hpole (digammaShift x (digammaOrder precision))
  have hpowers := two_pow_le_pow_digammaOrder precision
  simp only [digamma]
  generalize digammaOrder precision = k at hk hshift hrecurrence hpowers ⊢
  generalize digammaShift x k = count at hshift hrecurrence ⊢
  obtain ⟨c, hcdef⟩ : ∃ c : ℚ, x + (count : ℚ) = c := ⟨_, rfl⟩
  have hcReal : (x : ℝ) + (count : ℝ) = (c : ℝ) := by
    rw [← hcdef]
    push_cast
    rfl
  rw [hcdef] at hshift ⊢
  rw [hcReal] at hrecurrence
  have hkpos : (0 : ℚ) < 2 * (k : ℚ) := by
    have : (0 : ℚ) < (k : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    linarith
  have hc : 0 < c := hkpos.trans_le hshift
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hasymptotic := abs_digamma_sub_le hcpos hk
  have hpi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hbound : 4 * (((2 * k - 1)! : ℕ) : ℝ) / (2 * Real.pi) ^ (2 * k) / (c : ℝ) ^ (2 * k) ≤
      ((digammaBound c k : ℚ) : ℝ) := by
    rw [digammaBound, div_div, ← mul_pow]
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos (mul_pos (by norm_num) hcpos) _)
      (pow_le_pow_left₀ (mul_nonneg (by norm_num) hcpos.le)
        (mul_le_mul_of_nonneg_right hpi hcpos.le) _)
  have hlog := contains_logInterval (interval := point c) hc (contains_point c) precision
  have hlogBounds := logInterval_bounds (interval := point c) hc hc precision
  have hcenter : |Numerics.digamma x - Real.log (c : ℝ) -
      ((-(1 / (2 * c)) - digammaCorrection c (2 * k - 1) - harmonicShift x count : ℚ) : ℝ)| ≤
      ((digammaBound c k : ℚ) : ℝ) := by
    refine le_trans (le_of_eq ?_) (hasymptotic.trans hbound)
    congr 1
    rw [digammaCorrection_eq, harmonicShift_eq]
    push_cast
    rw [hrecurrence]
    ring
  have htotal := contains_add hlog (contains_around hcenter)
  have hvalue : Real.log (c : ℝ) + (Numerics.digamma x - Real.log (c : ℝ)) =
      Numerics.digamma x := by ring
  rw [hvalue] at htotal
  refine ⟨htotal, ?_⟩
  have hradius := Rat.cast_le (K := ℝ).mpr (digammaBound_le hk hshift)
  have hsmall : ((4 / 36 ^ k : ℚ) : ℝ) ≤ 4 / 2 ^ precision := by
    push_cast
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hpowers
  have hlower : Real.log (c : ℝ) - 1 / 2 ^ precision ≤
      (logInterval (point c) precision).lo := hlogBounds.1
  have hupper : ((logInterval (point c) precision).hi : ℝ) ≤
      Real.log (c : ℝ) + 1 / 2 ^ precision := hlogBounds.2
  have hsum : (1 : ℝ) / 2 ^ precision + 1 / 2 ^ precision + 2 * (4 / 2 ^ precision) =
      10 / 2 ^ precision := by ring
  simp only [RationalInterval.add_def, around_def, RationalInterval.lo, RationalInterval.hi]
  push_cast
  linarith

/-- **The enclosures of `ψ` converge.** At every rational `x` that is not zero or a negative
integer, the enclosures `Enclosure.digamma x` contain `Numerics.digamma x`, and their endpoints
tend to it. -/
theorem converges_digamma {x : ℚ} (hx : ∀ m : ℕ, x ≠ -(m : ℚ)) :
    Converges (digamma x) (Numerics.digamma x) :=
  converges_of_width_le 10 (digamma_spec hx)

end FloatLib.Numerics.Enclosure
