/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Exact.Elementary.Proof
public import FloatLib.Numerics.Exact.Softplus.Runtime

/-!
# Real semantics of the Softplus comparator

Exponentiation and positive scaling preserve the comparison ordering
(`cmp_log_one_add_exp`, `cmp_eq`). The brackets `t < exp t - 1`, and
`exp t - 1 < t / (1 - t)` for `t < 1`, justify the two exponential comparisons
(`bracket?_eq`), the convergence of `ladder` gives the result of the search,
and the remaining branches use the strict lower bounds zero and the argument.
-/

public section

namespace FloatLib.Numerics.Softplus

/-- Dividing the exponentiated comparison by `exp(boundary)` preserves its ordering. -/
theorem cmp_log_one_add_exp (argument boundary : ℝ) :
    cmp (Real.log (1 + Real.exp argument)) boundary =
      cmp (Real.exp (argument - boundary) + Real.exp (-boundary)) 1 := by
  rw [← Real.exp_strictMono.cmp_map_eq, Real.exp_log (by positivity)]
  rw [← cmp_mul_pos_right (Real.exp_pos (-boundary))]
  simp only [add_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    ← sub_eq_add_neg]
  rw [add_comm]

/--
Softplus is below a boundary `b` exactly when `exp (-|x|) < exp (b - max x 0) - 1`: dividing
`1 + exp x` and `exp b` by `exp (max x 0)` leaves one plus `exp (-|x|)` against `exp (b - max x 0)`.
-/
theorem cmp_eq (x b : ℝ) :
    cmp (Real.log (1 + Real.exp x)) b = cmp (Real.exp (-|x|)) (Real.exp (b - max x 0) - 1) := by
  rw [← Real.exp_strictMono.cmp_map_eq, Real.exp_log (by positivity),
    ← cmp_mul_pos_right (Real.exp_pos (-max x 0)),
    ← cmp_add_right (Real.exp (-|x|)) (Real.exp (b - max x 0) - 1) 1, sub_add_cancel]
  congr 1
  · rcases le_total x 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h, neg_neg, neg_zero, Real.exp_zero, mul_one, add_comm]
    · rw [max_eq_left h, abs_of_nonneg h, add_mul, one_mul, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero]
  · rw [← Real.exp_add, sub_eq_add_neg]

/-- What `bracket?` returns is the order of `exp u` and `exp t - 1` for a positive `t`. -/
theorem bracket?_eq {u t : ℚ} {ordering : Ordering} (ht : 0 < t)
    (h : bracket? u t = some ordering) :
    ordering = cmp (Real.exp (u : ℝ)) (Real.exp (t : ℝ) - 1) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hlow : (t : ℝ) < Real.exp t - 1 := by linarith [Real.add_one_lt_exp (ne_of_gt ht')]
  unfold bracket? at h
  split_ifs at h with h1 h2
  · rw [ElementaryComparison.compareExp_eq_real, Ne, cmp_eq_gt_iff, not_lt] at h1
    rw [← Option.some.inj h, eq_comm, cmp_eq_lt_iff]
    linarith
  · obtain ⟨hone, h2⟩ := h2
    have hone' : (t : ℝ) < 1 := by exact_mod_cast hone
    rw [ElementaryComparison.compareExp_eq_real, Ne, cmp_eq_lt_iff, not_lt] at h2
    -- `1 - t < exp (-t)` gives `exp t < 1 / (1 - t)`, so `exp t - 1 < t / (1 - t)`
    have hhigh : Real.exp (t : ℝ) - 1 < t / (1 - t) := by
      have h1 := Real.add_one_lt_exp (show -(t : ℝ) ≠ 0 by linarith)
      have h3 : Real.exp (t : ℝ) * (1 - t) < 1 := by
        have := mul_lt_mul_of_pos_left h1 (Real.exp_pos (t : ℝ))
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero, neg_add_eq_sub] at this
      rw [lt_div_iff₀ (by linarith)]
      nlinarith
    rw [← Option.some.inj h, eq_comm, cmp_eq_gt_iff]
    push_cast at h2
    linarith

/-- The exact rational algorithm returns the real ordering of Softplus at every boundary. -/
theorem compare_eq_real (argument boundary : ℚ) :
    compare argument boundary = cmp (Real.log (1 + Real.exp (argument : ℝ))) (boundary : ℝ) := by
  unfold compare
  split
  · rename_i hpositive
    split
    · rename_i habove
      split
      · rename_i ordering hbracket
        have ht : (0 : ℚ) < boundary - max argument 0 := by
          rcases le_total argument 0 with h | h
          · rw [max_eq_right h, sub_zero]
            exact hpositive
          · rw [max_eq_left h]
            linarith
        rw [bracket?_eq ht hbracket, cmp_eq]
        push_cast
        rfl
      · rw [(converges_ladder argument boundary).compare_eq]
        simpa only [Rat.cast_sub, Rat.cast_neg, Rat.cast_one] using
          (cmp_log_one_add_exp (argument : ℝ) (boundary : ℝ)).symm
    · rename_i habove
      have hle : (boundary : ℝ) ≤ (argument : ℝ) := by exact_mod_cast (le_of_not_gt habove)
      have hlt : (argument : ℝ) < Real.log (1 + Real.exp (argument : ℝ)) :=
        (Real.lt_log_iff_exp_lt (by positivity)).mpr (by linarith)
      have h := hle.trans_lt hlt
      simp [cmp, cmpUsing, h, not_lt_of_ge h.le]
  · rename_i hpositive
    have hle : (boundary : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt hpositive)
    have hlt : 0 < Real.log (1 + Real.exp (argument : ℝ)) :=
      Real.log_pos (by linarith [Real.exp_pos (argument : ℝ)])
    have h := hle.trans_lt hlt
    simp [cmp, cmpUsing, h, not_lt_of_ge h.le]

end FloatLib.Numerics.Softplus
