/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The logarithm of a sum of two exponentials

`Numerics.logAddExp x y` is `Real.log (Real.exp x + Real.exp y)`, with Mathlib's logarithm and
exponential. Mathlib has no name for it. The name is that of the array libraries.

## Main statements

* `exp_logAddExp`: `exp (logAddExp x y) = exp x + exp y`, and `exp_foldl_logAddExp`: the left
  reduction of a list by `logAddExp` is the logarithm of the sum of all the exponentials.
* `logAddExp_eq_max_add`: `logAddExp x y = max x y + log (1 + exp (-|x - y|))`, the form that
  is evaluated: its exponential is at most one.
* `max_lt_logAddExp`, `logAddExp_le_max_add_log_two`: the value lies in
  `(max x y, max x y + log 2]`.
* `abs_logAddExp_sub_logAddExp_le`: `|logAddExp a b - logAddExp x y| ≤ max |a - x| |b - y|`.
  The function does not amplify the errors of its arguments.
-/

@[expose] public section

noncomputable section

namespace FloatLib.Numerics

/-- The logarithm of a sum of two exponentials, `log (exp x + exp y)`. -/
def logAddExp (x y : ℝ) : ℝ :=
  Real.log (Real.exp x + Real.exp y)

/-- The exponential of `logAddExp x y` is `exp x + exp y`. -/
theorem exp_logAddExp (x y : ℝ) : Real.exp (logAddExp x y) = Real.exp x + Real.exp y :=
  Real.exp_log (by positivity)

/-- The function is symmetric. -/
theorem logAddExp_comm (x y : ℝ) : logAddExp x y = logAddExp y x := by
  rw [logAddExp, logAddExp, add_comm]

/-- A shift of both arguments shifts the value. -/
theorem logAddExp_add_add (x y c : ℝ) : logAddExp (x + c) (y + c) = logAddExp x y + c := by
  rw [logAddExp, logAddExp, Real.exp_add, Real.exp_add, ← add_mul,
    Real.log_mul (by positivity) (Real.exp_pos c).ne', Real.log_exp]

/-- The function is nondecreasing in both arguments. -/
theorem logAddExp_le_logAddExp {a b x y : ℝ} (hx : a ≤ x) (hy : b ≤ y) :
    logAddExp a b ≤ logAddExp x y :=
  Real.log_le_log (by positivity)
    (add_le_add (Real.exp_le_exp.mpr hx) (Real.exp_le_exp.mpr hy))

/--
**The function does not amplify the errors of its arguments.**
`|logAddExp a b - logAddExp x y| ≤ max |a - x| |b - y|`.
-/
theorem abs_logAddExp_sub_logAddExp_le (a b x y : ℝ) :
    |logAddExp a b - logAddExp x y| ≤ max |a - x| |b - y| := by
  have hfirst := abs_le.mp (le_max_left |a - x| |b - y|)
  have hsecond := abs_le.mp (le_max_right |a - x| |b - y|)
  have hupper : logAddExp a b ≤ logAddExp x y + max |a - x| |b - y| := by
    rw [← logAddExp_add_add]
    exact logAddExp_le_logAddExp (by linarith [hfirst.2]) (by linarith [hsecond.2])
  have hlower : logAddExp x y ≤ logAddExp a b + max |a - x| |b - y| := by
    rw [← logAddExp_add_add]
    exact logAddExp_le_logAddExp (by linarith [hfirst.1]) (by linarith [hsecond.1])
  rw [abs_le]
  constructor <;> linarith

/--
**The shifted form.** `logAddExp x y = max x y + log (1 + exp (-|x - y|))`, in which the
exponential is at most one.
-/
theorem logAddExp_eq_max_add (x y : ℝ) :
    logAddExp x y = max x y + Real.log (1 + Real.exp (-|x - y|)) := by
  have hfactor : Real.exp x + Real.exp y =
      Real.exp (max x y) * (1 + Real.exp (-|x - y|)) := by
    rcases le_total x y with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), mul_add, mul_one, ← Real.exp_add,
        show y + - -(x - y) = x by ring, add_comm]
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h), mul_add, mul_one, ← Real.exp_add,
        show x + -(x - y) = y by ring]
  rw [logAddExp, hfactor, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]

/-- The value is above both arguments. -/
theorem max_lt_logAddExp (x y : ℝ) : max x y < logAddExp x y := by
  rw [logAddExp_eq_max_add]
  have hlog : 0 < Real.log (1 + Real.exp (-|x - y|)) :=
    Real.log_pos (by linarith [Real.exp_pos (-|x - y|)])
  linarith

/-- The value is at most `log 2` above the larger argument. -/
theorem logAddExp_le_max_add_log_two (x y : ℝ) : logAddExp x y ≤ max x y + Real.log 2 := by
  rw [logAddExp_eq_max_add]
  have hexp : Real.exp (-|x - y|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have hlog : Real.log (1 + Real.exp (-|x - y|)) ≤ Real.log 2 :=
    Real.log_le_log (by positivity) (by linarith)
  linarith

/-- The left reduction of a list by `logAddExp` is the logarithm of the sum of all the
exponentials. -/
theorem exp_foldl_logAddExp (x : ℝ) (rest : List ℝ) :
    Real.exp (rest.foldl logAddExp x) = Real.exp x + (rest.map Real.exp).sum := by
  induction rest generalizing x with
  | nil => simp
  | cons y rest ih =>
      rw [List.foldl_cons, ih, exp_logAddExp, List.map_cons, List.sum_cons, add_assoc]

end FloatLib.Numerics
