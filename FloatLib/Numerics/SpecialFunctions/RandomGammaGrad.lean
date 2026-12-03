/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.SpecialFunctions.IncompleteGammaGrad

/-!
# The derivative of a gamma sample in its shape parameter

A sample `x` of the gamma distribution with the shape `a` is a function of `a` at a fixed value
`u = P (a, x)` of the distribution function, and its derivative in `a` is
`-(∂P / ∂a) / (∂P / ∂x)`. `Numerics.randomGammaGrad a x` is that quotient, with Mathlib's `deriv`
for both derivatives of `Numerics.igamma`. For the implicit differentiation argument, see
[*Implicit Reparameterization Gradients*](https://arxiv.org/abs/1805.08498), §3,
by Figurnov, Mohamed and Mnih.

## Main statements

* `randomGammaGrad_eq`: for `0 < a` and `0 < x`, `randomGammaGrad a x = -igammaGradA a x *
  exp (x + (1 - a) log x + lgamma a)`, the form that is evaluated. The derivative in `x` is the
  density `x ^ (a - 1) exp (-x) / Γ a` of the gamma distribution (`hasDerivAt_igamma_right`).
* `randomGammaGrad_zero`: the value at `x = 0` is zero.
-/

@[expose] public section

open Real MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace FloatLib.Numerics

/-- The derivative of a gamma sample in its shape parameter: `-(∂P / ∂a) / (∂P / ∂x)` for the
regularized lower incomplete gamma function `P (a, x)`, with Mathlib's `deriv`. -/
def randomGammaGrad (a x : ℝ) : ℝ :=
  -igammaGradA a x / deriv (fun t : ℝ => igamma a t) x

/-- At `x = 0` the quotient is zero, as its numerator is. -/
@[simp] theorem randomGammaGrad_zero (a : ℝ) : randomGammaGrad a 0 = 0 := by
  rw [randomGammaGrad, igammaGradA_zero, neg_zero, zero_div]

/--
**The derivative of a gamma sample in the form that is evaluated.** For `0 < a` and `0 < x`,
`randomGammaGrad a x = -igammaGradA a x * exp (x + (1 - a) log x + lgamma a)`.
-/
theorem randomGammaGrad_eq {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    randomGammaGrad a x =
      -igammaGradA a x * exp (x + (1 - a) * Real.log x + lgamma a) := by
  have hgamma := Real.Gamma_pos_of_pos ha
  have hexp : exp (x + (1 - a) * Real.log x + lgamma a) =
      exp x * x ^ (1 - a) * Real.Gamma a := by
    rw [Real.exp_add, Real.exp_add, lgamma, Real.exp_log hgamma, Real.rpow_def_of_pos hx,
      mul_comm (Real.log x)]
  have hinverse : x ^ (1 - a) * x ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hx]
    simp
  have hcancel : exp x * exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [randomGammaGrad, (hasDerivAt_igamma_right ha hx).deriv, hexp, div_eq_iff (by positivity)]
  have hproduct : exp x * x ^ (1 - a) * Real.Gamma a * (x ^ (a - 1) * exp (-x) / Real.Gamma a) =
      (exp x * exp (-x)) * (x ^ (1 - a) * x ^ (a - 1)) := by
    field_simp
  rw [mul_assoc, hproduct, hcancel, hinverse]
  ring

end FloatLib.Numerics
