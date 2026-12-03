/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Special.Digamma
public import FloatLib.Numerics.Enclosure.Special.IncompleteGamma
public import FloatLib.Numerics.SpecialFunctions.IncompleteGammaGrad

/-!
# Enclosures of the derivative of the incomplete gamma function in its first argument

`Enclosure.igammaGradA a x` are rational enclosures of `Numerics.igammaGradA a x = ∂P / ∂a` at
rationals `a > 0` and `x > 0`, and they converge (`converges_igammaGradA`).

`∂P / ∂a = P (a, x) (log x - ψ a) - exp (a log x - lgamma a) / a² * ₂F₂ (a, a; a + 1, a + 1; -x)`.
Every part has enclosures already: `P`, the logarithm, the digamma function, the exponential of
an exponent known by enclosures, and the series, which is one of the series family
(`igammaGradSeries`).
-/

@[expose] public section

namespace FloatLib.Numerics.Enclosure

open Filter RationalInterval
open scoped Topology

/-- The series `₂F₂ (a, a; a + 1, a + 1; w) = ∑ w ^ k a² / (k ! (a + k)²)` at `a > 0`, as a
series with rational term ratios, which are at most `1 / 2` from the index `⌈2 |w|⌉` on. -/
def igammaGradSeries (a : ℚ) (ha : 0 < a) (w : ℚ) : RatioSeries :=
  RatioSeries.ofFactorialDecay (hypergeometricRatio [a, a] [a + 1, a + 1] w) |w|
    (abs_hypergeometricRatio_replicate_le ha 2 w)

/-- The enclosures of `igammaGradSeries a w` converge to `₂F₂ (a, a; a + 1, a + 1; w)`. -/
theorem converges_igammaGradSeries {a : ℚ} (ha : 0 < a) (w : ℚ) :
    Converges (igammaGradSeries a ha w).enclosure
      (Numerics.hypergeometric [a, a] [a + 1, a + 1] w) := by
  refine converges_hypergeometric (by simp) (fun q hq m h => ?_) w rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hq
  subst hq
  linarith [Nat.cast_nonneg (α := ℚ) m]

/-- Enclosures of the exponent `a log x - lgamma a` of the factor `x ^ a / Γ a`, for rationals
`a > 0` and `x > 0`. -/
def igammaGradExponent (a x : ℚ) (n : ℕ) : RationalInterval :=
  ((log x n).scale a).sub (lgamma a n)

/-- Enclosures of `∂P / ∂a` at rationals `a > 0` and `x > 0`:
`P (log x - ψ a) - exp (a log x - lgamma a) / a² * ₂F₂ (a, a; a + 1, a + 1; -x)`, each part by
its enclosures. -/
def igammaGradA (a x : ℚ) (ha : 0 < a) (n : ℕ) : RationalInterval :=
  ((igamma a x ha n).mul ((log x n).sub (digamma a n))).sub
    (((expImage (igammaGradExponent a x) n).scale (1 / a ^ 2)).mul
      ((igammaGradSeries a ha (-x)).enclosure n))

/--
**The enclosures of `∂P / ∂a` converge.** At rationals `a > 0` and `x > 0`, the enclosures
`Enclosure.igammaGradA a x` contain `Numerics.igammaGradA a x`, and their endpoints tend to it.
-/
theorem converges_igammaGradA {a x : ℚ} (ha : 0 < a) (hx : 0 < x) :
    Converges (igammaGradA a x ha) (Numerics.igammaGradA (a : ℝ) (x : ℝ)) := by
  have hpole : ∀ m : ℕ, a ≠ -(m : ℚ) := fun m h => by
    linarith [Nat.cast_nonneg (α := ℚ) m]
  have hexponent : Converges (igammaGradExponent a x)
      ((a : ℝ) * Real.log (x : ℝ) - Numerics.lgamma (a : ℝ)) :=
    ((converges_log hx).scale a).sub (converges_lgamma hpole)
  have h := ((converges_igamma ha hx).mul
    ((converges_log hx).sub (converges_digamma hpole))).sub
    ((hexponent.exp.scale (1 / a ^ 2)).mul (converges_igammaGradSeries ha (-x)))
  have hvalue : Numerics.igamma (a : ℝ) (x : ℝ) *
      (Real.log (x : ℝ) - Numerics.digamma (a : ℝ)) -
      ((1 / a ^ 2 : ℚ) : ℝ) *
        Real.exp ((a : ℝ) * Real.log (x : ℝ) - Numerics.lgamma (a : ℝ)) *
        Numerics.hypergeometric [a, a] [a + 1, a + 1] ((-x : ℚ) : ℝ) =
      Numerics.igammaGradA (a : ℝ) (x : ℝ) := by
    rw [Numerics.igammaGradA_eq_exp_mul ha hx]
    push_cast
    ring
  rw [hvalue] at h
  exact h

end FloatLib.Numerics.Enclosure
