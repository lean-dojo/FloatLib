/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Special.IncompleteGammaGrad
public import FloatLib.Numerics.SpecialFunctions.RandomGammaGrad

/-!
# Enclosures of the derivative of a gamma sample in its shape parameter

`Enclosure.randomGammaGrad a x` are rational enclosures of `Numerics.randomGammaGrad a x` at
rationals `a > 0` and `x > 0`, and they converge (`converges_randomGammaGrad`): the negated
enclosures of `∂P / ∂a` times the image under `exp` of enclosures of the exponent
`x + (1 - a) log x + lgamma a`, a composition of convergent enclosures.
-/

@[expose] public section

namespace FloatLib.Numerics.Enclosure

open Filter RationalInterval
open scoped Topology

/-- For rationals `a > 0` and `x > 0`, enclosures of `x + (1 - a) log x + lgamma a`, the
logarithm of the reciprocal of the gamma density. -/
def randomGammaGradExponent (a x : ℚ) (n : ℕ) : RationalInterval :=
  ((point x).add ((log x n).scale (1 - a))).add (lgamma a n)

/-- For rationals `a > 0` and `x > 0`, enclosures of `Numerics.randomGammaGrad a x`, the
derivative of a gamma sample in its shape parameter (`converges_randomGammaGrad`): the negated
enclosures of `∂P / ∂a` times the image of the exponent under `exp`. -/
def randomGammaGrad (a x : ℚ) (ha : 0 < a) (n : ℕ) : RationalInterval :=
  (igammaGradA a x ha n).neg.mul (expImage (randomGammaGradExponent a x) n)

/--
**The enclosures of the derivative of a gamma sample converge.** At rationals `a > 0` and
`x > 0`, the enclosures `Enclosure.randomGammaGrad a x` contain
`Numerics.randomGammaGrad a x`, and their endpoints tend to it.
-/
theorem converges_randomGammaGrad {a x : ℚ} (ha : 0 < a) (hx : 0 < x) :
    Converges (randomGammaGrad a x ha) (Numerics.randomGammaGrad (a : ℝ) (x : ℝ)) := by
  have hreal : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hxreal : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hpole : ∀ m : ℕ, a ≠ -(m : ℚ) := fun m h => by
    linarith [Nat.cast_nonneg (α := ℚ) m]
  have hexponent : Converges (randomGammaGradExponent a x)
      ((x : ℝ) + (1 - (a : ℝ)) * Real.log (x : ℝ) + Numerics.lgamma (a : ℝ)) := by
    have h := ((Converges.const x).add ((converges_log hx).scale (1 - a))).add
      (converges_lgamma hpole)
    push_cast at h
    exact h
  have h := (converges_igammaGradA ha hx).neg.mul hexponent.exp
  rw [← Numerics.randomGammaGrad_eq hreal hxreal] at h
  exact h

end FloatLib.Numerics.Enclosure
