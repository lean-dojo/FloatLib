/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Elementary.ExponentialSum
public import FloatLib.Numerics.Exact.Elementary.Proof

/-!
# Enclosures for Softplus comparisons

When a rational boundary exceeds both zero and the argument, comparing
Softplus with it reduces to comparing a sum of two decaying exponentials
with one. `ladder` encloses that sum with two exponential ladders: binary-grid
enclosures of `64 * 2 ^ n` bits at the first `ElementaryComparison.fastLevels`
levels, relative to the value where those bits cover the size of a tiny
exponential and absolute where they do not, and rational Taylor enclosures after them.
The ladders converge, and rational exponential separation shows that the sum
is not one, so a search along the ladder terminates.
-/

@[expose] public section

namespace FloatLib.Numerics.Softplus

/--
Enclosures of `exp (argument - boundary) + exp (-boundary)`: the sum of the exponential ladders
`ElementaryComparison.expLadder 64` of the two arguments.
-/
def ladder (argument boundary : ℚ) (n : Nat) : RationalInterval :=
  (ElementaryComparison.expLadder 64 (argument - boundary) n).add
    (ElementaryComparison.expLadder 64 (-boundary) n)

/-- The ladder converges to the scaled exponential sum. -/
theorem converges_ladder (argument boundary : ℚ) :
    RationalInterval.Converges (ladder argument boundary)
      (Real.exp ((argument - boundary : ℚ) : ℝ) + Real.exp ((-boundary : ℚ) : ℝ)) :=
  (ElementaryComparison.converges_expLadder 64 (argument - boundary)).add
    (ElementaryComparison.converges_expLadder 64 (-boundary))

/-- Some level of the ladder separates the scaled exponential sum from one. -/
theorem exists_separating (argument boundary : ℚ)
    (hpositive : 0 < boundary) (habove : argument < boundary) :
    ∃ n, Enclosure.Comparison.Separates (ladder argument boundary n) 1 := by
  apply (converges_ladder argument boundary).exists_separates
  have hne := Enclosure.exp_neg_add_exp_neg_ne_ratCast
    (boundary - argument) boundary 1 (sub_pos.mpr habove) hpositive
  simpa only [Rat.cast_sub, Rat.cast_neg, neg_sub] using hne

end FloatLib.Numerics.Softplus
