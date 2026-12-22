/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Comparison.Proof
public import FloatLib.Numerics.Enclosure.Elementary.BinaryGridProof
public import FloatLib.Numerics.Enclosure.Elementary.Convergence
public import FloatLib.Numerics.Enclosure.Elementary.Irrational
public import FloatLib.Numerics.Enclosure.Rational.Converges

/-!
# Termination of adaptive elementary comparison

Each refinement doubles the Taylor degree. A positive rational argument other than `1` has an
irrational logarithm, so the convergent enclosures eventually exclude any rational boundary.
`log 1 = 0` is exactly representable and gets handled before this search. The exponential works the
same way, with `exp 0 = 1` handled up front. The logarithm ladder, binary-grid enclosures before
the series, converges to the logarithm too (`converges_logLadder`).
-/

public section

namespace FloatLib.Numerics.Enclosure

open Filter
open scoped Topology

/-- The logarithm ladder converges to the logarithm, at every number of bits. -/
theorem converges_logLadder (bits : Nat) (x : ℚ) (hx : 0 < x) :
    RationalInterval.Converges (logLadder bits x) (Real.log (x : ℝ)) :=
  ((RationalInterval.Converges.comp_two_pow
    ⟨fun n => contains_log x n hx, tendsto_log_lo x hx, tendsto_log_hi x hx⟩).comp
    (tendsto_sub_atTop_nat Comparison.probeLevels)).prefixed
    fun _ _ => BinaryGrid.contains_logRelative x _ hx

/-- The adaptive exponential comparison terminates away from its exact zero-input case. -/
theorem exists_exp_separating (argument boundary : ℚ) (hnonzero : argument ≠ 0) :
    ∃ n, Comparison.Separates (exp argument (2 ^ n)) boundary :=
  Comparison.exists_separating_two_pow_of_irrational
    (irrational_exp_ratCast argument hnonzero) boundary
    (tendsto_exp_lo argument)
    (tendsto_exp_hi argument)

end FloatLib.Numerics.Enclosure
