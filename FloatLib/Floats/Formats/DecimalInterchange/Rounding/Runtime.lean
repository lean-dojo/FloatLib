/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import Mathlib.Data.Rat.Floor
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Mode

/-!
# Exact rounding on a decimal coefficient grid

IEEE 754-2019 §4.3 requires five rounding directions for decimal arithmetic. The integer decision
below works on an exact rational magnitude, so `0.15` on the tenths grid is a true midpoint, which
a binary approximation of `0.15` would miss. Format precision, exponent range, and cohort
selection are handled elsewhere.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange

/--
The five IEEE 754-2019 §4.3 decimal rounding-direction attributes, with the constructor names of
the binary `IEEERoundingMode` and the P3109 `RoundingMode`.
-/
inductive RoundingMode where
  /-- roundTiesToEven: the nearer neighbour, ties to the even coefficient. -/
  | nearest
  /-- roundTiesToAway: the nearer neighbour, ties to the larger magnitude. -/
  | nearestAway
  /-- roundTowardZero: the neighbour of smaller magnitude. -/
  | towardZero
  /-- roundTowardPositive: the neighbour toward positive infinity. -/
  | up
  /-- roundTowardNegative: the neighbour toward negative infinity. -/
  | down
  deriving DecidableEq, Repr, Inhabited

namespace RoundingMode

/-- Whether an inexact result should increase in magnitude at a given integer grid point.
For a nonnegative magnitude, `remainder` is its fractional part, in `[0, 1)`. -/
def increment (mode : RoundingMode) (negative : Bool) (lower : Nat)
    (remainder : ℚ) : Bool :=
  match mode with
  | .nearest =>
      decide (1 < 2 * remainder ∨ (2 * remainder = 1 ∧ lower % 2 = 1))
  | .nearestAway => decide (1 ≤ 2 * remainder)
  | .towardZero => false
  | .up => !negative && decide (0 < remainder)
  | .down => negative && decide (0 < remainder)

/-- Round `x.num.toNat / x.den` to an integer coefficient. The flag `negative` selects the
direction in modes `up` and `down`; a negative value of `x` rounds as zero. Each constructor
equation exposes its integer comparison. The compiler replacement is `quotientMagnitude`. -/
def roundMagnitude (mode : RoundingMode) (negative : Bool) (x : ℚ) : Nat :=
  let numerator := x.num.toNat
  let lower := numerator / x.den
  let remainder := numerator % x.den
  let increase := match mode with
    | .nearest =>
        decide (x.den < 2 * remainder ∨ (2 * remainder = x.den ∧ lower % 2 = 1))
    | .nearestAway => decide (x.den ≤ 2 * remainder)
    | .towardZero => false
    | .up => !negative && decide (0 < remainder)
    | .down => negative && decide (0 < remainder)
  if increase then lower + 1 else lower

/-- The member of the binary type of rounding directions with the same direction. -/
def toIEEE : RoundingMode → BinaryInterchange.Model.IEEERoundingMode
  | .nearest => .nearest
  | .nearestAway => .nearestAway
  | .towardZero => .towardZero
  | .up => .up
  | .down => .down

/-- Round the unsigned numerator and positive denominator with the integer quotient kernel. -/
def quotientMagnitude (mode : RoundingMode) (negative : Bool) (x : ℚ) : Nat :=
  Numerics.roundQuotient (mode.toIEEE.magnitudeRounding negative) x.num.toNat x.den

/-- The quotient kernel gives the same coefficient in all five directions. -/
@[csimp] theorem roundMagnitude_eq_quotientMagnitude : roundMagnitude = quotientMagnitude := by
  funext mode negative x
  unfold roundMagnitude quotientMagnitude
  have hd := x.den_nz
  generalize x.num.toNat = n
  generalize x.den = d at hd ⊢
  cases mode <;> cases negative <;>
    simp only [toIEEE, BinaryInterchange.Model.IEEERoundingMode.magnitudeRounding,
      Numerics.roundQuotient_down, Numerics.roundQuotient_nearestEven,
      Numerics.roundQuotientEven_eq_quotient_add, Numerics.nearestEvenRoundsUp,
      Numerics.roundQuotient_nearestAway_eq_div_add _ _ hd, Numerics.roundQuotient_up_eq, hd,
      Bool.decide_or, Bool.decide_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
      beq_iff_eq, ↓reduceIte] <;>
    split_ifs <;> first | rfl | omega

/-- Apply the sign after rounding. Callers keep the sign on its own for signed zero. -/
def roundSigned (mode : RoundingMode) (negative : Bool) (x : ℚ) : ℚ :=
  if negative then -(mode.roundMagnitude negative x : ℚ)
  else mode.roundMagnitude negative x

/-- Rounding on a decimal grid whose quantum is `10 ^ q`. -/
def roundAt (mode : RoundingMode) (negative : Bool) (x : ℚ) (q : Int) : Nat :=
  mode.roundMagnitude negative (x / (10 : ℚ) ^ q)

end RoundingMode

end FloatLib.Floats.Formats.DecimalInterchange

namespace FloatLib.Floats.Formats.DecimalInterchange.RoundingMode

/-- Reconstruct a `RoundingMode` constructor from its constructor index. -/
add_decl_doc ofNat_ctorIdx

end FloatLib.Floats.Formats.DecimalInterchange.RoundingMode
