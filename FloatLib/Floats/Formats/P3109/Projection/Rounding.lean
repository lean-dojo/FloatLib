/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.P3109.Projection.Bridge
public import FloatLib.Floats.Formats.P3109.Projection.Rational.Direction


/-!
# Precision-grid proofs for P3109 projection

Before saturation, P3109 rounds to a binary grid that depends on the descriptor. The encoder needs
the result on that grid, and this module proves it: the width-independent rounding kernel always
produces zero or a finite value that fits the descriptor precision and minimum quantum.
The lower significand is strictly below `2^P`, so even its successor fits the grid's inclusive
bound without renormalization.
`Projection.Bridge` identifies the dyadic result with that rational result, including at zero.
-/

@[expose] public section

open FloatLib.Numerics

namespace FloatLib.Floats.Formats.P3109
namespace Format

/-- Every descriptor-selected quantum is no smaller than the minimum encodable quantum. -/
theorem quantumExponent_lower
    (format : Format) (leading : Int) :
    format.minimumQuantumExponent ≤
      max leading format.minimumNormalExponent -
        Int.ofNat format.precision + 1 := by
  unfold minimumQuantumExponent minimumNormalExponent
  omega

/-- A left shift that keeps the leading bit below the precision stays below `2^P`. This includes a
zero significand, which shifts to zero. -/
theorem shiftLeft_lt_precision
    (format : Format) (significand shift : Nat)
    (hbound :
      significand.log2 + 1 + shift ≤ format.precision) :
    Nat.shiftLeft significand shift <
      2 ^ format.precision := by
  rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
  calc
    significand * 2 ^ shift <
        2 ^ (significand.log2 + 1) * 2 ^ shift :=
      Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos _)
    _ = 2 ^ (significand.log2 + 1 + shift) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ format.precision := Nat.pow_le_pow_right (by decide) hbound

/--
Precision and minimum-quantum bounds on a dyadic record, before finite-range saturation: a zero
significand, or a significand of at most `2^P` at an exponent no finer than the least quantum.
The bound `2^P` admits the carry of an all-ones significand, which the encoder writes in the next
exponent row. Such a record's value lies on the descriptor's precision grid. The predicate fixes
neither the exponent of the row nor any relation to a rounded input.
-/
def FitsPrecisionGrid
    (format : Format) (value : Numerics.Dyadic) : Prop :=
  value.significand = 0 ∨
    (value.significand ≤ 2 ^ format.precision ∧
      format.minimumQuantumExponent ≤ value.exponent)

/-- A rounded significand of at most `2^P` at a quantum no finer than the least quantum lands on
the grid, with a zero significand canonicalized to the zero dyadic. -/
theorem fitsPrecisionGrid_of_rounded (format : Format) (negative : Bool) {rounded : Nat}
    {quantum : Int} (hrounded : rounded ≤ 2 ^ format.precision)
    (hquantum : format.minimumQuantumExponent ≤ quantum) :
    format.FitsPrecisionGrid
      (if rounded = 0 then .zero else ⟨negative, rounded, quantum⟩) := by
  by_cases hzero : rounded = 0
  · simp [hzero, FitsPrecisionGrid]
  · simp [hzero, FitsPrecisionGrid, hrounded, hquantum]

/--
Exact-rational precision rounding always lands on the descriptor's direct-encoding grid.

The proof is uniform in width, precision, signedness, domain, rounding mode, and stochastic bit
width. Every mode chooses one of the two adjacent integer candidates at the same exact quantum.
-/
theorem roundFiniteRatToPrecision_fitsPrecisionGrid
    (format : Format) (mode : RoundingMode) (exact : Rat) :
    format.FitsPrecisionGrid
      (format.roundFiniteRatToPrecision mode exact) := by
  let quantum := RationalRounding.quantum format.precision format.exponentBias exact
  have hfloor : ⌊RationalRounding.scaledMagnitude exact quantum⌋₊ < 2 ^ format.precision := by
    rw [RationalRounding.floor_scaledMagnitude]
    exact RationalRounding.quotientFloor_lt_precision _ _ _ _ exact.den_nz
  rw [roundFiniteRatToPrecision_shape]
  apply format.fitsPrecisionGrid_of_rounded
  · have hupper := (RationalRounding.roundedInteger_bounds mode (exact.num < 0)
      (format.lowerCodeIsEven quantum) (RationalRounding.scaledMagnitude exact quantum)).2
    exact hupper.trans (Nat.succ_le_of_lt hfloor)
  · exact format.quantumExponent_lower _

/--
Precision rounding lands on the descriptor grid for every P3109 rounding mode.

The bound includes the carry significand `2^P`, which the encoder advances to the next exponent
row.
-/
theorem roundFiniteToPrecision_fitsPrecisionGrid
    (format : Format) (mode : RoundingMode)
    (value : Numerics.Dyadic) :
    format.FitsPrecisionGrid
      (format.roundFiniteToPrecision mode value) := by
  rw [roundFiniteToPrecision_eq_rational]
  exact format.roundFiniteRatToPrecision_fitsPrecisionGrid mode value.toRat

end Format
end FloatLib.Floats.Formats.P3109
