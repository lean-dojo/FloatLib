/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Operations.FormatOf.Runtime
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Comparison.Runtime
public import FloatLib.Numerics.Exact.RationalRoot.Runtime

import FloatLib.Numerics.Exact.Dyadic.Order
import FloatLib.Numerics.Exact.RationalRoot.Proof

/-!
# The square root with operand and result in different formats

`formatOfSquareRoot` is the formatOf square root of IEEE 754-2019 §5.4.1: the operand may have
any binary format, and the root of its exact value is rounded once into the destination
format, in every rounding direction, with the flags and the ternary value of that rounding. A
square root of a `binary64` value rounded into `binary32` this way has no double rounding,
unlike `cast` after `sqrt`.

The root of a positive operand is located by exact comparisons of squares
(`Numerics.compareRoot`) and rounded by `ComparisonRounding.deliver`. The special cases
are those of `Model.sqrt`: a zero gives the zero of the operand's sign, a negative nonzero
operand and `-∞` are invalid, `+∞` gives `+∞`, and a NaN gives that NaN quieted and converted
into the destination, with `invalid` when it was signaling. A destination without infinities
gives `+∞` as its overflow result (`nativeOverflow`: its NaN, or its largest finite value) with
`overflow` and `inexact`, and a destination without NaNs gives a NaN as `+0` with `invalid`, as
`cast` with `status := true` does.

Compiled code compares the squares as dyadics (`Internal.compareSqrt`,
`formatOfSquareRoot_eq_internal`), so an operand of a format with a wide exponent field builds no
power of two of the size of its exponent. The candidates that the comparisons locate the root
between are values of the destination, powers of two across its exponent range included, so for a
destination with a wide exponent field they are integers as wide as that range.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open Reduction.Internal (Factor)

/--
The ordering of `√value` and `candidate`, for a dyadic `value` with a clear sign: the ordering of
`value * den ^ 2` and `num ^ 2` for a positive `candidate = num / den`, compared as dyadics. It is
`Numerics.compareRoot value.toRat 2` (`compareSqrt_eq_compareRoot`), and it builds no power of two
of the size of the exponent of `value`.
-/
def Internal.compareSqrt (value : Numerics.Dyadic) (candidate : ℚ) : Ordering :=
  if candidate < 0 then .gt
  else if candidate = 0 then
    if value.significand == 0 then .eq else .gt
  else
    cmpDyadic { value with significand := value.significand * candidate.den ^ 2 }
      { negative := false, significand := candidate.num.natAbs ^ 2, exponent := 0 }

/-- On a dyadic with a clear sign, `Internal.compareSqrt` is `Numerics.compareRoot` of its rational
value at degree two. -/
theorem Internal.compareSqrt_eq_compareRoot (value : Numerics.Dyadic)
    (hvalue : value.negative = false) :
    Internal.compareSqrt value = Numerics.compareRoot value.toRat 2 := by
  funext candidate
  have hvalueRat : value.toRat = (value.significand : ℚ) * 2 ^ value.exponent := by
    rcases value with ⟨negative, significand, exponent⟩
    subst hvalue
    rfl
  unfold Internal.compareSqrt
  by_cases hnegative : candidate < 0
  · simp only [hnegative, ite_true, Numerics.compareRoot]
  by_cases hzero : candidate = 0
  · subst hzero
    by_cases hsignificand : value.significand = 0
    · simp [hvalueRat, hsignificand, Numerics.compareRoot]
    · have hpositive : (0 : ℚ) < value.toRat := by
        rw [hvalueRat]
        exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hsignificand) (zpow_pos (by norm_num) _)
      simp [hsignificand, cmp_eq_compare, compare_gt_iff_gt.mpr hpositive, Numerics.compareRoot]
  have hpositive : 0 < candidate := lt_of_le_of_ne (not_lt.mp hnegative) (Ne.symm hzero)
  have hradicand : 0 ≤ value.toRat := by
    rw [hvalueRat]
    positivity
  rw [Numerics.compareRoot_eq_cmp_pow value.toRat 2 candidate hradicand two_ne_zero hpositive]
  simp only [hnegative, hzero, ite_false]
  rw [cmpDyadic_eq_cmpDyadicAligned, cmpDyadicAligned_eq_compare,
    Numerics.Dyadic.compare_eq_compare_toRat, cmp_eq_compare]
  have hden : (0 : ℚ) < (candidate.den : ℚ) ^ 2 := by positivity
  have hnum : ((candidate.num.natAbs ^ 2 : Nat) : ℚ) = candidate ^ 2 * (candidate.den : ℚ) ^ 2 := by
    have hnumPos : 0 < candidate.num := Rat.num_pos.mpr hpositive
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hnumPos),
      ← mul_pow, Rat.mul_den_eq_num]
  have hleft : ({ value with significand := value.significand * candidate.den ^ 2 } :
      Numerics.Dyadic).toRat = value.toRat * (candidate.den : ℚ) ^ 2 := by
    rcases value with ⟨negative, significand, exponent⟩
    subst hvalue
    simp only [hvalueRat, Numerics.Dyadic.toRat_mk_false, Nat.cast_mul, Nat.cast_pow]
    ring
  rw [hleft, Numerics.Dyadic.toRat_mk_false, hnum, zpow_zero, mul_one]
  rcases lt_trichotomy value.toRat (candidate ^ 2) with h | h | h
  · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr (mul_lt_mul_of_pos_right h hden)]
  · rw [h, compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr rfl]
  · rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr (mul_lt_mul_of_pos_right h hden)]

/--
IEEE 754-2019 §5.4.1 formatOf-squareRoot: the square root of the exact value of an operand of
any format, rounded once into `destination` in `mode` (nearest-even by default), with the flags
and the ternary value of that rounding. See the module documentation for the special cases.
-/
def formatOfSquareRoot (destination : FloatFormat) {source : FloatFormat} (x : Model source)
    (mode : IEEERoundingMode := .nearest) : IEEEOutcome destination :=
  match (Factor.ofValue x : Factor destination) with
  | .finite exact =>
      if exact.significand == 0 then
        { value := zero destination (signBit x), status := .clear, ternary := .eq }
      else if exact.negative then outcomeWithInvalid (invalidResult destination) true
      else
        ComparisonRounding.deliver destination
          (Numerics.compareRoot exact.toRat 2) mode
  | .infinity negative =>
      if negative then outcomeWithInvalid (invalidResult destination) true
      else (Factor.infinity false).deliver mode false
  | factor => factor.deliver mode false

/--
`formatOfSquareRoot` as compiled code runs it: the root of a positive finite operand is located with
`Internal.compareSqrt`, which compares as dyadics, so the operand's exponent builds no power of two
of its own size. Other operands take `formatOfSquareRoot`.
-/
@[inline] def Internal.formatOfSquareRoot (destination : FloatFormat) {source : FloatFormat}
    (x : Model source) (mode : IEEERoundingMode) : IEEEOutcome destination :=
  match (Factor.ofValue x : Factor destination) with
  | .finite exact =>
      if exact.significand != 0 && !exact.negative then
        ComparisonRounding.deliver destination (Internal.compareSqrt exact) mode
      else
        Model.formatOfSquareRoot destination x mode
  | _ => Model.formatOfSquareRoot destination x mode

/-- Compiled formatOf square root compares the operand as a dyadic, with the same outcome. -/
@[csimp] theorem formatOfSquareRoot_eq_internal :
    @formatOfSquareRoot = @Internal.formatOfSquareRoot := by
  funext destination source x mode
  unfold Internal.formatOfSquareRoot
  split
  · rename_i exact hexact
    split
    · rename_i hpositive
      have hsignificand : exact.significand ≠ 0 := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hpositive
        exact hpositive.1
      have hnegative : exact.negative = false := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hpositive
        exact hpositive.2
      simp only [formatOfSquareRoot, hexact, beq_iff_eq, hsignificand, hnegative,
        Bool.false_eq_true, ite_false, Internal.compareSqrt_eq_compareRoot exact hnegative]
    · rfl
  · rfl

end Model
end FloatLib.Floats.Formats.BinaryInterchange
