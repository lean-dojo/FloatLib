/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Exact.Dyadic.Arithmetic.Runtime
public import FloatLib.Numerics.Exact.Dyadic.Comparison.Proof

/-!
# Rational semantics of exact-dyadic order

`Dyadic` stores a signed natural significand and an integral power of two. Its executable comparison
routines never construct a rational. They align powers of two, compare natural magnitudes, and
account for signs, and this module proves that each of those decisions is the ordering decision
`Dyadic.toRat` makes.

We keep the correctness arguments apart from execution. Field-level comparisons avoid temporary
`Dyadic` records, while format proofs get to use rational inequalities. That the leading-position
comparator agrees with full exponent alignment is proved next to the comparators, in
`Comparison.Runtime`.
-/

@[expose] public section

namespace FloatLib.Numerics
namespace Dyadic

/-! ## Basic rational denotations -/

/-- Canonical exact zero denotes rational zero. -/
@[simp, grind =] theorem zero_toRat : zero.toRat = 0 := by
  simp [toRat, zero, signedSignificand]

/-- The scaled-integer constructor denotes `coefficient * 2 ^ exponent` exactly, for either sign. -/
@[simp, grind =] theorem ofScaledInt_toRat (coefficient : Int) (exponent : Int) :
    (ofScaledInt coefficient exponent).toRat =
      Rat.ofInt coefficient * (2 : Rat) ^ exponent := by
  unfold ofScaledInt toRat signedSignificand
  by_cases hnegative : coefficient < 0
  · simp [hnegative, Int.ofNat_natAbs_of_nonpos hnegative.le]
  · have hnonnegative : 0 ≤ coefficient := Int.not_lt.mp hnegative
    simp [hnegative, Int.ofNat_natAbs_of_nonneg hnonnegative]

/--
A nonzero dyadic whose sign field is clear has a strictly positive rational denotation.

Format-specific exact rounders share this fact when they reduce signed inputs to positive
magnitudes. Keeping it on the common carrier avoids duplicating sign-and-scale arguments in every
radix-two format.
-/
theorem toRat_pos_of_significand_ne_zero
    (value : Dyadic)
    (hsignificand : value.significand ≠ 0)
    (hnegative : value.negative = false) :
    0 < value.toRat := by
  rw [toRat]
  simp only [signedSignificand, hnegative, Bool.false_eq_true, ite_false]
  apply mul_pos
  · have hcast : (0 : Rat) < value.significand := by
      exact_mod_cast Nat.pos_of_ne_zero hsignificand
    exact hcast
  · exact zpow_pos (by norm_num) _

/-- A dyadic has zero rational value exactly when its integer significand is zero. -/
@[simp, grind =] theorem toRat_eq_zero_iff (value : Dyadic) :
    value.toRat = 0 ↔ value.significand = 0 := by
  have hscale : (2 : Rat) ^ value.exponent ≠ 0 :=
    zpow_ne_zero value.exponent (by norm_num)
  cases hnegative : value.negative <;>
    simp [toRat, signedSignificand, hnegative, hscale]

/-- Exact dyadic negation commutes with rational denotation. -/
theorem neg_toRat (value : Dyadic) :
    value.neg.toRat = -value.toRat := by
  cases hnegative : value.negative <;>
    simp [neg, toRat, signedSignificand, hnegative]

/--
A nonzero dyadic whose sign field is set has a strictly negative rational denotation: the sign
reflection of `toRat_pos_of_significand_ne_zero`.
-/
theorem toRat_neg_of_significand_ne_zero
    (value : Dyadic)
    (hsignificand : value.significand ≠ 0)
    (hnegative : value.negative = true) :
    value.toRat < 0 := by
  have hpositive :=
    toRat_pos_of_significand_ne_zero value.neg hsignificand (by simp [hnegative])
  rw [neg_toRat] at hpositive
  exact neg_pos.mp hpositive

/-- Exact dyadic multiplication commutes with rational denotation. -/
theorem mul_toRat (left right : Dyadic) :
    (mul left right).toRat = left.toRat * right.toRat := by
  rw [toRat, toRat, toRat, mul, mulFields,
    zpow_add₀ (by simp : (2 : Rat) ≠ 0)]
  cases hleft : left.negative <;> cases hright : right.negative <;>
    simp only [signedSignificand, xor, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Int.ofNat_eq_natCast, Nat.cast_mul, Rat.ofInt_eq_cast, Int.cast_mul, Int.cast_natCast,
      hleft, hright, Bool.bne_true, Bool.not_false, Int.cast_neg, neg_mul, mul_neg, neg_inj,
      Bool.bne_false, neg_neg] <;> ac_rfl

/-! ## Exponent alignment and comparison -/

private theorem toRat_eq_aligned (value : Dyadic) (commonExponent : Int)
    (hcommon : commonExponent ≤ value.exponent) :
    value.toRat =
      Rat.ofInt
          (if value.negative then
            -Int.ofNat (Nat.shiftLeft value.significand
              (Int.toNat (value.exponent - commonExponent)))
          else
            Int.ofNat (Nat.shiftLeft value.significand
              (Int.toNat (value.exponent - commonExponent)))) *
        (2 : Rat) ^ commonExponent := by
  let shift := Int.toNat (value.exponent - commonExponent)
  have hdifference : value.exponent - commonExponent = (shift : Int) := by
    simpa [shift] using
      (Int.toNat_of_nonneg
        (a := value.exponent - commonExponent)
        (sub_nonneg.mpr hcommon)).symm
  have hexponent : value.exponent = commonExponent + (shift : Int) := by
    omega
  have hsub : commonExponent + (shift : Int) - commonExponent = (shift : Int) := by
    omega
  rw [toRat, hexponent, zpow_add₀ (by simp : (2 : Rat) ≠ 0)]
  cases hnegative : value.negative <;>
    simp only [signedSignificand, hnegative, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast,
      Rat.ofInt_eq_cast, Int.cast_natCast, zpow_natCast, hsub, Int.toNat_natCast,
      Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg, neg_mul, neg_inj] <;>
    ac_rfl

/--
The executable comparator is the ordinary linear-order comparator on rational denotations.

This is the proof boundary that lets format-specific rounders use aligned integers while their
specifications remain stated in mathlib's ordered rational field. Proving the three-way result
once also keeps the strict and equality corollaries below from repeating exponent alignment.
-/
theorem compare_eq_compare_toRat (left right : Dyadic) :
    Dyadic.compare left right = Ord.compare left.toRat right.toRat := by
  unfold Dyadic.compare Dyadic.compareFields
  split
  next hzero =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hzero
    rcases hzero with ⟨hleft, hright⟩
    simp [toRat, signedSignificand, hleft, hright]
  next _ =>
    let commonExponent :=
      if left.exponent ≤ right.exponent then left.exponent else right.exponent
    let leftMagnitude :=
      Nat.shiftLeft left.significand (Int.toNat (left.exponent - commonExponent))
    let rightMagnitude :=
      Nat.shiftLeft right.significand (Int.toNat (right.exponent - commonExponent))
    let leftInt :=
      if left.negative then -Int.ofNat leftMagnitude else Int.ofNat leftMagnitude
    let rightInt :=
      if right.negative then -Int.ofNat rightMagnitude else Int.ofNat rightMagnitude
    have hcommonLeft : commonExponent ≤ left.exponent := by
      simp only [commonExponent]
      split <;> omega
    have hcommonRight : commonExponent ≤ right.exponent := by
      simp only [commonExponent]
      split <;> omega
    have hleftRat :
        left.toRat = Rat.ofInt leftInt * (2 : Rat) ^ commonExponent := by
      simpa [leftInt, leftMagnitude] using
        toRat_eq_aligned left commonExponent hcommonLeft
    have hrightRat :
        right.toRat = Rat.ofInt rightInt * (2 : Rat) ^ commonExponent := by
      simpa [rightInt, rightMagnitude] using
        toRat_eq_aligned right commonExponent hcommonRight
    have hfactor : 0 < (2 : Rat) ^ commonExponent :=
      zpow_pos (by norm_num) _
    change Ord.compare leftInt rightInt = Ord.compare left.toRat right.toRat
    rw [hleftRat, hrightRat, ← cmp_eq_compare, ← cmp_eq_compare, cmp_mul_pos_right hfactor,
      Rat.ofInt_eq_cast, Rat.ofInt_eq_cast, Int.cast_strictMono.cmp_map_eq]

/--
The integer comparator reports `lt` exactly when rational denotation is smaller.
-/
theorem compare_eq_lt_iff (left right : Dyadic) :
    Dyadic.compare left right = .lt ↔ left.toRat < right.toRat := by
  rw [compare_eq_compare_toRat, compare_lt_iff_lt]

/--
The integer comparator reports `gt` exactly when rational denotation is greater.

Keeping both strict directions at the comparator boundary lets nearest-even rounders inspect one
three-way comparison instead of evaluating two independently aligned dyadic comparisons.
-/
theorem compare_eq_gt_iff (left right : Dyadic) :
    Dyadic.compare left right = .gt ↔ right.toRat < left.toRat := by
  rw [compare_eq_compare_toRat, compare_gt_iff_gt]

/-- The integer comparator reports `eq` exactly for equal rational denotations. -/
theorem compare_eq_eq_iff (left right : Dyadic) :
    Dyadic.compare left right = .eq ↔ left.toRat = right.toRat := by
  rw [compare_eq_compare_toRat, compare_eq_iff_eq]

/-!
## Scalable comparison on records

`Comparison.Runtime` proves that the leading-position comparison on fields equals full exponent
alignment. The record form follows, so a rounder that calls `Internal.compareScalable` gets the same
rational order.
-/

/-- Record-based scalable comparison equals ordinary exact-dyadic comparison. -/
theorem Internal.compareScalable_eq_compare (left right : Dyadic) :
    Internal.compareScalable left right = compare left right := by
  unfold Internal.compareScalable
  rw [Internal.compareScalableFields_eq_compareFields, compareFields_eq]

/-! ## Boolean comparison API -/

/-- Boolean strict comparison agrees with rational order. -/
theorem isLess_eq_decide (left right : Dyadic) :
    isLess left right = decide (left.toRat < right.toRat) := by
  apply Bool.eq_iff_iff.mpr
  simp [isLess, compare_eq_lt_iff]

/-- Boolean non-strict comparison agrees with rational order. -/
theorem isLessOrEqual_eq_decide (left right : Dyadic) :
    isLessOrEqual left right = decide (left.toRat ≤ right.toRat) := by
  apply Bool.eq_iff_iff.mpr
  simp [isLessOrEqual, isLess_eq_decide, not_lt]

/-- Boolean numerical equality agrees with equality of exact rational denotations. -/
theorem isEqual_eq_decide (left right : Dyadic) :
    isEqual left right = decide (left.toRat = right.toRat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [isEqual, Bool.and_eq_true, isLessOrEqual_eq_decide,
    decide_eq_true_eq]
  constructor
  · intro hbounds
    exact le_antisymm hbounds.1 hbounds.2
  · intro hequal
    exact ⟨le_of_eq hequal, le_of_eq hequal.symm⟩

/-- Numerical equality is symmetric even when dyadic records are not normalized. -/
theorem isEqual_comm (left right : Dyadic) :
    isEqual left right = isEqual right left := by
  rw [isEqual_eq_decide, isEqual_eq_decide]
  simp only [eq_comm]


end Dyadic
end FloatLib.Numerics
