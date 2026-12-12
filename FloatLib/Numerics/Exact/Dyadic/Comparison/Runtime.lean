/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Exact.Dyadic.Basic

/-!
# Executable exact-dyadic comparison

`compareFields`, `compare` and `compareNonnegativeFields` are defined by aligning both significands
at the smaller exponent, and proofs and kernel reduction use that definition. The alignment takes a
shift as long as the exponent gap, which may be huge, so the `Internal.compareScalable` variants
compare leading binary positions first and shift by no more than a significand width.

Compiled code runs only the leading-position comparison. The `@[csimp]` theorems
`compareFields_eq_compareScalableFields` and
`compareNonnegativeFields_eq_compareScalableNonnegativeFields` replace the two aligned comparators
in every definition compiled after them, here and in each module that imports this one. `compare`
and the Boolean comparisons below are such definitions.

`Comparison.Proof` connects the field-level entry points and normalization tests to the general
comparator, and the rational ordering laws are in `Dyadic.Order`.
-/

@[expose] public section

namespace FloatLib.Numerics
namespace Dyadic

namespace Internal

/--
Compare two nonzero dyadic magnitudes without allocating across the full exponent gap.

Different leading binary positions decide the result immediately. Equal leading positions imply
that exponent alignment shifts by no more than the difference between the two significand
widths, even when the stored exponents themselves are enormous.
-/
@[inline] def compareNonzeroMagnitudes
    (leftSignificand : Nat) (leftExponent : Int)
    (rightSignificand : Nat) (rightExponent : Int) : Ordering :=
  let leftLeading :=
    leftExponent + Int.ofNat leftSignificand.log2
  let rightLeading :=
    rightExponent + Int.ofNat rightSignificand.log2
  if leftLeading < rightLeading then
    .lt
  else if rightLeading < leftLeading then
    .gt
  else if leftExponent ≤ rightExponent then
    Ord.compare leftSignificand
      (Nat.shiftLeft rightSignificand
        (Int.toNat (rightExponent - leftExponent)))
  else
    Ord.compare
      (Nat.shiftLeft leftSignificand
        (Int.toNat (leftExponent - rightExponent)))
      rightSignificand

/--
Compare exact dyadic fields with alignment shifts bounded by significand widths.

Zero and opposite-sign cases need no magnitude comparison. Same-sign nonzero inputs use their
leading binary positions before any bounded alignment.
-/
@[inline] def compareScalableFields
    (leftNegative : Bool) (leftSignificand : Nat) (leftExponent : Int)
    (rightNegative : Bool) (rightSignificand : Nat) (rightExponent : Int) :
    Ordering :=
  if leftSignificand == 0 then
    if rightSignificand == 0 then
      .eq
    else if rightNegative then
      .gt
    else
      .lt
  else if rightSignificand == 0 then
    if leftNegative then .lt else .gt
  else if leftNegative != rightNegative then
    if leftNegative then .lt else .gt
  else
    let magnitude :=
      compareNonzeroMagnitudes leftSignificand leftExponent
        rightSignificand rightExponent
    if leftNegative then magnitude.swap else magnitude

/-- Record-based entry point for exponent-scalable exact-dyadic comparison. -/
@[inline] def compareScalable (left right : Dyadic) : Ordering :=
  compareScalableFields left.negative left.significand left.exponent
    right.negative right.significand right.exponent

/--
Compare two nonnegative significand/exponent pairs with alignment shifts bounded by significand
widths.

A zero significand is below every nonzero one, and two nonzero significands use their leading
binary positions before any bounded alignment.
-/
@[inline] def compareScalableNonnegativeFields
    (leftSignificand : Nat) (leftExponent : Int)
    (rightSignificand : Nat) (rightExponent : Int) : Ordering :=
  if leftSignificand == 0 then
    if rightSignificand == 0 then .eq else .lt
  else if rightSignificand == 0 then
    .gt
  else
    compareNonzeroMagnitudes leftSignificand leftExponent
      rightSignificand rightExponent

end Internal

/--
Compare exact dyadic scalar fields without first allocating either `Dyadic` record.

Format-specific decoders often have the sign, significand, and exponent as separate values already,
and this entry point keeps that flattened representation through exact comparison.

The body aligns both significands at the smaller exponent and is what the kernel reduces. Compiled
code runs `Internal.compareScalableFields` in its place (`compareFields_eq_compareScalableFields`),
so a compiled call shifts by at most a significand width, whatever the exponent gap.
-/
@[inline] def compareFields
    (leftNegative : Bool) (leftSignificand : Nat) (leftExponent : Int)
    (rightNegative : Bool) (rightSignificand : Nat) (rightExponent : Int) :
    Ordering :=
  if leftSignificand == 0 && rightSignificand == 0 then
    .eq
  else
    let commonExponent :=
      if leftExponent ≤ rightExponent then leftExponent else rightExponent
    let leftShift := Int.toNat (leftExponent - commonExponent)
    let rightShift := Int.toNat (rightExponent - commonExponent)
    let leftMagnitude := Nat.shiftLeft leftSignificand leftShift
    let rightMagnitude := Nat.shiftLeft rightSignificand rightShift
    let leftInt :=
      if leftNegative then -Int.ofNat leftMagnitude else Int.ofNat leftMagnitude
    let rightInt :=
      if rightNegative then -Int.ofNat rightMagnitude else Int.ofNat rightMagnitude
    Ord.compare leftInt rightInt

/--
Compare two nonnegative significand/exponent pairs without constructing signed integers.

Posit and unsigned binary rounding spend most comparisons in this domain. Because the common
exponent is always one of the two input exponents, only the significand at the larger exponent
needs shifting.

The body shifts by the exponent gap and is what the kernel reduces. Compiled code runs
`Internal.compareScalableNonnegativeFields` in its place
(`compareNonnegativeFields_eq_compareScalableNonnegativeFields`), so a compiled call shifts by at
most a significand width, whatever the exponent gap.
-/
@[inline] def compareNonnegativeFields
    (leftSignificand : Nat) (leftExponent : Int)
    (rightSignificand : Nat) (rightExponent : Int) : Ordering :=
  if leftSignificand == 0 && rightSignificand == 0 then
    .eq
  else if leftExponent ≤ rightExponent then
    Ord.compare leftSignificand
      (Nat.shiftLeft rightSignificand
        (Int.toNat (rightExponent - leftExponent)))
  else
    Ord.compare
      (Nat.shiftLeft leftSignificand
        (Int.toNat (leftExponent - rightExponent)))
      rightSignificand

/-!
## Compiled code runs the leading-position comparison

The aligned comparators and the leading-position comparators return the same ordering for all
fields. The two `@[csimp]` theorems state this as equations between the functions, which is the
form the compiler replaces by.
-/

/-- A significand lies below every nonzero significand shifted past its leading position. -/
private theorem lt_shiftLeft_of_log2_lt {left right shift : Nat} (hright : right ≠ 0)
    (hleading : left.log2 < right.log2 + shift) : left < Nat.shiftLeft right shift := by
  change left < right <<< shift
  rw [Nat.shiftLeft_eq]
  calc left < 2 ^ (left.log2 + 1) := Nat.lt_log2_self
    _ ≤ 2 ^ (right.log2 + shift) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2 ^ right.log2 * 2 ^ shift := Nat.pow_add ..
    _ ≤ right * 2 ^ shift := Nat.mul_le_mul_right _ (Nat.log2_self_le hright)

/-- A shifted significand stays below every significand whose leading position is higher. -/
private theorem shiftLeft_lt_of_log2_lt {left right shift : Nat} (hright : right ≠ 0)
    (hleading : left.log2 + shift < right.log2) : Nat.shiftLeft left shift < right := by
  change left <<< shift < right
  rw [Nat.shiftLeft_eq]
  calc left * 2 ^ shift < 2 ^ (left.log2 + 1) * 2 ^ shift :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos shift)
    _ = 2 ^ (left.log2 + 1 + shift) := (Nat.pow_add ..).symm
    _ ≤ 2 ^ right.log2 := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ right := Nat.log2_self_le hright

/--
Leading-position magnitude comparison equals ordinary exact nonnegative comparison.

The optimized branch avoids exponent-gap allocation, and this theorem keeps the exact dyadic
comparator as its mathematical specification.
-/
theorem Internal.compareNonzeroMagnitudes_eq_compareNonnegativeFields
    (leftSignificand rightSignificand : Nat)
    (leftExponent rightExponent : Int)
    (hleft : leftSignificand ≠ 0)
    (hright : rightSignificand ≠ 0) :
    Internal.compareNonzeroMagnitudes
        leftSignificand leftExponent rightSignificand rightExponent =
      compareNonnegativeFields
        leftSignificand leftExponent rightSignificand rightExponent := by
  have hzero : (leftSignificand == 0 && rightSignificand == 0) = false := by simp [hleft]
  unfold Internal.compareNonzeroMagnitudes compareNonnegativeFields
  simp only [hzero, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
  by_cases hleftRight :
      leftExponent + (leftSignificand.log2 : Int) <
        rightExponent + (rightSignificand.log2 : Int)
  · simp only [hleftRight, ↓reduceIte]
    split
    · exact (Nat.compare_eq_lt.mpr (lt_shiftLeft_of_log2_lt
        (left := leftSignificand) (shift := (rightExponent - leftExponent).toNat) hright
        (by omega))).symm
    · exact (Nat.compare_eq_lt.mpr (shiftLeft_lt_of_log2_lt
        (left := leftSignificand) (shift := (leftExponent - rightExponent).toNat) hright
        (by omega))).symm
  · simp only [hleftRight, ↓reduceIte]
    by_cases hrightLeft :
        rightExponent + (rightSignificand.log2 : Int) <
          leftExponent + (leftSignificand.log2 : Int)
    · simp only [hrightLeft, ↓reduceIte]
      split
      · exact (Nat.compare_eq_gt.mpr (shiftLeft_lt_of_log2_lt
          (left := rightSignificand) (shift := (rightExponent - leftExponent).toNat) hleft
          (by omega))).symm
      · exact (Nat.compare_eq_gt.mpr (lt_shiftLeft_of_log2_lt
          (left := rightSignificand) (shift := (leftExponent - rightExponent).toNat) hleft
          (by omega))).symm
    · simp only [hrightLeft, ↓reduceIte]

/--
Exponent-scalable nonnegative comparison gives the same result as ordinary exact nonnegative
comparison, for all fields, zero significands included.
-/
theorem Internal.compareScalableNonnegativeFields_eq_compareNonnegativeFields
    (leftSignificand : Nat) (leftExponent : Int)
    (rightSignificand : Nat) (rightExponent : Int) :
    Internal.compareScalableNonnegativeFields
        leftSignificand leftExponent rightSignificand rightExponent =
      compareNonnegativeFields
        leftSignificand leftExponent rightSignificand rightExponent := by
  by_cases hleft : leftSignificand = 0
  · subst hleft
    by_cases hright : rightSignificand = 0
    · subst hright
      simp [Internal.compareScalableNonnegativeFields, compareNonnegativeFields]
    · have hrightBeq : (rightSignificand == 0) = false := by simp [hright]
      unfold Internal.compareScalableNonnegativeFields compareNonnegativeFields
      simp only [hrightBeq, beq_self_eq_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      split
      · exact (Nat.compare_eq_lt.mpr (Nat.shiftLeft_pos_iff.mpr (Nat.pos_of_ne_zero hright))).symm
      · exact (Nat.compare_eq_lt.mpr
          ((Nat.zero_shiftLeft _).trans_lt (Nat.pos_of_ne_zero hright))).symm
  · have hleftBeq : (leftSignificand == 0) = false := by simp [hleft]
    by_cases hright : rightSignificand = 0
    · subst hright
      unfold Internal.compareScalableNonnegativeFields compareNonnegativeFields
      simp only [hleftBeq, beq_self_eq_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      split
      · exact (Nat.compare_eq_gt.mpr
          ((Nat.zero_shiftLeft _).trans_lt (Nat.pos_of_ne_zero hleft))).symm
      · exact (Nat.compare_eq_gt.mpr (Nat.shiftLeft_pos_iff.mpr (Nat.pos_of_ne_zero hleft))).symm
    · have hrightBeq : (rightSignificand == 0) = false := by simp [hright]
      rw [← Internal.compareNonzeroMagnitudes_eq_compareNonnegativeFields _ _ _ _ hleft hright]
      simp only [Internal.compareScalableNonnegativeFields, hleftBeq, hrightBeq,
        Bool.false_eq_true, ↓reduceIte]

/--
Compiled calls of `compareNonnegativeFields` run `Internal.compareScalableNonnegativeFields`: the
two functions are equal.
-/
@[csimp] theorem compareNonnegativeFields_eq_compareScalableNonnegativeFields :
    @compareNonnegativeFields = @Internal.compareScalableNonnegativeFields := by
  funext leftSignificand leftExponent rightSignificand rightExponent
  exact (Internal.compareScalableNonnegativeFields_eq_compareNonnegativeFields ..).symm

/-- Casting two naturals to integers preserves their ordering. -/
private theorem compare_ofNat_ofNat (left right : Nat) :
    Ord.compare (Int.ofNat left) (Int.ofNat right) = Ord.compare left right := by
  cases hcomparison : Ord.compare left right with
  | lt => exact Int.compare_eq_lt.mpr (Int.ofNat_lt.mpr (Nat.compare_eq_lt.mp hcomparison))
  | eq => exact Int.compare_eq_eq.mpr (congrArg Int.ofNat (Nat.compare_eq_eq.mp hcomparison))
  | gt => exact Int.compare_eq_gt.mpr (Int.ofNat_lt.mpr (Nat.compare_eq_gt.mp hcomparison))

/-- Negating two naturals cast to integers reverses their ordering. -/
private theorem compare_neg_ofNat_neg_ofNat (left right : Nat) :
    Ord.compare (-Int.ofNat left) (-Int.ofNat right) = (Ord.compare left right).swap := by
  cases hcomparison : Ord.compare left right with
  | lt =>
      exact Int.compare_eq_gt.mpr
        (Int.neg_lt_neg (Int.ofNat_lt.mpr (Nat.compare_eq_lt.mp hcomparison)))
  | eq =>
      exact Int.compare_eq_eq.mpr
        (congrArg (fun value => -Int.ofNat value) (Nat.compare_eq_eq.mp hcomparison))
  | gt =>
      exact Int.compare_eq_lt.mpr
        (Int.neg_lt_neg (Int.ofNat_lt.mpr (Nat.compare_eq_gt.mp hcomparison)))

/-- The nonnegative comparator is the ordinary exact comparator with both signs cleared. -/
theorem compareNonnegativeFields_eq_compareFields
    (leftSignificand : Nat) (leftExponent : Int)
    (rightSignificand : Nat) (rightExponent : Int) :
    compareNonnegativeFields leftSignificand leftExponent
        rightSignificand rightExponent =
      compareFields false leftSignificand leftExponent
        false rightSignificand rightExponent := by
  unfold compareNonnegativeFields compareFields
  split
  · rfl
  · simp only [Bool.false_eq_true, ite_false]
    split <;> rename_i hexponents
    · simp only [sub_self, Int.toNat_zero]
      let rightMagnitude :=
        Nat.shiftLeft rightSignificand
          (Int.toNat (rightExponent - leftExponent))
      change
        Ord.compare leftSignificand rightMagnitude =
          Ord.compare (Int.ofNat leftSignificand)
            (Int.ofNat rightMagnitude)
      exact (compare_ofNat_ofNat _ _).symm
    · simp only [sub_self, Int.toNat_zero]
      let leftMagnitude :=
        Nat.shiftLeft leftSignificand
          (Int.toNat (leftExponent - rightExponent))
      change
        Ord.compare leftMagnitude rightSignificand =
          Ord.compare (Int.ofNat leftMagnitude)
            (Int.ofNat rightSignificand)
      exact (compare_ofNat_ofNat _ _).symm

/-- With both signs set, the exact comparator reverses the nonnegative comparator. -/
private theorem compareFields_negative_eq_swap
    (leftSignificand : Nat) (leftExponent : Int)
    (rightSignificand : Nat) (rightExponent : Int) :
    compareFields true leftSignificand leftExponent
        true rightSignificand rightExponent =
      (compareNonnegativeFields leftSignificand leftExponent
        rightSignificand rightExponent).swap := by
  unfold compareNonnegativeFields compareFields
  split
  · rfl
  · simp only [ite_true]
    split <;> rename_i hexponents
    · simp only [sub_self, Int.toNat_zero]
      exact compare_neg_ofNat_neg_ofNat _ _
    · simp only [sub_self, Int.toNat_zero]
      exact compare_neg_ofNat_neg_ofNat _ _

/--
Exponent-scalable field comparison gives the same result as ordinary exact-dyadic comparison.

Kernels can use this equality to justify comparisons over large exponent ranges without
materializing an integer whose width is the exponent gap.
-/
theorem Internal.compareScalableFields_eq_compareFields
    (leftNegative : Bool) (leftSignificand : Nat) (leftExponent : Int)
    (rightNegative : Bool) (rightSignificand : Nat) (rightExponent : Int) :
    Internal.compareScalableFields
        leftNegative leftSignificand leftExponent
        rightNegative rightSignificand rightExponent =
      compareFields
        leftNegative leftSignificand leftExponent
        rightNegative rightSignificand rightExponent := by
  by_cases hleft : leftSignificand = 0
  · subst hleft
    by_cases hright : rightSignificand = 0
    · subst hright
      simp [Internal.compareScalableFields, compareFields]
    · have hrightBeq : (rightSignificand == 0) = false := by simp [hright]
      simp only [Internal.compareScalableFields, compareFields, hrightBeq, beq_self_eq_true,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
      generalize (if leftExponent ≤ rightExponent then leftExponent else rightExponent) = common
      have hleftZero := Nat.zero_shiftLeft (leftExponent - common).toNat
      have hrightPos : 0 < Nat.shiftLeft rightSignificand (rightExponent - common).toNat :=
        Nat.shiftLeft_pos_iff.mpr (Nat.pos_of_ne_zero hright)
      change Nat.shiftLeft 0 _ = 0 at hleftZero
      cases leftNegative <;> cases rightNegative <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;>
        first
        | exact (Int.compare_eq_lt.mpr (by omega)).symm
        | exact (Int.compare_eq_gt.mpr (by omega)).symm
  · have hleftBeq : (leftSignificand == 0) = false := by simp [hleft]
    by_cases hright : rightSignificand = 0
    · subst hright
      simp only [Internal.compareScalableFields, compareFields, hleftBeq, beq_self_eq_true,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
      generalize (if leftExponent ≤ rightExponent then leftExponent else rightExponent) = common
      have hleftPos : 0 < Nat.shiftLeft leftSignificand (leftExponent - common).toNat :=
        Nat.shiftLeft_pos_iff.mpr (Nat.pos_of_ne_zero hleft)
      have hrightZero := Nat.zero_shiftLeft (rightExponent - common).toNat
      change Nat.shiftLeft 0 _ = 0 at hrightZero
      cases leftNegative <;> cases rightNegative <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;>
        first
        | exact (Int.compare_eq_lt.mpr (by omega)).symm
        | exact (Int.compare_eq_gt.mpr (by omega)).symm
    · have hrightBeq : (rightSignificand == 0) = false := by simp [hright]
      have hmagnitude :=
        Internal.compareNonzeroMagnitudes_eq_compareNonnegativeFields
          leftSignificand rightSignificand leftExponent rightExponent hleft hright
      cases leftNegative <;> cases rightNegative
      · rw [← compareNonnegativeFields_eq_compareFields, ← hmagnitude]
        simp only [Internal.compareScalableFields, hleftBeq, hrightBeq, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte]
      · simp only [Internal.compareScalableFields, compareFields, hleftBeq, hrightBeq,
          Bool.false_and, Bool.false_bne, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
        generalize (if leftExponent ≤ rightExponent then leftExponent else rightExponent) = common
        have hleftPos : 0 < Nat.shiftLeft leftSignificand (leftExponent - common).toNat :=
          Nat.shiftLeft_pos_iff.mpr (Nat.pos_of_ne_zero hleft)
        have hrightPos : 0 < Nat.shiftLeft rightSignificand (rightExponent - common).toNat :=
          Nat.shiftLeft_pos_iff.mpr (Nat.pos_of_ne_zero hright)
        exact (Int.compare_eq_gt.mpr (by omega)).symm
      · simp only [Internal.compareScalableFields, compareFields, hleftBeq, hrightBeq,
          Bool.false_and, Bool.true_bne, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          Int.ofNat_eq_natCast]
        generalize (if leftExponent ≤ rightExponent then leftExponent else rightExponent) = common
        have hleftPos : 0 < Nat.shiftLeft leftSignificand (leftExponent - common).toNat :=
          Nat.shiftLeft_pos_iff.mpr (Nat.pos_of_ne_zero hleft)
        have hrightPos : 0 < Nat.shiftLeft rightSignificand (rightExponent - common).toNat :=
          Nat.shiftLeft_pos_iff.mpr (Nat.pos_of_ne_zero hright)
        exact (Int.compare_eq_lt.mpr (by omega)).symm
      · rw [compareFields_negative_eq_swap, ← hmagnitude]
        simp only [Internal.compareScalableFields, hleftBeq, hrightBeq, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte]

/--
Compiled calls of `compareFields` run `Internal.compareScalableFields`: the two functions are
equal.
-/
@[csimp] theorem compareFields_eq_compareScalableFields :
    @compareFields = @Internal.compareScalableFields := by
  funext leftNegative leftSignificand leftExponent rightNegative rightSignificand rightExponent
  exact (Internal.compareScalableFields_eq_compareFields ..).symm

/--
Compare two exact dyadic values.

The comparison aligns only to the smaller of the two exponents and then compares signed integers. It
never converts through a host floating-point value.

That is the body the kernel reduces. Compiled code compares leading binary positions first, through
the compiled replacement of `compareFields`, and shifts by at most a significand width.
-/
@[inline] def compare (left right : Dyadic) : Ordering :=
  compareFields left.negative left.significand left.exponent
    right.negative right.significand right.exponent

/-- The leading-position and aligned comparisons agree on every pair of dyadic records. -/
theorem Internal.compareScalable_eq_compare (left right : Dyadic) :
    Internal.compareScalable left right = compare left right :=
  Internal.compareScalableFields_eq_compareFields ..

/-- Executable strict comparison without conversion to `Rat` or a host floating-point value. -/
@[inline] def isLess (left right : Dyadic) : Bool :=
  left.compare right == .lt

/-- Executable strict comparison on flattened exact-dyadic fields. -/
@[inline] def isLessFields
    (leftNegative : Bool) (leftSignificand : Nat) (leftExponent : Int)
    (rightNegative : Bool) (rightSignificand : Nat) (rightExponent : Int) :
    Bool :=
  compareFields leftNegative leftSignificand leftExponent
      rightNegative rightSignificand rightExponent == .lt

/-- Strict comparison specialized to known-nonnegative scalar fields. -/
@[inline] def isLessNonnegativeFields
    (leftSignificand : Nat) (leftExponent : Int)
    (rightSignificand : Nat) (rightExponent : Int) : Bool :=
  compareNonnegativeFields leftSignificand leftExponent
      rightSignificand rightExponent == .lt

/--
Test whether a nonnegative dyadic is strictly below an integral power of two when the caller
already knows the significand's leading-bit index.

Rounding kernels compute this index to normalize their result fields. Reusing it here avoids an
alignment shift whose temporary size is proportional to the exponent gap.
-/
@[inline] def isLessPowerOfTwoAtLeading
    (significand : Nat) (exponent : Int) (leading : Nat) (power : Int) : Bool :=
  if significand == 0 then
    true
  else
    decide (exponent + Int.ofNat leading < power)

/-- Executable non-strict comparison, derived from the exact strict comparator. -/
@[inline] def isLessOrEqual (left right : Dyadic) : Bool :=
  !isLess right left

/--
Executable numerical equality for possibly unnormalized dyadics.

Structural equality is intentionally unsuitable here because the same number may have several
significand/exponent pairs.
-/
@[inline] def isEqual (left right : Dyadic) : Bool :=
  isLessOrEqual left right && isLessOrEqual right left

/-- Executable non-strict comparison on flattened exact-dyadic fields. -/
@[inline] def isLessOrEqualFields
    (leftNegative : Bool) (leftSignificand : Nat) (leftExponent : Int)
    (rightNegative : Bool) (rightSignificand : Nat) (rightExponent : Int) :
    Bool :=
  !isLessFields rightNegative rightSignificand rightExponent
      leftNegative leftSignificand leftExponent

/-- Non-strict comparison specialized to known-nonnegative scalar fields. -/
@[inline] def isLessOrEqualNonnegativeFields
    (leftSignificand : Nat) (leftExponent : Int)
    (rightSignificand : Nat) (rightExponent : Int) : Bool :=
  !isLessNonnegativeFields rightSignificand rightExponent
    leftSignificand leftExponent

end Dyadic
end FloatLib.Numerics
