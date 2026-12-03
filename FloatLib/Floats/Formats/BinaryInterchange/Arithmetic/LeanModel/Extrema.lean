/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.LeanModel.Compare
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.Compare.Symmetry

import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Core

/-!
# Absolute value and the extrema through Lean's floating-point model

Lean's logical model of its native floats takes the absolute value and the four extrema of
IEEE 754-2019 §9.6 on unpacked values. For every IEEE descriptor these are FloatLib's operations,
on every word:

* `toModel_abs`: the unpacked value of `abs x` is Lean's `abs` of the unpacked value of `x`;
* `toModel_minimum`, `toModel_maximum`: likewise for `minimum` and `maximum`, which return a NaN
  for a NaN operand and order `-0` below `+0`;
* `toModel_minimumNumber`, `toModel_maximumNumber`: likewise for `minimumNumber` and
  `maximumNumber`, which return the other operand for one NaN operand.

Unpacking forgets the sign and the payload of a NaN, so the statements hold for NaN operands
too: FloatLib returns a quieted operand where Lean's model has its one NaN.

The statements are about Lean definitions on both sides. They assume nothing about the machine
instructions that compiled native code runs.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

open Float.Model (UnpackedFloat)
open Float.Model.UnpackedFloat

variable {fmt : FloatFormat}

/-! ## Absolute value -/

/--
**Lean's absolute value is FloatLib's.** For an IEEE descriptor, the unpacked value of `abs x` is
Lean's `abs` of the unpacked value of `x`, on every word: finite values, zeros and infinities get
the positive sign, and a NaN stays a NaN.
-/
theorem toModel_abs (hfmt : fmt.isIEEE = true) (x : Model fmt) :
    toModel (abs x) = (toModel x).abs := by
  have hexponent : unpackExponent (toModelBits (abs x)) = unpackExponent (toModelBits x) := by
    apply BitVec.eq_of_toNat_eq
    rw [unpackExponent_toNat, unpackExponent_toNat]
    exact expField_copySign x (posZero fmt)
  have hmantissa : unpackMantissa (toModelBits (abs x)) = unpackMantissa (toModelBits x) := by
    apply BitVec.eq_of_toNat_eq
    rw [unpackMantissa_toNat, unpackMantissa_toNat]
    exact fracField_copySign x (posZero fmt)
  have hsign : Sign.ofBitVec (unpackSign (toModelBits (abs x))) = .positive := by
    have h := modelSignBit_ofBitVec_unpackSign (abs x)
    rw [signBit_abs_of_supportsSignedZero x
      (FloatFormat.supportsSignedZero_eq_true_of_isIEEE fmt hfmt)] at h
    revert h
    cases Sign.ofBitVec (unpackSign (toModelBits (abs x))) <;> simp [modelSignBit]
  unfold toModel unpack
  simp only [hexponent, hmantissa, hsign]
  split_ifs <;> rfl

/-! ## Lean's extrema by its comparison -/

/-- Lean's four extrema of two unpacked values that compare as less. -/
private theorem unpacked_extrema_of_lt {a b : UnpackedFloat} (h : a.compare b = some .lt) :
    a.minimum b = a ∧ a.maximum b = b ∧ a.minimumNumber b = a ∧ a.maximumNumber b = b := by
  have hle : a.le b = true := by simp [UnpackedFloat.le, h]
  rcases a with s₁ | _ | s₁ | ⟨s₁, m₁, e₁, hm₁⟩ <;>
    rcases b with s₂ | _ | s₂ | ⟨s₂, m₂, e₂, hm₂⟩ <;>
    first
    | (simp [UnpackedFloat.compare] at h; done)
    | (cases s₁ <;>
        simp [UnpackedFloat.minimum, UnpackedFloat.maximum, UnpackedFloat.minimumNumber,
          UnpackedFloat.maximumNumber, hle])

/-- Lean's four extrema of two unpacked values that compare as greater. -/
private theorem unpacked_extrema_of_gt {a b : UnpackedFloat} (h : a.compare b = some .gt) :
    a.minimum b = b ∧ a.maximum b = a ∧ a.minimumNumber b = b ∧ a.maximumNumber b = a := by
  have hle : a.le b = false := by simp [UnpackedFloat.le, h]
  rcases a with s₁ | _ | s₁ | ⟨s₁, m₁, e₁, hm₁⟩ <;>
    rcases b with s₂ | _ | s₂ | ⟨s₂, m₂, e₂, hm₂⟩ <;>
    first
    | (simp [UnpackedFloat.compare] at h; done)
    | (cases s₁ <;>
        simp [UnpackedFloat.minimum, UnpackedFloat.maximum, UnpackedFloat.minimumNumber,
          UnpackedFloat.maximumNumber, hle])

/-- Lean's four extrema of an unpacked value with itself return it. -/
private theorem unpacked_extrema_self (a : UnpackedFloat) :
    a.minimum a = a ∧ a.maximum a = a ∧ a.minimumNumber a = a ∧ a.maximumNumber a = a := by
  rcases a with s | _ | s | ⟨s, m, e, hm⟩ <;> try cases s
  all_goals
    simp [UnpackedFloat.minimum, UnpackedFloat.maximum, UnpackedFloat.minimumNumber,
      UnpackedFloat.maximumNumber]

/-- On two numbers, Lean's `minimumNumber` and `maximumNumber` are its `minimum` and `maximum`. -/
private theorem unpacked_number_extrema {a b : UnpackedFloat} (ha : a.isNaN = false)
    (hb : b.isNaN = false) :
    a.minimumNumber b = a.minimum b ∧ a.maximumNumber b = a.maximum b := by
  rcases a with s₁ | _ | s₁ | ⟨s₁, m₁, e₁, hm₁⟩ <;>
    rcases b with s₂ | _ | s₂ | ⟨s₂, m₂, e₂, hm₂⟩ <;>
    first
    | (simp [UnpackedFloat.isNaN] at ha hb; done)
    | (cases s₁ <;>
        simp [UnpackedFloat.minimum, UnpackedFloat.maximum, UnpackedFloat.minimumNumber,
          UnpackedFloat.maximumNumber])

/-! ## Minimum and maximum -/

/-- The unpacked values of the two kernels of `minimum` and `maximum`, on every pair of words. -/
private theorem toModel_value_extrema (hfmt : fmt.isIEEE = true) (x y : Model fmt) :
    toModel (Internal.Value.minimum x y) = (toModel x).minimum (toModel y) ∧
      toModel (Internal.Value.maximum x y) = (toModel x).maximum (toModel y) := by
  have hselected (h : isNaN x = true ∨ isNaN y = true) :
      toModel (Internal.Value.minimum x y) = .notANumber ∧
        toModel (Internal.Value.maximum x y) = .notANumber := by
    obtain ⟨nan, hnan⟩ := Option.isSome_iff_exists.1 ((chooseNaN2_isSome_iff x y).2 h)
    unfold Internal.Value.minimum Internal.Value.maximum
    rw [withNaNSelection_of_some _ _ nan hnan, withNaNSelection_of_some _ _ nan hnan,
      toModel_of_isNaN hfmt nan (isNaN_of_chooseNaN2_eq_some hnan)]
    exact ⟨rfl, rfl⟩
  cases hx : isNaN x
  swap
  · rw [(hselected (.inl hx)).1, (hselected (.inl hx)).2, toModel_of_isNaN hfmt x hx]
    exact ⟨rfl, rfl⟩
  cases hy : isNaN y
  swap
  · rw [(hselected (.inr hy)).1, (hselected (.inr hy)).2, toModel_of_isNaN hfmt y hy]
    cases toModel x <;> exact ⟨rfl, rfl⟩
  have hnone : chooseNaN2 x y = none := (chooseNaN2_eq_none_iff x y).2 ⟨hx, hy⟩
  have hcompare := compare_toModel hfmt x y
  rw [compare_eq_some_compareNonNaN x y hx hy] at hcompare
  unfold Internal.Value.minimum Internal.Value.maximum withNaNSelection
  simp only [hnone, ↓reduceDIte]
  cases horder : compareNonNaN x y hx hy
  · rw [horder] at hcompare
    exact ⟨(unpacked_extrema_of_lt hcompare).1.symm, (unpacked_extrema_of_lt hcompare).2.1.symm⟩
  · by_cases hz : isZero x = true ∧ isZero y = true
    · have hzero := FloatFormat.supportsSignedZero_eq_true_of_isIEEE fmt hfmt
      simp only [hz.1, hz.2, Bool.and_self, ↓reduceIte]
      rw [toModel_of_isZero hfmt x hz.1, toModel_of_isZero hfmt y hz.2,
        toModel_of_isZero hfmt _ (isZero_zero _ _), toModel_of_isZero hfmt _ (isZero_zero _ _)]
      simp only [signBit_zero, hzero, Bool.and_true]
      cases signBit x <;> cases signBit y <;> exact ⟨rfl, rfl⟩
    · have hsame := eq_of_compareNonNaN_eq x y hx hy horder hz
      subst hsame
      have hzx : isZero x = false := by cases h : isZero x <;> simp_all
      simp only [hzx, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(unpacked_extrema_self _).1.symm, (unpacked_extrema_self _).2.1.symm⟩
  · rw [horder] at hcompare
    exact ⟨(unpacked_extrema_of_gt hcompare).1.symm, (unpacked_extrema_of_gt hcompare).2.1.symm⟩

/--
**Lean's `minimum` is FloatLib's.** For an IEEE descriptor, the unpacked value of `minimum x y`
is Lean's `minimum` of the unpacked values, on every pair of words: a NaN for a NaN operand, `-0`
for the two zeros, and the smaller operand otherwise.
-/
theorem toModel_minimum (hfmt : fmt.isIEEE = true) (x y : Model fmt) :
    toModel (minimum x y) = (toModel x).minimum (toModel y) :=
  (toModel_value_extrema hfmt x y).1

/--
**Lean's `maximum` is FloatLib's.** For an IEEE descriptor, the unpacked value of `maximum x y`
is Lean's `maximum` of the unpacked values, on every pair of words: a NaN for a NaN operand, `+0`
for the two zeros, and the larger operand otherwise.
-/
theorem toModel_maximum (hfmt : fmt.isIEEE = true) (x y : Model fmt) :
    toModel (maximum x y) = (toModel x).maximum (toModel y) :=
  (toModel_value_extrema hfmt x y).2

/-! ## The number extrema -/

/-- The unpacked values of the two kernels of `minimumNumber` and `maximumNumber`. -/
private theorem toModel_value_number_extrema (hfmt : fmt.isIEEE = true) (x y : Model fmt) :
    toModel (Internal.Value.minimumNumber x y) = (toModel x).minimumNumber (toModel y) ∧
      toModel (Internal.Value.maximumNumber x y) = (toModel x).maximumNumber (toModel y) := by
  unfold Internal.Value.minimumNumber Internal.Value.maximumNumber
  cases hx : isNaN x <;> cases hy : isNaN y <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  · have hux : (toModel x).isNaN = false := (isNaN_toModel hfmt x).trans hx
    have huy : (toModel y).isNaN = false := (isNaN_toModel hfmt y).trans hy
    rw [(unpacked_number_extrema hux huy).1, (unpacked_number_extrema hux huy).2]
    exact toModel_value_extrema hfmt x y
  · rw [toModel_of_isNaN hfmt y hy]
    cases toModel x <;> exact ⟨rfl, rfl⟩
  · rw [toModel_of_isNaN hfmt x hx]
    exact ⟨rfl, rfl⟩
  · rw [toModel_of_isNaN hfmt x hx, toModel_of_isNaN hfmt y hy,
      toModel_of_isNaN hfmt _ (isNaN_bothNaNNumber hx hy)]
    exact ⟨rfl, rfl⟩

/--
**Lean's `minimumNumber` is FloatLib's.** For an IEEE descriptor, the unpacked value of
`minimumNumber x y` is Lean's `minimumNumber` of the unpacked values, on every pair of words: the
other operand for one NaN operand, a NaN for two, and `minimum` on two numbers.
-/
theorem toModel_minimumNumber (hfmt : fmt.isIEEE = true) (x y : Model fmt) :
    toModel (minimumNumber x y) = (toModel x).minimumNumber (toModel y) :=
  (toModel_value_number_extrema hfmt x y).1

/--
**Lean's `maximumNumber` is FloatLib's.** For an IEEE descriptor, the unpacked value of
`maximumNumber x y` is Lean's `maximumNumber` of the unpacked values, on every pair of words: the
other operand for one NaN operand, a NaN for two, and `maximum` on two numbers.
-/
theorem toModel_maximumNumber (hfmt : fmt.isIEEE = true) (x y : Model fmt) :
    toModel (maximumNumber x y) = (toModel x).maximumNumber (toModel y) :=
  (toModel_value_number_extrema hfmt x y).2

end FloatLib.Floats.Formats.BinaryInterchange.Model
