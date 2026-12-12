/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.LeanModel.Extrema
public import FloatLib.Floats.Formats.IEEE754.Native.Model.Representation

import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Core
import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Proof

/-!
# Absolute value and the extrema on canonical words

Lean's packed model of a native float holds one NaN, the canonical one. A FloatLib word with that
property is canonical (`IsModelCanonical`): for an IEEE descriptor, it is no NaN or it is the
canonical NaN (`isModelCanonical_iff`). On canonical words the absolute value and the four
extrema of IEEE 754-2019 §9.6 return canonical words, so they are the packed results of Lean's
model, bit for bit and for every operand:

* `isModelCanonical_of_isNaN_eq_false`: every number is canonical;
* `abs_eq_ofModel_abs`;
* `minimum_eq_ofModel_minimum`, `maximum_eq_ofModel_maximum`;
* `minimumNumber_eq_ofModel_minimumNumber`, `maximumNumber_eq_ofModel_maximumNumber`.

A NaN operand is covered: FloatLib quiets the operand it selects, and quieting the canonical NaN
changes nothing. When an operation returns a NaN that is not the canonical one, packing Lean's
result changes the word, and `toModel_abs`, `toModel_minimum` and their siblings state the
agreement of the unpacked values.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

open Float.Model (UnpackedFloat)

variable {fmt : FloatFormat}

/-! ## Canonical words -/

/--
**The canonical words of an IEEE descriptor.** A word satisfies the invariant of Lean's packed
model exactly when it is the canonical NaN if it is a NaN at all.
-/
theorem isModelCanonical_iff (hfmt : fmt.isIEEE = true) (x : Model fmt) :
    IsModelCanonical x ↔ (isNaN x = true → x = canonicalNaN fmt) := by
  constructor
  · intro hcanonical hx
    rw [canonicalNaN_eq_ofModel_notANumber, ← toModel_of_isNaN hfmt x hx]
    exact (canonicalizeModel_eq_self x hcanonical).symm
  · intro h
    cases hx : isNaN x
    · constructor
      intro he hm
      have hnan : toModel x = .notANumber := by
        simp only [toModel, UnpackedFloat.unpack, he, hm, ite_true, ite_false]
      rw [← isNaN_toModel hfmt x, hnan] at hx
      cases hx
    · rw [h hx, canonicalNaN_eq_ofModel_notANumber]
      exact isModelCanonical_ofModel fmt _

/-- The canonical NaN has a clear sign bit. -/
private theorem signBit_canonicalNaN (fmt : FloatFormat) : signBit (canonicalNaN fmt) = false := by
  have h := signBit_or_quietBit (fmt := fmt) (posInf fmt).bits
  rw [show (ofBits (posInf fmt).bits : Model fmt) = posInf fmt from rfl, signBit_posInf] at h
  exact h

/-- Quieting the canonical NaN gives it back. -/
private theorem quietNaN_canonicalNaN (hfmt : fmt.isIEEE = true) :
    quietNaN (canonicalNaN fmt) = canonicalNaN fmt := by
  have hencoding := ((FloatFormat.isIEEE_eq_true_iff fmt).mp hfmt).1
  have hnan : IEEE.isNaN (canonicalNaN fmt) = true := by
    simpa [isNaN, hencoding] using isNaN_canonicalNaN hencoding
  simp only [quietNaN, hencoding, hnan, ite_true]
  change (ofBits ((FloatFormat.expMask fmt ||| FloatFormat.quietBit fmt) |||
    FloatFormat.quietBit fmt) : Model fmt) = _
  rw [BitVec.or_assoc, BitVec.or_self]
  rfl

/-- Quieting a canonical NaN gives the canonical NaN. -/
theorem quietNaN_eq_canonicalNaN_of_isModelCanonical (hfmt : fmt.isIEEE = true) {x : Model fmt}
    (hx : IsModelCanonical x) (hnan : isNaN x = true) : quietNaN x = canonicalNaN fmt := by
  rw [(isModelCanonical_iff hfmt x).1 hx hnan]
  exact quietNaN_canonicalNaN hfmt

/-- The NaN selected among two canonical words is the canonical NaN. -/
theorem eq_canonicalNaN_of_chooseNaN2_eq_some (hfmt : fmt.isIEEE = true) {x y nan : Model fmt}
    (hx : IsModelCanonical x) (hy : IsModelCanonical y) (h : chooseNaN2 x y = some nan) :
    nan = canonicalNaN fmt := by
  unfold chooseNaN2 at h
  split_ifs at h with h₁ h₂ h₃ h₄
  · exact (Option.some.inj h).symm.trans
      (quietNaN_eq_canonicalNaN_of_isModelCanonical hfmt hx (isNaN_of_isSignaling h₁))
  · exact (Option.some.inj h).symm.trans
      (quietNaN_eq_canonicalNaN_of_isModelCanonical hfmt hy (isNaN_of_isSignaling h₂))
  · exact (Option.some.inj h).symm.trans (quietNaN_eq_canonicalNaN_of_isModelCanonical hfmt hx h₃)
  · exact (Option.some.inj h).symm.trans (quietNaN_eq_canonicalNaN_of_isModelCanonical hfmt hy h₄)

/-- For an IEEE descriptor, a word that is no NaN is canonical: packing its unpacked value gives
it back. A finite word and an infinity are such words. -/
theorem isModelCanonical_of_isNaN_eq_false (hfmt : fmt.isIEEE = true) {x : Model fmt}
    (hx : isNaN x = false) : IsModelCanonical x :=
  (isModelCanonical_iff hfmt x).2 fun h => by simp [hx] at h

/-- The canonical NaN is canonical. -/
private theorem isModelCanonical_canonicalNaN (hfmt : fmt.isIEEE = true) :
    IsModelCanonical (canonicalNaN fmt) :=
  (isModelCanonical_iff hfmt _).2 fun _ => rfl

/-- A canonical word that Lean's model reads as `value` is `value` packed. -/
private theorem eq_ofModel_of_toModel_eq {x : Model fmt} {value : UnpackedFloat}
    (hx : IsModelCanonical x) (h : toModel x = value) : x = ofModel fmt value := by
  rw [← h]
  exact (canonicalizeModel_eq_self x hx).symm

/-! ## Absolute value -/

/--
**The absolute value of a canonical word is Lean's, packed.** For an IEEE descriptor, `abs x` is
the word that Lean's model packs from the absolute value of the unpacked `x`, for every canonical
`x`: finite values, zeros, infinities and the canonical NaN.
-/
theorem abs_eq_ofModel_abs (hfmt : fmt.isIEEE = true) {x : Model fmt} (hx : IsModelCanonical x) :
    abs x = ofModel fmt (toModel x).abs := by
  refine eq_ofModel_of_toModel_eq ((isModelCanonical_iff hfmt _).2 fun hnan => ?_)
    (toModel_abs hfmt x)
  rw [isNaN_abs] at hnan
  rw [(isModelCanonical_iff hfmt x).1 hx hnan]
  exact copySign_eq_self_of_signBit_eq _ _ (by rw [signBit_canonicalNaN, signBit_posZero])

/-! ## The extrema -/

/-- The kernels of `minimum` and `maximum` return canonical words on canonical words. -/
private theorem isModelCanonical_value_extrema (hfmt : fmt.isIEEE = true) {x y : Model fmt}
    (hx : IsModelCanonical x) (hy : IsModelCanonical y) :
    IsModelCanonical (Internal.Value.minimum x y) ∧
      IsModelCanonical (Internal.Value.maximum x y) := by
  cases hxn : isNaN x <;> cases hyn : isNaN y
  · exact ⟨isModelCanonical_of_isNaN_eq_false hfmt
        (isNaN_minimum_eq_false_of_isNaN_eq_false x y hxn hyn),
      isModelCanonical_of_isNaN_eq_false hfmt
        (isNaN_maximum_eq_false_of_isNaN_eq_false x y hxn hyn)⟩
  all_goals
    obtain ⟨nan, hnan⟩ := Option.isSome_iff_exists.1
      ((chooseNaN2_isSome_iff x y).2 (by simp [hxn, hyn]))
    unfold Internal.Value.minimum Internal.Value.maximum
    rw [withNaNSelection_of_some _ _ nan hnan, withNaNSelection_of_some _ _ nan hnan,
      eq_canonicalNaN_of_chooseNaN2_eq_some hfmt hx hy hnan]
    exact ⟨isModelCanonical_canonicalNaN hfmt, isModelCanonical_canonicalNaN hfmt⟩

/-- The kernels of `minimumNumber` and `maximumNumber` return canonical words on canonical
words. -/
private theorem isModelCanonical_value_number_extrema (hfmt : fmt.isIEEE = true)
    {x y : Model fmt} (hx : IsModelCanonical x) (hy : IsModelCanonical y) :
    IsModelCanonical (Internal.Value.minimumNumber x y) ∧
      IsModelCanonical (Internal.Value.maximumNumber x y) := by
  unfold Internal.Value.minimumNumber Internal.Value.maximumNumber
  cases hxn : isNaN x <;> cases hyn : isNaN y <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact isModelCanonical_value_extrema hfmt hx hy
  · exact ⟨hx, hx⟩
  · exact ⟨hy, hy⟩
  · have hboth : bothNaNNumber x y = canonicalNaN fmt := by
      unfold bothNaNNumber
      split
      · exact quietNaN_eq_canonicalNaN_of_isModelCanonical hfmt hy hyn
      · exact quietNaN_eq_canonicalNaN_of_isModelCanonical hfmt hx hxn
    rw [hboth]
    exact ⟨isModelCanonical_canonicalNaN hfmt, isModelCanonical_canonicalNaN hfmt⟩

/--
**The `minimum` of canonical words is Lean's, packed**, for an IEEE descriptor and every pair of
canonical operands, NaNs, infinities and both zeros included.
-/
theorem minimum_eq_ofModel_minimum (hfmt : fmt.isIEEE = true) {x y : Model fmt}
    (hx : IsModelCanonical x) (hy : IsModelCanonical y) :
    minimum x y = ofModel fmt ((toModel x).minimum (toModel y)) :=
  eq_ofModel_of_toModel_eq (isModelCanonical_value_extrema hfmt hx hy).1 (toModel_minimum hfmt x y)

/--
**The `maximum` of canonical words is Lean's, packed**, for an IEEE descriptor and every pair of
canonical operands, NaNs, infinities and both zeros included.
-/
theorem maximum_eq_ofModel_maximum (hfmt : fmt.isIEEE = true) {x y : Model fmt}
    (hx : IsModelCanonical x) (hy : IsModelCanonical y) :
    maximum x y = ofModel fmt ((toModel x).maximum (toModel y)) :=
  eq_ofModel_of_toModel_eq (isModelCanonical_value_extrema hfmt hx hy).2 (toModel_maximum hfmt x y)

/--
**The `minimumNumber` of canonical words is Lean's, packed**, for an IEEE descriptor and every
pair of canonical operands: the other operand for one NaN, the canonical NaN for two.
-/
theorem minimumNumber_eq_ofModel_minimumNumber (hfmt : fmt.isIEEE = true) {x y : Model fmt}
    (hx : IsModelCanonical x) (hy : IsModelCanonical y) :
    minimumNumber x y = ofModel fmt ((toModel x).minimumNumber (toModel y)) :=
  eq_ofModel_of_toModel_eq (isModelCanonical_value_number_extrema hfmt hx hy).1
    (toModel_minimumNumber hfmt x y)

/--
**The `maximumNumber` of canonical words is Lean's, packed**, for an IEEE descriptor and every
pair of canonical operands: the other operand for one NaN, the canonical NaN for two.
-/
theorem maximumNumber_eq_ofModel_maximumNumber (hfmt : fmt.isIEEE = true) {x y : Model fmt}
    (hx : IsModelCanonical x) (hy : IsModelCanonical y) :
    maximumNumber x y = ofModel fmt ((toModel x).maximumNumber (toModel y)) :=
  eq_ofModel_of_toModel_eq (isModelCanonical_value_number_extrema hfmt hx hy).2
    (toModel_maximumNumber hfmt x y)

end FloatLib.Floats.Formats.BinaryInterchange.Model
