/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Proof
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Core -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Proof -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Finite

import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.RoundingSemantics.RoundedReal
import FloatLib.Floats.Formats.BinaryInterchange.Dyadic.RoundingKernel.Proof
import FloatLib.Floats.Formats.BinaryInterchange.KernelPath.Cast
import FloatLib.Floats.Formats.BinaryInterchange.Operations.Adjacent.Proof.Encoding
import FloatLib.Floats.Formats.BinaryInterchange.Operations.Classification.Predicates
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Bounds

/-!
# Rounding is odd, word for word

`roundAt_neg` says that rounding a negated real gives the negated rounding in the mirrored
direction. This module proves the same fact about the stored words, in every encoding. Rounding
a negated dyadic or rational gives the negation of the rounded word (`roundDyadic_neg`,
`roundRatScaled_not` and their `Internal.Directed` forms for the six directions), and so the
arithmetic operations and the conversion between formats commute with negation bit for bit.

## Main statements

For finite operands, in every rounding direction `mode`, with `mode.negate` on the right-hand
side (it exchanges `.up` and `.down` and fixes the other four):

* `add_neg_neg`, `sub_neg_neg`: `(-x) + (-y) = -(x + y)` and `(-x) - (-y) = -(x - y)`. In a
  format with two zeros the exact result is not zero, or the operands of the sum have equal
  sign bits, or the direction is `.up` or `.down`.
* `mul_neg_left`, `mul_neg_right`: `(-x) * y = -(x * y) = x * (-y)`, with no exception: a zero
  product takes the exclusive or of the operand signs.
* `fma_neg_left`, `fma_neg_right`: `(-x) * y + (-z) = -(x * y + z) = x * (-y) + (-z)`, with the
  exception of the sum.
* `div_neg_left`, `div_neg_right`: `(-x) / y = -(x / y) = x / (-y)`. In a format with two zeros
  the operands are not both zero. A division of a nonzero value by zero is covered.
* `cast_neg`: the cast of `-x` into another format is the negated cast of `x`, unless `x` is
  the zero of a format with one zero and the destination has two.

The exception of the sum is real. IEEE 754-2019 Section 6.3 gives an exact zero sum of operands
with opposite signs the sign `+` in every direction but `.down`. So `(-1) + 1` and `1 + (-1)`
are both `+0`, and the negation of the second is `-0`. In the two infinity directions the
mirrored direction repairs it, and the statements say so.

A format with one zero (`FloatFormat.Encoding.finiteUnsignedZero`, as E4M3FNUZ and E5M2FNUZ)
has none of these exceptions inside one format: its negation keeps the zero and the NaN, a zero
result is that zero whatever its sign, and an invalid division is that NaN. The one exception
left is the cast of its zero into a format with two zeros, which is `+0`: negation keeps the
operand and gives the cast the sign bit.

## Implementation notes

Every rounder of the library takes the sign of its result as an argument and passes it to the
constructors `zero`, `ofFields`, `maxFinite` and `nativeOverflow`. Negation flips the sign that
each constructor carries: `ofFields` when its exponent field or its fraction field is not zero
(`neg_ofFields_of_fields_ne_zero`), which the rounders guarantee where they call it, and the
other three always. So each proof unfolds the rounder, splits its branches, and flips the sign
in each constructor.

NaN and infinite operands are left out: in a format with two zeros an invalid operation returns
the canonical NaN for the operands and for the negated ones, and negation flips its sign bit.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

variable {fmt : FloatFormat}

/-! ## Constructors -/

/-- Negation exchanges the two zeros that the format's policy selects, in every encoding. -/
protected theorem neg_zero (fmt : FloatFormat) (sign : Bool) :
    neg (zero fmt sign) = zero fmt (!sign) := by
  cases sign
  · simp [zero]
  · rw [← neg_posZero, neg_neg]
    simp [zero]

/-- Negation exchanges the overflow values of the two signs, in every encoding. -/
theorem neg_nativeOverflow (fmt : FloatFormat) (sign : Bool) :
    neg (nativeOverflow fmt sign) = nativeOverflow fmt (!sign) := by
  cases hencoding : fmt.encoding with
  | ieee => cases sign <;> simp [nativeOverflow, hencoding]
  | finiteMaxNaN =>
      have hsigned : fmt.supportsSignedZero = true := by
        simp [FloatFormat.supportsSignedZero, hencoding]
      simp [nativeOverflow, hencoding, propagatedNaN,
        neg_ofFields_of_supportsSignedZero fmt hsigned]
  | finiteUnsignedZero =>
      have hunsigned : fmt.supportsSignedZero = false := by
        simp [FloatFormat.supportsSignedZero, hencoding]
      have hnan : isNaN (invalidResult fmt) = true := by
        simp [invalidResult, hencoding, isNaN, negZero, ofBits]
      simpa [nativeOverflow, hencoding] using
        neg_eq_self_of_not_supportsSignedZero_of_isNaN (invalidResult fmt) hunsigned hnan
  | finite => simp [nativeOverflow, hencoding]

/-- In a format with one zero, the NaN has zero exponent and fraction fields, as the zero has. -/
private theorem fields_eq_zero_of_isNaN {x : Model fmt}
    (hencoding : fmt.encoding = .finiteUnsignedZero) (hx : isNaN x = true) :
    expField x = 0 ∧ fracField x = 0 := by
  have hbits : x.bits = fmt.signMask := by simpa [isNaN, hencoding] using hx
  have hvalue : x = negZero fmt := by
    cases x
    simp_all [negZero, ofBits]
  subst hvalue
  simp

/--
Negation flips the sign of a packed word whose exponent field or fraction field is not zero, in
every encoding. The words with both fields zero are the zeros, and in a format with one zero its
zero and its NaN, which negation keeps.
-/
theorem neg_ofFields_of_fields_ne_zero (fmt : FloatFormat) (sign : Bool) (exponent fraction : Nat)
    (h : exponent % 2 ^ fmt.expWidth ≠ 0 ∨ fraction % 2 ^ fmt.fracWidth ≠ 0) :
    neg (ofFields fmt sign exponent fraction) = ofFields fmt (!sign) exponent fraction := by
  by_cases hsigned : fmt.supportsSignedZero = true
  · exact neg_ofFields_of_supportsSignedZero fmt hsigned sign exponent fraction
  · have hencoding : fmt.encoding = .finiteUnsignedZero := by
      simpa [FloatFormat.supportsSignedZero] using hsigned
    have hfields : ¬(expField (ofFields fmt sign exponent fraction) = 0 ∧
        fracField (ofFields fmt sign exponent fraction) = 0) := by
      rw [expField_ofFields, fracField_ofFields]
      tauto
    have hnan : isNaN (ofFields fmt sign exponent fraction) = false :=
      Bool.eq_false_of_not_eq_true fun hx => hfields (fields_eq_zero_of_isNaN hencoding hx)
    have hzero : isZero (ofFields fmt sign exponent fraction) = false :=
      Bool.eq_false_of_not_eq_true fun hx => hfields (fields_eq_zero_of_isZero hx)
    rw [neg_eq_toggleSign_of_isNaN_eq_false_of_isZero_eq_false _ hnan hzero, toggleSign_ofFields]

/-- Negation flips the sign that a packed subnormal significand carries, in every encoding. -/
theorem neg_packRoundedSubnormal (fmt : FloatFormat) (sign : Bool)
    (zeroResult : Model fmt) (fraction : Nat) :
    neg (packRoundedSubnormal fmt sign zeroResult fraction) =
      packRoundedSubnormal fmt (!sign) (neg zeroResult) fraction := by
  have hone : (1 : Nat) % 2 ^ fmt.expWidth ≠ 0 := by
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by have := fmt.expWidth_ge_two; omega))]
    exact one_ne_zero
  unfold packRoundedSubnormal
  split_ifs with hzero hcarry
  · rfl
  · exact neg_ofFields_of_fields_ne_zero fmt sign 1 0 (.inl hone)
  · refine neg_ofFields_of_fields_ne_zero fmt sign 0 fraction (.inr ?_)
    rw [pow2_eq_two_pow] at hcarry
    rw [Nat.mod_eq_of_lt (not_le.1 hcarry)]
    simpa using hzero

/--
Negation flips the sign that a packed normal significand carries: in a format with a signed
zero, and in every encoding for an exponent `totalExponent` of the normal range, whose
exponent field is not zero.
-/
theorem neg_packRoundedNormal (sign : Bool) (overflow : Model fmt) (totalExponent : Int)
    (roundedMantissa : Nat)
    (h : fmt.supportsSignedZero = true ∨ fmt.minNormalExponent ≤ totalExponent) :
    neg (packRoundedNormal fmt sign overflow totalExponent roundedMantissa) =
      packRoundedNormal fmt (!sign) (neg overflow) totalExponent roundedMantissa := by
  unfold packRoundedNormal
  dsimp only
  rcases h with hsigned | hnormal
  · split_ifs <;> simp [neg_ofFields_of_supportsSignedZero fmt hsigned]
  · split_ifs with hcarry hmax hguard hmax hguard
    all_goals first
      | rfl
      | (refine neg_ofFields_of_fields_ne_zero fmt sign _ _ (.inl ?_)
         simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, not_or,
           not_and, not_lt] at hguard
         have hfield := fmt.maxFiniteExpField_lt_two_pow
         rw [Nat.mod_eq_of_lt (by omega)]
         exact encodedExponent_ne_zero fmt _ (by omega))

/-! ## Rounders of an exact dyadic -/

/-- Negation flips the sign that a magnitude rounded toward zero carries, in every encoding. -/
theorem neg_roundDyadicMagnitudeDown (sign : Bool) (mantissa : Nat) (exponent : Int) :
    neg (roundDyadicMagnitudeDown fmt sign mantissa exponent) =
      roundDyadicMagnitudeDown fmt (!sign) mantissa exponent := by
  cases sign
  · exact (roundDyadicMagnitudeDown_true_eq_neg_false fmt mantissa exponent).symm
  · rw [roundDyadicMagnitudeDown_true_eq_neg_false, neg_neg]
    rfl

/-- Negation flips the sign that a magnitude rounded away from zero carries, in every
encoding. -/
theorem neg_roundDyadicMagnitudeUp (sign : Bool) (mantissa : Nat) (exponent : Int) :
    neg (roundDyadicMagnitudeUp fmt sign mantissa exponent) =
      roundDyadicMagnitudeUp fmt (!sign) mantissa exponent := by
  have hleast : neg (ofFields fmt sign 0 1) = ofFields fmt (!sign) 0 1 := by
    refine neg_ofFields_of_fields_ne_zero fmt sign 0 1 (.inr ?_)
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt fmt.fracWidth_pos))]
    exact one_ne_zero
  unfold roundDyadicMagnitudeUp
  dsimp only
  split_ifs with hoverflow hunderflow hsubnormal
  all_goals first
    | exact neg_nativeOverflow fmt sign
    | exact hleast
    | rw [neg_packRoundedSubnormal, hleast]
    | rw [neg_packRoundedNormal _ _ _ _ (.inr (by omega)), neg_nativeOverflow]

/--
**Nearest-even rounding commutes with negation on words.** Rounding the negated dyadic gives the
negated word, in every encoding. A subnormal and a normal result have the same significand and
exponent fields with the other sign bit, and so has an overflowing result where the overflow
value of the format has a sign: an infinity, the largest finite number or a signed NaN. In a
format with one zero the overflow value is its NaN word, which negation fixes, and a zero result
is that zero. Elsewhere a zero result is the zero of the other sign.
-/
theorem roundDyadic_neg (d : Numerics.Dyadic) :
    roundDyadic fmt d.neg = neg (roundDyadic fmt d) := by
  rcases d with ⟨sign, significand, exponent⟩
  rw [← roundDyadicGeneral_eq_roundDyadic, ← roundDyadicGeneral_eq_roundDyadic]
  change roundDyadicGeneral fmt ⟨!sign, significand, exponent⟩ =
    neg (roundDyadicGeneral fmt ⟨sign, significand, exponent⟩)
  unfold roundDyadicGeneral
  dsimp only
  split_ifs with hzero hoverflow hsubnormal
  all_goals first
    | exact (Model.neg_zero fmt sign).symm
    | exact (neg_nativeOverflow fmt sign).symm
    | rw [neg_packRoundedSubnormal, Model.neg_zero]
    | rw [neg_packRoundedNormal _ _ _ _ (.inr (by omega)), neg_nativeOverflow]

/-- Rounding away from zero is odd on words. -/
private theorem roundDyadicAway_neg (sign : Bool) (significand : Nat) (exponent : Int) :
    roundDyadicAway fmt ⟨!sign, significand, exponent⟩ =
      neg (roundDyadicAway fmt ⟨sign, significand, exponent⟩) := by
  unfold roundDyadicAway
  dsimp only
  split_ifs <;> simp [Model.neg_zero, neg_roundDyadicMagnitudeUp]

/-- Rounding toward zero is odd on words. -/
private theorem roundDyadicTowardZero_neg (sign : Bool) (significand : Nat) (exponent : Int) :
    roundDyadicTowardZero fmt ⟨!sign, significand, exponent⟩ =
      neg (roundDyadicTowardZero fmt ⟨sign, significand, exponent⟩) := by
  unfold roundDyadicTowardZero
  dsimp only
  split_ifs <;> simp [Model.neg_zero, neg_roundDyadicMagnitudeDown]

/-- Rounding the negated dyadic upward is the negation of rounding the dyadic downward. -/
private theorem roundDyadicUp_neg (sign : Bool) (significand : Nat) (exponent : Int) :
    roundDyadicUp fmt ⟨!sign, significand, exponent⟩ =
      neg (roundDyadicDown fmt ⟨sign, significand, exponent⟩) := by
  unfold roundDyadicUp roundDyadicDown
  dsimp only
  cases sign <;> by_cases hzero : significand = 0 <;>
    simp [hzero, Model.neg_zero, neg_roundDyadicMagnitudeUp, neg_roundDyadicMagnitudeDown]

/-- Rounding the negated dyadic downward is the negation of rounding the dyadic upward. -/
private theorem roundDyadicDown_neg (sign : Bool) (significand : Nat) (exponent : Int) :
    roundDyadicDown fmt ⟨!sign, significand, exponent⟩ =
      neg (roundDyadicUp fmt ⟨sign, significand, exponent⟩) := by
  unfold roundDyadicUp roundDyadicDown
  dsimp only
  cases sign <;> by_cases hzero : significand = 0 <;>
    simp [hzero, Model.neg_zero, neg_roundDyadicMagnitudeUp, neg_roundDyadicMagnitudeDown]

namespace Internal.Directed

/--
**Directed rounding is odd on words.** Rounding the negated dyadic in the direction `mode` gives
the negation of the word rounded in the mirrored direction `mode.negate`, which exchanges `.up`
and `.down` and fixes the other four, in every encoding.
-/
theorem roundDyadic_neg (mode : IEEERoundingMode) (d : Numerics.Dyadic) :
    roundDyadic fmt mode d.neg = neg (roundDyadic fmt mode.negate d) := by
  rcases d with ⟨sign, significand, exponent⟩
  cases mode
  case nearest => exact Model.roundDyadic_neg _
  case nearestAway =>
    change roundDyadicNearestAway fmt ⟨!sign, significand, exponent⟩ =
      neg (roundDyadicNearestAway fmt ⟨sign, significand, exponent⟩)
    unfold roundDyadicNearestAway
    rw [show dyadicIsGridTie fmt ⟨!sign, significand, exponent⟩ =
      dyadicIsGridTie fmt ⟨sign, significand, exponent⟩ from rfl]
    split_ifs
    · exact roundDyadicAway_neg sign significand exponent
    · exact Model.roundDyadic_neg ⟨sign, significand, exponent⟩
  case towardZero => exact roundDyadicTowardZero_neg sign significand exponent
  case up => exact roundDyadicUp_neg sign significand exponent
  case down => exact roundDyadicDown_neg sign significand exponent
  case away => exact roundDyadicAway_neg sign significand exponent

end Internal.Directed

/-! ## Addition and subtraction -/

/-- A format with one zero gives a zero of either sign that zero. -/
private theorem zero_eq_zero (hfmt : fmt.supportsSignedZero = false) (left right : Bool) :
    zero fmt left = zero fmt right := by
  simp [zero, hfmt]

/--
The dyadic of a negated finite word is the negated dyadic, except for the zero of a format with
one zero: negation keeps that word, and both dyadics have a zero significand.
-/
private theorem negDyadic_eq_neg_or (fmt : FloatFormat) (d : Numerics.Dyadic) :
    negDyadic fmt d = d.neg ∨
      fmt.supportsSignedZero = false ∧ (negDyadic fmt d).significand = 0 ∧
        d.neg.significand = 0 := by
  by_cases hsigned : fmt.supportsSignedZero = true
  · exact .inl (by simp [negDyadic, hsigned])
  · by_cases hd : d.significand = 0
    · refine .inr ⟨by simpa using hsigned, ?_, by simpa using hd⟩
      simp [negDyadic, hd, hsigned, Numerics.Dyadic.zero]
    · exact .inl (by simp [negDyadic, hd])

/--
The exact sum `a + b` rounded once in the direction `mode`, as every addition kernel delivers it:
an exact zero takes the sign that the direction gives a cancelling sum.
-/
private def roundSum (fmt : FloatFormat) (mode : IEEERoundingMode) (a b : Numerics.Dyadic) :
    Model fmt :=
  if (addDyadic a b).significand = 0 then zeroForExactSum fmt mode a.negative b.negative
  else Internal.Directed.roundDyadic fmt mode (addDyadic a b)

/-- Nearest-even rounding of an exact sum is `roundSum`: its zero has both signs' conjunction. -/
private theorem roundDyadic_addDyadic (a b : Numerics.Dyadic) :
    roundDyadic fmt (addDyadic a b) = roundSum fmt .nearest a b := by
  unfold roundSum
  split_ifs with hzero
  · rw [addDyadic, Numerics.Dyadic.add_of_significand_eq_zero a b hzero]
    exact Internal.Directed.roundDyadic_zero fmt .nearest _ _
  · rfl

/-- In a format with one zero, the rounded sum reads a zero left operand through its value
alone: two dyadics with a zero significand give the same sum. -/
private theorem roundSum_congr_left (hfmt : fmt.supportsSignedZero = false)
    (mode : IEEERoundingMode) {a a' : Numerics.Dyadic} (b : Numerics.Dyadic)
    (ha : a.significand = 0) (ha' : a'.significand = 0) :
    roundSum fmt mode a b = roundSum fmt mode a' b := by
  unfold roundSum
  by_cases hb : b.significand = 0
  · have hzero (c : Numerics.Dyadic) (hc : c.significand = 0) :
        (addDyadic c b).significand = 0 :=
      Numerics.Dyadic.significand_add_of_significand_eq_zero c b hc hb
    rw [ite_eq_left (hzero a ha), ite_eq_left (hzero a' ha')]
    exact zero_eq_zero hfmt _ _
  · have hsum (c : Numerics.Dyadic) (hc : c.significand = 0) : addDyadic c b = b :=
      Numerics.Dyadic.add_eq_right_of_significand_eq_zero c b hc hb
    rw [hsum a ha, hsum a' ha', ite_eq_right hb, ite_eq_right hb]

/-- In a format with one zero, the rounded sum reads a zero right operand through its value
alone. -/
private theorem roundSum_congr_right (hfmt : fmt.supportsSignedZero = false)
    (mode : IEEERoundingMode) (a : Numerics.Dyadic) {b b' : Numerics.Dyadic}
    (hb : b.significand = 0) (hb' : b'.significand = 0) :
    roundSum fmt mode a b = roundSum fmt mode a b' := by
  unfold roundSum
  by_cases ha : a.significand = 0
  · have hzero (c : Numerics.Dyadic) (hc : c.significand = 0) :
        (addDyadic a c).significand = 0 :=
      Numerics.Dyadic.significand_add_of_significand_eq_zero a c ha hc
    rw [ite_eq_left (hzero b hb), ite_eq_left (hzero b' hb')]
    exact zero_eq_zero hfmt _ _
  · have hsum (c : Numerics.Dyadic) (hc : c.significand = 0) : addDyadic a c = a :=
      Numerics.Dyadic.add_eq_left_of_significand_eq_zero a c hc ha
    rw [hsum b hb, hsum b' hb', ite_eq_right ha, ite_eq_right ha]

/-- The rounded sum is the same for two pairs of operands that are equal or, in a format with
one zero, both have a zero significand. -/
private theorem roundSum_congr (mode : IEEERoundingMode) {a a' b b' : Numerics.Dyadic}
    (ha : a = a' ∨ fmt.supportsSignedZero = false ∧ a.significand = 0 ∧ a'.significand = 0)
    (hb : b = b' ∨ fmt.supportsSignedZero = false ∧ b.significand = 0 ∧ b'.significand = 0) :
    roundSum fmt mode a b = roundSum fmt mode a' b' := by
  rcases ha with rfl | ⟨hfmt, ha, ha'⟩ <;> rcases hb with rfl | ⟨hfmt', hb, hb'⟩
  · rfl
  · exact roundSum_congr_right hfmt' mode a hb hb'
  · exact roundSum_congr_left hfmt mode b ha ha'
  · rw [roundSum_congr_left hfmt mode b ha ha', roundSum_congr_right hfmt mode a' hb hb']

/-- The exact sum of the negated operands is zero exactly when the exact sum is. -/
private theorem addDyadic_neg_significand (a b : Numerics.Dyadic) :
    (addDyadic a.neg b.neg).significand = 0 ↔ (addDyadic a b).significand = 0 := by
  rw [← Dyadic.toReal_eq_zero_iff, ← Dyadic.toReal_eq_zero_iff, Dyadic.toReal_addDyadic,
    Dyadic.toReal_addDyadic]
  simp only [Numerics.Dyadic.neg_eq, Numerics.Dyadic.toReal_mk_not_negative]
  constructor <;> intro h <;> linarith

/--
The sign of an exact zero sum mirrors under negation when the two signs agree, and in the two
infinity directions whatever the signs are.
-/
private theorem zeroSumSign_not (mode : IEEERoundingMode) (left right : Bool)
    (h : left = right ∨ mode = .up ∨ mode = .down) :
    mode.zeroSumSign (!left) (!right) = !mode.negate.zeroSumSign left right := by
  cases mode <;> cases left <;> cases right <;>
    simp_all [IEEERoundingMode.zeroSumSign, IEEERoundingMode.negate]

/--
The rounded sum of two negated dyadics is the negated rounded sum in the mirrored direction,
when the format has one zero, or the exact sum is not zero, or the two signs agree, or the
direction is `.up` or `.down`.
-/
private theorem roundSum_neg (mode : IEEERoundingMode) (a b : Numerics.Dyadic)
    (h : fmt.supportsSignedZero = false ∨ (addDyadic a b).significand ≠ 0 ∨
      a.negative = b.negative ∨ mode = .up ∨ mode = .down) :
    roundSum fmt mode a.neg b.neg = neg (roundSum fmt mode.negate a b) := by
  unfold roundSum
  by_cases hzero : (addDyadic a b).significand = 0
  · rw [ite_eq_left ((addDyadic_neg_significand a b).2 hzero), ite_eq_left hzero]
    simp only [zeroForExactSum, Model.neg_zero, Numerics.Dyadic.neg_negative]
    rcases h with hfmt | h
    · exact zero_eq_zero hfmt _ _
    · rw [zeroSumSign_not mode _ _ (h.resolve_left (not_not.2 hzero))]
  · rw [ite_eq_right (mt (addDyadic_neg_significand a b).1 hzero), ite_eq_right hzero,
      show addDyadic a.neg b.neg = (addDyadic a b).neg from
        Numerics.Dyadic.neg_add_neg a b (Or.inl hzero)]
    exact Internal.Directed.roundDyadic_neg mode _

/-- A finite sum is the exact dyadic sum rounded once, in every direction. -/
private theorem add_eq_roundSum (mode : IEEERoundingMode) {x y : Model fmt}
    {dx dy : Numerics.Dyadic} (hdx : toDyadic? x = some dx) (hdy : toDyadic? y = some dy) :
    add x y (mode := mode) = roundSum fmt mode dx dy := by
  by_cases hmode : mode = .nearest
  · subst hmode
    rw [Proof.add_eq_spec, ← roundDyadic_addDyadic]
    simp only [Spec.add, hdx, hdy]
  · exact add_eq_of_toDyadic?_some mode hmode hdx hdy

/-- The premise on a sum of real values and sign bits, read on the decoded dyadics. -/
private theorem sum_premise {x y : Model fmt} {dx dy : Numerics.Dyadic} {mode : IEEERoundingMode}
    (hdx : toDyadic? x = some dx) (hdy : toDyadic? y = some dy)
    (hsum : toReal x + toReal y ≠ 0 ∨ signBit x = signBit y ∨ mode = .up ∨ mode = .down) :
    (addDyadic dx dy).significand ≠ 0 ∨ dx.negative = dy.negative ∨
      mode = .up ∨ mode = .down := by
  rcases hsum with h | h | h
  · refine Or.inl fun hzero => h ?_
    rw [← toReal_addDyadic_of_toDyadic?_some hdx hdy]
    exact (Dyadic.toReal_eq_zero_iff _).2 hzero
  · exact Or.inr (Or.inl (by
      rw [sign_eq_signBit_of_toDyadic?_some hdx, sign_eq_signBit_of_toDyadic?_some hdy, h]))
  · exact Or.inr (Or.inr h)

/--
**Addition is odd on words.** For finite `x` and `y`, `(-x) + (-y)` rounded in the direction
`mode` is the negation of `x + y` rounded in the mirrored direction, bit for bit, when the format
has one zero, or the exact sum is not zero, or the two sign bits agree, or `mode` is one of the
two infinity directions. With two zeros and in another direction an exact zero sum of opposite
signs is `+0`, for `x` and `y` and for `-x` and `-y` alike, and the negation of the first is
`-0`, so the premise cannot be dropped.
-/
theorem add_neg_neg (mode : IEEERoundingMode) {x y : Model fmt} (hx : isFinite x = true)
    (hy : isFinite y = true)
    (hsum : fmt.supportsSignedZero = false ∨ toReal x + toReal y ≠ 0 ∨
      signBit x = signBit y ∨ mode = .up ∨ mode = .down) :
    add (neg x) (neg y) (mode := mode) = neg (add x y (mode := mode.negate)) := by
  obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite hx
  obtain ⟨dy, hdy⟩ := exists_toDyadic?_of_isFinite hy
  rw [add_eq_roundSum mode (toDyadic?_neg_of_toDyadic?_some x hdx)
      (toDyadic?_neg_of_toDyadic?_some y hdy),
    add_eq_roundSum mode.negate hdx hdy,
    roundSum_congr mode (negDyadic_eq_neg_or fmt dx) (negDyadic_eq_neg_or fmt dy)]
  exact roundSum_neg mode dx dy (hsum.imp_right (sum_premise hdx hdy))

/-- Subtraction is addition of the negated subtrahend, in every rounding direction. -/
private theorem sub_eq_add_neg (mode : IEEERoundingMode) (x y : Model fmt) :
    sub x y (mode := mode) = add x (neg y) (mode := mode) := by
  rw [← Internal.Directed.sub_eq, ← Internal.Directed.add_eq]
  rfl

/--
**Subtraction is odd on words.** For finite `x` and `y`, `(-x) - (-y)` rounded in the direction
`mode` is the negation of `x - y` rounded in the mirrored direction, bit for bit, when the format
has one zero, or the exact difference is not zero, or the two sign bits differ, or `mode` is one
of the two infinity directions.
-/
theorem sub_neg_neg (mode : IEEERoundingMode) {x y : Model fmt} (hx : isFinite x = true)
    (hy : isFinite y = true)
    (hdiff : fmt.supportsSignedZero = false ∨ toReal x - toReal y ≠ 0 ∨
      signBit x ≠ signBit y ∨ mode = .up ∨ mode = .down) :
    sub (neg x) (neg y) (mode := mode) = neg (sub x y (mode := mode.negate)) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine add_neg_neg mode hx (by simpa using hy) ?_
  by_cases hfmt : fmt.supportsSignedZero = true
  · rcases hdiff.resolve_left (by simp [hfmt]) with h | h | h
    · exact .inr (.inl (by rwa [toReal_neg y hy, ← _root_.sub_eq_add_neg]))
    · refine .inr (.inr (.inl ?_))
      rw [signBit_neg, ite_eq_left hfmt]
      cases hsx : signBit x <;> cases hsy : signBit y <;> simp_all
    · exact .inr (.inr (.inr h))
  · exact .inl (by simpa using hfmt)

/-! ## Multiplication -/

/-- The exact product of two dyadics, with the exclusive or of their signs. -/
private def product (a b : Numerics.Dyadic) : Numerics.Dyadic :=
  ⟨Bool.xor a.negative b.negative, a.significand * b.significand, a.exponent + b.exponent⟩

/-- Negating the left factor negates the exact product, sign of zero included. -/
private theorem product_neg_left (a b : Numerics.Dyadic) :
    product a.neg b = (product a b).neg := by
  rcases a with ⟨sa, ma, ea⟩
  rcases b with ⟨sb, mb, eb⟩
  cases sa <;> cases sb <;> rfl

/-- Negating the right factor negates the exact product, sign of zero included. -/
private theorem product_neg_right (a b : Numerics.Dyadic) :
    product a b.neg = (product a b).neg := by
  rcases a with ⟨sa, ma, ea⟩
  rcases b with ⟨sb, mb, eb⟩
  cases sa <;> cases sb <;> rfl

/-- The product with the dyadic of a negated word, on the left, is the negated product or, for
the zero of a format with one zero, a product with a zero significand like it. -/
private theorem product_negDyadic_left (fmt : FloatFormat) (a b : Numerics.Dyadic) :
    product (negDyadic fmt a) b = (product a b).neg ∨
      fmt.supportsSignedZero = false ∧ (product (negDyadic fmt a) b).significand = 0 ∧
        (product a b).neg.significand = 0 := by
  rcases negDyadic_eq_neg_or fmt a with h | ⟨hfmt, h, h'⟩
  · exact .inl (by rw [h, product_neg_left])
  · refine .inr ⟨hfmt, ?_, ?_⟩
    · change (negDyadic fmt a).significand * b.significand = 0
      rw [h, Nat.zero_mul]
    · change a.significand * b.significand = 0
      rw [show a.significand = 0 from h', Nat.zero_mul]

/-- The product with the dyadic of a negated word, on the right. -/
private theorem product_negDyadic_right (fmt : FloatFormat) (a b : Numerics.Dyadic) :
    product a (negDyadic fmt b) = (product a b).neg ∨
      fmt.supportsSignedZero = false ∧ (product a (negDyadic fmt b)).significand = 0 ∧
        (product a b).neg.significand = 0 := by
  rcases negDyadic_eq_neg_or fmt b with h | ⟨hfmt, h, h'⟩
  · exact .inl (by rw [h, product_neg_right])
  · refine .inr ⟨hfmt, ?_, ?_⟩
    · change a.significand * (negDyadic fmt b).significand = 0
      rw [h, Nat.mul_zero]
    · change a.significand * b.significand = 0
      rw [show b.significand = 0 from h', Nat.mul_zero]

/-- Directed rounding of two dyadics that are equal or, in a format with one zero, both have a
zero significand, gives one word up to the sign of a zero, which negation absorbs. -/
private theorem roundDyadic_eq_neg_of_or (mode : IEEERoundingMode) {d e : Numerics.Dyadic}
    (h : d = e.neg ∨ fmt.supportsSignedZero = false ∧ d.significand = 0 ∧
      e.neg.significand = 0) :
    Internal.Directed.roundDyadic fmt mode d =
      neg (Internal.Directed.roundDyadic fmt mode.negate e) := by
  rcases h with rfl | ⟨hfmt, hd, he⟩
  · exact Internal.Directed.roundDyadic_neg mode e
  · rcases d with ⟨sd, md, ed⟩
    rcases e with ⟨se, me, ee⟩
    obtain rfl : md = 0 := hd
    obtain rfl : me = 0 := he
    rw [Internal.Directed.roundDyadic_zero, Internal.Directed.roundDyadic_zero, Model.neg_zero]
    exact zero_eq_zero hfmt _ _

/-- A finite product is the exact dyadic product rounded once, in every direction. -/
private theorem mul_eq_roundDyadic (mode : IEEERoundingMode) {x y : Model fmt}
    {dx dy : Numerics.Dyadic} (hdx : toDyadic? x = some dx) (hdy : toDyadic? y = some dy) :
    mul x y (mode := mode) = Internal.Directed.roundDyadic fmt mode (product dx dy) := by
  by_cases hmode : mode = .nearest
  · subst hmode
    change mul x y = roundDyadic fmt _
    rw [Proof.mul_eq_spec]
    simp only [Spec.mul, hdx, hdy]
    split_ifs with hzero
    · have hproduct : dx.significand * dy.significand = 0 := by
        simpa [Nat.mul_eq_zero] using hzero
      rw [product, hproduct]
      exact (Internal.Directed.roundDyadic_zero fmt .nearest _ _).symm
    · rfl
  · exact mul_eq_of_toDyadic?_some mode hmode hdx hdy

/--
**Multiplication is odd on words.** For finite `x` and `y`, in every encoding, `(-x) * y` rounded
in the direction `mode` is the negation of `x * y` rounded in the mirrored direction, bit for
bit. There is no exception: a zero product carries the exclusive or of the operand signs, and is
the one zero of a format with one.
-/
theorem mul_neg_left (mode : IEEERoundingMode) {x y : Model fmt} (hx : isFinite x = true)
    (hy : isFinite y = true) :
    mul (neg x) y (mode := mode) = neg (mul x y (mode := mode.negate)) := by
  obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite hx
  obtain ⟨dy, hdy⟩ := exists_toDyadic?_of_isFinite hy
  rw [mul_eq_roundDyadic mode (toDyadic?_neg_of_toDyadic?_some x hdx) hdy,
    mul_eq_roundDyadic mode.negate hdx hdy]
  exact roundDyadic_eq_neg_of_or mode (product_negDyadic_left fmt dx dy)

/--
For finite `x` and `y`, in every encoding, `x * (-y)` rounded in the direction `mode` is the
negation of `x * y` rounded in the mirrored direction, bit for bit.
-/
theorem mul_neg_right (mode : IEEERoundingMode) {x y : Model fmt} (hx : isFinite x = true)
    (hy : isFinite y = true) :
    mul x (neg y) (mode := mode) = neg (mul x y (mode := mode.negate)) := by
  obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite hx
  obtain ⟨dy, hdy⟩ := exists_toDyadic?_of_isFinite hy
  rw [mul_eq_roundDyadic mode hdx (toDyadic?_neg_of_toDyadic?_some y hdy),
    mul_eq_roundDyadic mode.negate hdx hdy]
  exact roundDyadic_eq_neg_of_or mode (product_negDyadic_right fmt dx dy)

/-! ## Fused multiply-add -/

/-- A finite fused multiply-add is the exact dyadic `x * y + z` rounded once, in every direction. -/
private theorem fma_eq_roundSum (mode : IEEERoundingMode) {x y z : Model fmt}
    {dx dy dz : Numerics.Dyadic}
    (hdx : toDyadic? x = some dx) (hdy : toDyadic? y = some dy) (hdz : toDyadic? z = some dz) :
    fma x y z (mode := mode) = roundSum fmt mode (product dx dy) dz := by
  by_cases hmode : mode = .nearest
  · subst hmode
    have hx := isFinite_eq_true_of_toDyadic?_some hdx
    have hy := isFinite_eq_true_of_toDyadic?_some hdy
    have hz := isFinite_eq_true_of_toDyadic?_some hdz
    rw [Proof.fma_eq_spec, ← roundDyadic_addDyadic]
    simp [Spec.fma, product, chooseNaN3_none_of_isFinite x y z hx hy hz,
      isInfinite_eq_false_of_isFinite_eq_true x hx, isInfinite_eq_false_of_isFinite_eq_true y hy,
      isInfinite_eq_false_of_isFinite_eq_true z hz, hdx, hdy, hdz]
  · exact fma_eq_of_toDyadic?_some mode hmode hdx hdy hdz

/-- The premise on `x * y + z` and the sign bits, read on the decoded dyadics. -/
private theorem fma_premise {x y z : Model fmt} {dx dy dz : Numerics.Dyadic}
    {mode : IEEERoundingMode}
    (hdx : toDyadic? x = some dx) (hdy : toDyadic? y = some dy) (hdz : toDyadic? z = some dz)
    (hsum : toReal x * toReal y + toReal z ≠ 0 ∨ (signBit x != signBit y) = signBit z ∨
      mode = .up ∨ mode = .down) :
    (addDyadic (product dx dy) dz).significand ≠ 0 ∨
      (product dx dy).negative = dz.negative ∨ mode = .up ∨ mode = .down := by
  rcases hsum with h | h | h
  · refine Or.inl fun hzero => h ?_
    have hreal := (Dyadic.toReal_eq_zero_iff _).2 hzero
    rw [Dyadic.toReal_addDyadic, product, toReal_mulDyadic_of_toDyadic?_some hdx hdy] at hreal
    simpa [toReal_eq, hdz] using hreal
  · refine Or.inr (Or.inl ?_)
    change Bool.xor dx.negative dy.negative = dz.negative
    rw [sign_eq_signBit_of_toDyadic?_some hdx, sign_eq_signBit_of_toDyadic?_some hdy,
      sign_eq_signBit_of_toDyadic?_some hdz, ← h]
  · exact Or.inr (Or.inr h)

/--
**Fused multiply-add is odd on words.** For finite `x`, `y` and `z`, `(-x) * y + (-z)` rounded
once in the direction `mode` is the negation of `x * y + z` rounded once in the mirrored
direction, bit for bit, when the format has one zero, or the exact value is not zero, or the
sign of the product (the exclusive or of the sign bits of `x` and `y`) is the sign bit of `z`, or
`mode` is one of the two infinity directions.
-/
theorem fma_neg_left (mode : IEEERoundingMode) {x y z : Model fmt} (hx : isFinite x = true)
    (hy : isFinite y = true) (hz : isFinite z = true)
    (hsum : fmt.supportsSignedZero = false ∨ toReal x * toReal y + toReal z ≠ 0 ∨
      (signBit x != signBit y) = signBit z ∨ mode = .up ∨ mode = .down) :
    fma (neg x) y (neg z) (mode := mode) = neg (fma x y z (mode := mode.negate)) := by
  obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite hx
  obtain ⟨dy, hdy⟩ := exists_toDyadic?_of_isFinite hy
  obtain ⟨dz, hdz⟩ := exists_toDyadic?_of_isFinite hz
  rw [fma_eq_roundSum mode (toDyadic?_neg_of_toDyadic?_some x hdx) hdy
      (toDyadic?_neg_of_toDyadic?_some z hdz),
    fma_eq_roundSum mode.negate hdx hdy hdz,
    roundSum_congr mode (product_negDyadic_left fmt dx dy) (negDyadic_eq_neg_or fmt dz)]
  exact roundSum_neg mode _ dz (hsum.imp_right (fma_premise hdx hdy hdz))

/--
For finite `x`, `y` and `z`, `x * (-y) + (-z)` rounded once in the direction `mode` is the
negation of `x * y + z` rounded once in the mirrored direction, bit for bit, under the premise
of `fma_neg_left`.
-/
theorem fma_neg_right (mode : IEEERoundingMode) {x y z : Model fmt} (hx : isFinite x = true)
    (hy : isFinite y = true) (hz : isFinite z = true)
    (hsum : fmt.supportsSignedZero = false ∨ toReal x * toReal y + toReal z ≠ 0 ∨
      (signBit x != signBit y) = signBit z ∨ mode = .up ∨ mode = .down) :
    fma x (neg y) (neg z) (mode := mode) = neg (fma x y z (mode := mode.negate)) := by
  obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite hx
  obtain ⟨dy, hdy⟩ := exists_toDyadic?_of_isFinite hy
  obtain ⟨dz, hdz⟩ := exists_toDyadic?_of_isFinite hz
  rw [fma_eq_roundSum mode hdx (toDyadic?_neg_of_toDyadic?_some y hdy)
      (toDyadic?_neg_of_toDyadic?_some z hdz),
    fma_eq_roundSum mode.negate hdx hdy hdz,
    roundSum_congr mode (product_negDyadic_right fmt dx dy) (negDyadic_eq_neg_or fmt dz)]
  exact roundSum_neg mode _ dz (hsum.imp_right (fma_premise hdx hdy hdz))

/-! ## Division -/

/-- Negation exchanges the overflow results of the two signs in a rounding direction. -/
theorem neg_directedOverflow (fmt : FloatFormat) (sign roundMagnitudeUp : Bool) :
    neg (directedOverflow fmt sign roundMagnitudeUp) =
      directedOverflow fmt (!sign) roundMagnitudeUp := by
  cases roundMagnitudeUp <;> simp [directedOverflow, neg_nativeOverflow]

/--
**Nearest-even rounding of a rational is odd on words.** The rounding of
`-(numerator / denominator) * 2 ^ exponent` is the negated word of the rounding of
`(numerator / denominator) * 2 ^ exponent`, for every nonzero denominator and in every encoding.
-/
theorem roundRatScaled_not (sign : Bool) (numerator : Nat) {denominator : Nat}
    (hdenominator : denominator ≠ 0) (exponent : Int) :
    roundRatScaled fmt (!sign) numerator denominator exponent =
      neg (roundRatScaled fmt sign numerator denominator exponent) := by
  by_cases hieee : fmt.isIEEE = true
  · have h := roundRatScaled_true_eq_neg_false fmt numerator denominator exponent hieee
      hdenominator
    cases sign
    · exact h
    · rw [h, neg_neg]
      rfl
  · simp only [roundRatScaled, dite_eq_right hieee]
    unfold roundRatScaledGeneral
    simp only [show (denominator == 0) = false by simp [hdenominator], Bool.false_eq_true,
      ite_false]
    split_ifs with hnumerator hoverflow hunderflow hsubnormal
    · simp [Model.neg_zero]
    · simp [neg_nativeOverflow]
    · simp [Model.neg_zero]
    · simp [Model.neg_zero, neg_packRoundedSubnormal]
    · simp [neg_nativeOverflow, neg_packRoundedNormal _ _ _ _ (Or.inr (not_lt.1 hsubnormal))]

/-- Negation flips the sign that a rational magnitude rounded up or down carries, in every
encoding. -/
theorem neg_roundRatMagnitudeDirectedScaled (roundMagnitudeUp sign : Bool) (numerator : Nat)
    {denominator : Nat} (hdenominator : denominator ≠ 0) (exponent : Int) :
    neg (roundRatMagnitudeDirectedScaled fmt roundMagnitudeUp sign numerator denominator
        exponent) =
      roundRatMagnitudeDirectedScaled fmt roundMagnitudeUp (!sign) numerator denominator
        exponent := by
  unfold roundRatMagnitudeDirectedScaled
  simp only [show (denominator == 0) = false by simp [hdenominator], Bool.false_eq_true,
    ite_false]
  cases sign <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs with hnumerator hoverflow hunderflow hup hsubnormal <;>
    first
      | (simp [Model.neg_zero, neg_directedOverflow, neg_packRoundedSubnormal]; done)
      | simp [neg_directedOverflow, neg_packRoundedNormal _ _ _ _ (Or.inr (not_lt.1 ‹_›))]

namespace Internal.Directed

/--
**Directed rounding of a rational is odd on words.** Rounding
`-(numerator / denominator) * 2 ^ exponent` in the direction `mode` gives the negation of the
word that rounds `(numerator / denominator) * 2 ^ exponent` in the mirrored direction, for every
nonzero denominator and in every encoding.
-/
theorem roundRatScaled_not (mode : IEEERoundingMode) (sign : Bool) (numerator : Nat)
    {denominator : Nat} (hdenominator : denominator ≠ 0) (exponent : Int) :
    roundRatScaled fmt mode (!sign) numerator denominator exponent =
      neg (roundRatScaled fmt mode.negate sign numerator denominator exponent) := by
  cases mode
  case nearest => exact Model.roundRatScaled_not sign numerator hdenominator exponent
  case nearestAway =>
    change roundRatNearestAwayScaled fmt (!sign) numerator denominator exponent =
      neg (roundRatNearestAwayScaled fmt sign numerator denominator exponent)
    unfold roundRatNearestAwayScaled
    split_ifs
    · exact (neg_roundRatMagnitudeDirectedScaled true sign numerator hdenominator exponent).symm
    · exact Model.roundRatScaled_not sign numerator hdenominator exponent
  case towardZero =>
    exact (neg_roundRatMagnitudeDirectedScaled false sign numerator hdenominator exponent).symm
  case up =>
    change roundRatMagnitudeDirectedScaled fmt (!(!sign)) (!sign) numerator denominator exponent =
      neg (roundRatMagnitudeDirectedScaled fmt sign sign numerator denominator exponent)
    rw [Bool.not_not, neg_roundRatMagnitudeDirectedScaled sign sign numerator hdenominator]
  case down =>
    exact (neg_roundRatMagnitudeDirectedScaled (!sign) sign numerator hdenominator exponent).symm
  case away =>
    exact (neg_roundRatMagnitudeDirectedScaled true sign numerator hdenominator exponent).symm

/-- A zero numerator over a nonzero denominator rounds to the zero of its sign, in every
direction. -/
theorem roundRatScaled_zero (mode : IEEERoundingMode) (sign : Bool) {denominator : Nat}
    (hdenominator : denominator ≠ 0) (exponent : Int) :
    roundRatScaled fmt mode sign 0 denominator exponent = zero fmt sign := by
  have hmagnitude (up : Bool) :
      roundRatMagnitudeDirectedScaled fmt up sign 0 denominator exponent = zero fmt sign := by
    simp [roundRatMagnitudeDirectedScaled, hdenominator]
  cases mode
  case nearest => exact Model.roundRatScaled_num_zero fmt sign denominator exponent hdenominator
  case nearestAway =>
    change roundRatNearestAwayScaled fmt sign 0 denominator exponent = _
    unfold roundRatNearestAwayScaled
    split_ifs
    · exact hmagnitude true
    · exact Model.roundRatScaled_num_zero fmt sign denominator exponent hdenominator
  all_goals exact hmagnitude _

end Internal.Directed

/-- A finite quotient by a nonzero divisor is the exact rational rounded once in every direction. -/
private theorem div_eq_roundRatScaled (mode : IEEERoundingMode) {x y : Model fmt}
    {dx dy : Numerics.Dyadic} (hdx : toDyadic? x = some dx) (hdy : toDyadic? y = some dy)
    (hy0 : isZero y = false) :
    div x y (mode := mode) =
      Internal.Directed.roundRatScaled fmt mode (Bool.xor dx.negative dy.negative)
        dx.significand dy.significand (dx.exponent - dy.exponent) := by
  by_cases hmode : mode = .nearest
  · subst hmode
    have hden := significand_ne_zero_of_toDyadic?_some_of_isZero_eq_false hdy hy0
    change div x y = roundRatScaled fmt _ _ _ _
    rw [Proof.div_eq_spec]
    simp only [Spec.div, hdx, hdy, beq_iff_eq, hden, ite_false]
    split_ifs with hnum
    · rw [hnum, roundRatScaled_num_zero _ _ _ _ hden]
    · rfl
  · exact div_eq_of_toDyadic?_some mode hmode hdx hdy hy0

/-- A finite nonzero value over a zero is the overflow value of the two signs in every direction. -/
private theorem div_of_isZero_right (mode : IEEERoundingMode) {x y : Model fmt}
    (hx : isFinite x = true) (hx0 : isZero x = false) (hy0 : isZero y = true) :
    div x y (mode := mode) = nativeOverflow fmt (signBit x != signBit y) := by
  have hy := isFinite_eq_true_of_isZero_eq_true y hy0
  obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite hx
  have hdy := toDyadic?_eq_zero_of_isZero_eq_true y hy0
  have hnum := significand_ne_zero_of_toDyadic?_some_of_isZero_eq_false hdx hx0
  have hchoose := chooseNaN2_none_of_isFinite x y hx hy
  have hxInf := isInfinite_eq_false_of_isFinite_eq_true x hx
  have hyInf := isInfinite_eq_false_of_isFinite_eq_true y hy
  cases mode
  case nearest =>
    change div x y = _
    rw [Proof.div_eq_spec]
    simp [Spec.div, hdx, hdy, hnum, sign_eq_signBit_of_toDyadic?_some hdx]
  all_goals simp [div, Internal.Directed.div, hchoose, hxInf, hyInf, hx0, hy0]

/-- A zero over a zero is the invalid result, in every direction. -/
private theorem div_of_isZero_of_isZero (mode : IEEERoundingMode) {x y : Model fmt}
    (hx0 : isZero x = true) (hy0 : isZero y = true) :
    div x y (mode := mode) = invalidResult fmt := by
  have hx := isFinite_eq_true_of_isZero_eq_true x hx0
  have hy := isFinite_eq_true_of_isZero_eq_true y hy0
  have hdx := toDyadic?_eq_zero_of_isZero_eq_true x hx0
  have hdy := toDyadic?_eq_zero_of_isZero_eq_true y hy0
  have hchoose := chooseNaN2_none_of_isFinite x y hx hy
  have hxInf := isInfinite_eq_false_of_isFinite_eq_true x hx
  have hyInf := isInfinite_eq_false_of_isFinite_eq_true y hy
  cases mode
  case nearest =>
    change div x y = _
    rw [Proof.div_eq_spec]
    simp [Spec.div, hdx, hdy]
  all_goals simp [div, Internal.Directed.div, hchoose, hxInf, hyInf, hx0, hy0]

/-- In a format with one zero, negation keeps the invalid result and the overflow results,
which are its NaN. -/
private theorem neg_invalidResult (hfmt : fmt.supportsSignedZero = false) :
    neg (invalidResult fmt) = invalidResult fmt ∧
      ∀ left right : Bool, nativeOverflow fmt left = nativeOverflow fmt right := by
  have hencoding : fmt.encoding = .finiteUnsignedZero := by
    simpa [FloatFormat.supportsSignedZero] using hfmt
  have hnan : isNaN (invalidResult fmt) = true := by
    simp [invalidResult, hencoding, isNaN, negZero, ofBits]
  exact ⟨neg_eq_self_of_not_supportsSignedZero_of_isNaN _ hfmt hnan, fun _ _ => by
    simp [nativeOverflow, hencoding]⟩

/--
**Division is odd on words.** For finite `x` and `y`, `(-x) / y` rounded in the direction `mode`
is the negation of `x / y` rounded in the mirrored direction, bit for bit, when the format has
one zero or the operands are not both zero. A zero quotient and the overflow value of a division
by zero carry the exclusive or of the operand signs. With two zeros, `0 / 0` is left out: its
result is the canonical NaN for `x`, `y` and for `-x`, `y` alike, and negation flips the sign
bit of that NaN.
-/
theorem div_neg_left (mode : IEEERoundingMode) {x y : Model fmt} (hx : isFinite x = true)
    (hy : isFinite y = true)
    (hzero : fmt.supportsSignedZero = false ∨ isZero x = false ∨ isZero y = false) :
    div (neg x) y (mode := mode) = neg (div x y (mode := mode.negate)) := by
  obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite hx
  obtain ⟨dy, hdy⟩ := exists_toDyadic?_of_isFinite hy
  cases hy0 : isZero y
  · have hden := significand_ne_zero_of_toDyadic?_some_of_isZero_eq_false hdy hy0
    rw [div_eq_roundRatScaled mode (toDyadic?_neg_of_toDyadic?_some x hdx) hdy hy0,
      div_eq_roundRatScaled mode.negate hdx hdy hy0]
    rcases negDyadic_eq_neg_or fmt dx with h | ⟨hfmt, h, h'⟩
    · have hsign : Bool.xor dx.neg.negative dy.negative = !Bool.xor dx.negative dy.negative := by
        rw [Numerics.Dyadic.neg_negative]
        cases dx.negative <;> cases dy.negative <;> rfl
      rw [h, hsign]
      exact Internal.Directed.roundRatScaled_not mode _ _ hden _
    · rw [h, show dx.significand = 0 from h', Internal.Directed.roundRatScaled_zero _ _ hden,
        Internal.Directed.roundRatScaled_zero _ _ hden, Model.neg_zero]
      exact zero_eq_zero hfmt _ _
  · by_cases hx0 : isZero x = true
    · have hfmt : fmt.supportsSignedZero = false :=
        hzero.resolve_right (by simp [hx0, hy0])
      rw [neg_eq_self_of_not_supportsSignedZero_of_isZero x hfmt hx0,
        div_of_isZero_of_isZero mode hx0 hy0, div_of_isZero_of_isZero mode.negate hx0 hy0,
        (neg_invalidResult hfmt).1]
    · have hx0 : isZero x = false := Bool.eq_false_of_not_eq_true hx0
      rw [div_of_isZero_right mode (by simpa using hx) (by simpa using hx0) hy0,
        div_of_isZero_right mode.negate hx hx0 hy0, neg_nativeOverflow]
      by_cases hfmt : fmt.supportsSignedZero = true
      · rw [signBit_neg, ite_eq_left hfmt]
        cases signBit x <;> cases signBit y <;> rfl
      · exact (neg_invalidResult (by simpa using hfmt)).2 _ _

/--
For finite `x` and `y`, `x / (-y)` rounded in the direction `mode` is the negation of `x / y`
rounded in the mirrored direction, bit for bit, when the format has one zero or the operands are
not both zero.
-/
theorem div_neg_right (mode : IEEERoundingMode) {x y : Model fmt} (hx : isFinite x = true)
    (hy : isFinite y = true)
    (hzero : fmt.supportsSignedZero = false ∨ isZero x = false ∨ isZero y = false) :
    div x (neg y) (mode := mode) = neg (div x y (mode := mode.negate)) := by
  obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite hx
  obtain ⟨dy, hdy⟩ := exists_toDyadic?_of_isFinite hy
  cases hy0 : isZero y
  · have hden := significand_ne_zero_of_toDyadic?_some_of_isZero_eq_false hdy hy0
    have hneg : negDyadic fmt dy = dy.neg :=
      (negDyadic_eq_neg_or fmt dy).resolve_right fun h => hden h.2.2
    rw [div_eq_roundRatScaled mode hdx (hneg ▸ toDyadic?_neg_of_toDyadic?_some y hdy)
        (by simpa using hy0),
      div_eq_roundRatScaled mode.negate hdx hdy hy0]
    have hsign : Bool.xor dx.negative dy.neg.negative = !Bool.xor dx.negative dy.negative := by
      rw [Numerics.Dyadic.neg_negative]
      cases dx.negative <;> cases dy.negative <;> rfl
    rw [hsign]
    exact Internal.Directed.roundRatScaled_not mode _ _ hden _
  · by_cases hfmt : fmt.supportsSignedZero = true
    · have hx0 : isZero x = false :=
        (hzero.resolve_left (by simp [hfmt])).resolve_right (by simp [hy0])
      rw [div_of_isZero_right mode hx hx0 (by simpa using hy0),
        div_of_isZero_right mode.negate hx hx0 hy0, neg_nativeOverflow, signBit_neg,
        ite_eq_left hfmt]
      cases signBit x <;> cases signBit y <;> rfl
    · have hfmt : fmt.supportsSignedZero = false := by simpa using hfmt
      rw [neg_eq_self_of_not_supportsSignedZero_of_isZero y hfmt hy0]
      by_cases hx0 : isZero x = true
      · rw [div_of_isZero_of_isZero mode hx0 hy0, div_of_isZero_of_isZero mode.negate hx0 hy0,
          (neg_invalidResult hfmt).1]
      · have hx0 : isZero x = false := Bool.eq_false_of_not_eq_true hx0
        rw [div_of_isZero_right mode hx hx0 hy0, div_of_isZero_right mode.negate hx hx0 hy0,
          neg_nativeOverflow]
        exact (neg_invalidResult hfmt).2 _ _

/-! ## Conversion between formats -/

/--
**Conversion between formats is odd on words.** For a finite `x`, the cast of `-x` rounded in the
direction `mode` is the negation of the cast of `x` rounded in the mirrored direction, bit for
bit: for a widening, a rounded narrowing and an overflow alike, and for a zero when the source
has two zeros or the destination has one. The zero of a source with one zero is left out when
the destination has two: its cast is `+0` and negation keeps it, while the negated cast is `-0`.
-/
theorem cast_neg {src dst : FloatFormat} (mode : IEEERoundingMode) {x : Model src}
    (hx : isFinite x = true)
    (hzero : src.supportsSignedZero = true ∨ dst.supportsSignedZero = false ∨
      isZero x = false) :
    cast src dst (neg x) mode = neg (cast src dst x mode.negate) := by
  obtain ⟨d, hd⟩ := exists_toDyadic?_of_isFinite hx
  cases hwidens : KernelPath.widens src dst
  · rw [KernelPath.cast_of_finite mode (neg x) _ (toDyadic?_neg_of_toDyadic?_some x hd) hwidens,
      KernelPath.cast_of_finite mode.negate x d hd hwidens]
    refine roundDyadic_eq_neg_of_or mode ?_
    rcases negDyadic_eq_neg_or src d with h | ⟨hsrc, h, h'⟩
    · exact .inl h
    · refine .inr ⟨?_, h, h'⟩
      rcases hzero with hsigned | hdst | hx0
      · simp [hsrc] at hsigned
      · exact hdst
      · exact absurd (show d.significand = 0 from h')
          (significand_ne_zero_of_toDyadic?_some_of_isZero_eq_false hd hx0)
  · obtain ⟨hexp, hbias, hencoding, hfrac⟩ := of_decide_eq_true hwidens
    have hsigned : src.supportsSignedZero = dst.supportsSignedZero := by
      simp [FloatFormat.supportsSignedZero, hencoding]
    rw [cast_eq_widenExact_of_compatibleWidening (neg x) hexp hbias hencoding hfrac
        (by simpa using hx) mode,
      cast_eq_widenExact_of_compatibleWidening x hexp hbias hencoding hfrac hx mode.negate]
    by_cases hdst : dst.supportsSignedZero = true
    · simp only [widenExact, signBit_neg, hsigned, hdst, ite_true, expField_neg, fracField_neg,
        neg_ofFields_of_supportsSignedZero dst hdst]
    · have hsrc : src.supportsSignedZero = false := by simpa [hsigned] using hdst
      by_cases hx0 : isZero x = true
      · have hfields := fields_eq_zero_of_isZero hx0
        rw [neg_eq_self_of_not_supportsSignedZero_of_isZero x hsrc hx0]
        refine (neg_eq_self_of_not_supportsSignedZero_of_isZero _ (by simpa using hdst) ?_).symm
        have hbit : signBit x = false := by
          have hencodingSrc : src.encoding = .finiteUnsignedZero := by
            simpa [FloatFormat.supportsSignedZero] using hsrc
          have hbits : x.bits = 0 := by simpa [isZero, hencodingSrc] using hx0
          unfold signBit
          rw [hbits]
          simp
        simp only [widenExact, hfields.1, hfields.2, hbit]
        rw [show Nat.shiftLeft 0 (dst.fracWidth - src.fracWidth) = 0 from Nat.zero_shiftLeft _,
          isZero_ofFields dst false 0 0 (Nat.two_pow_pos _) (Nat.two_pow_pos _)]
        cases dst.encoding <;> rfl
      · have hx0 : isZero x = false := Bool.eq_false_of_not_eq_true hx0
        have hnan := isNaN_eq_false_of_isFinite_eq_true x hx
        have hfields : ¬(expField x = 0 ∧ fracField x = 0) := fun h =>
          absurd ((isZero_iff_fields_of_isFinite hx).2 h) (by simp [hx0])
        have hexponent : expField x < 2 ^ dst.expWidth := hexp ▸ expField_lt_pow2 x
        have hfraction :
            Nat.shiftLeft (fracField x) (dst.fracWidth - src.fracWidth) < 2 ^ dst.fracWidth := by
          have hlt := fracField_lt_pow2 x
          change fracField x <<< (dst.fracWidth - src.fracWidth) < _
          rw [Nat.shiftLeft_eq]
          calc fracField x * 2 ^ (dst.fracWidth - src.fracWidth)
              < 2 ^ src.fracWidth * 2 ^ (dst.fracWidth - src.fracWidth) :=
                Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
            _ = 2 ^ dst.fracWidth := by rw [← Nat.pow_add]; congr 1; omega
        simp only [widenExact, signBit_neg, hsrc, hnan, hx0, Bool.or_self, Bool.false_eq_true,
          ite_false, expField_neg, fracField_neg]
        refine (neg_ofFields_of_fields_ne_zero dst (signBit x) _ _ ?_).symm
        rw [Nat.mod_eq_of_lt hexponent, Nat.mod_eq_of_lt hfraction]
        by_contra hboth
        have hboth := not_or.1 hboth
        refine hfields ⟨not_not.1 hboth.1, ?_⟩
        have hshifted : fracField x <<< (dst.fracWidth - src.fracWidth) = 0 := not_not.1 hboth.2
        rw [Nat.shiftLeft_eq, Nat.mul_eq_zero] at hshifted
        exact hshifted.resolve_right (Nat.two_pow_pos _).ne'

end Model
end FloatLib.Floats.Formats.BinaryInterchange
