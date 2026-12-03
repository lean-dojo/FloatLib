/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Proof
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rounded

import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Exact
import FloatLib.Floats.Formats.BinaryInterchange.KernelPath.Cast
import FloatLib.Floats.Formats.BinaryInterchange.Operations.Classification.Predicates

/-!
# Conversion in every direction, and exact conversion into a larger format

A finite value cast into an IEEE format is rounded once, in whichever of the six directions the
cast is called with (`cast_finite_roundAt`). So the cast is monotone (`toReal_cast_mono`), and
when the destination holds every finite value of the source it does not round at all.

## Main definitions

* `FloatFormat.Extends src dst`: `dst` has at least the precision of `src`, a grid at least as
  fine at the bottom of the range, and a largest finite value at least as large. It is decidable
  from the two descriptors (`FloatFormat.toReal_posMaxFinite_le_iff`), so `by decide` proves it
  for a pair of concrete formats: binary16, bfloat16, E4M3 and E5M2 into binary32 and binary64,
  binary32 into binary64.

## Main statements

For `src.Extends dst`, an IEEE destination and a finite `x`, in every rounding direction:

* `isFinite_cast_of_extends`, `cast_exact_of_extends`: the cast is finite and has the real value
  of `x`.
* `cast_eq_cast_nearest_of_extends`: the cast is the same word in every direction.
* `cast_cast_of_extends`: casting back into an IEEE source returns `x`, bit for bit, signed zeros
  included.

`cast_of_isZero` is about zeros in every encoding: a zero is the zero of its sign bit
(`eq_zero_of_isZero`), and its cast is the destination's zero of that sign.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange

namespace Model

open FloatLib.Floats.Formats

/-! ## Zeros -/

/-- The cast of a zero is the destination's zero of the same sign, in every direction. -/
theorem cast_of_isZero {src dst : FloatFormat} (mode : IEEERoundingMode) {x : Model src}
    (hzero : isZero x = true) : cast src dst x mode = zero dst (signBit x) := by
  have hd := toDyadic?_eq_zero_of_isZero_eq_true x hzero
  cases hwidens : KernelPath.widens src dst
  · rw [KernelPath.cast_of_finite mode x _ hd hwidens, Internal.Directed.roundDyadic_zero]
  · obtain ⟨hexp, hbias, hencoding, hfrac⟩ := of_decide_eq_true hwidens
    have hx := isFinite_eq_true_of_isZero_eq_true x hzero
    obtain ⟨he, hf⟩ := (isZero_iff_fields_of_isFinite hx).1 hzero
    rw [cast_eq_widenExact_of_compatibleWidening x hexp hbias hencoding hfrac hx mode]
    simp only [widenExact, he, hf]
    cases hsign : signBit x
    · simp [zero]
    · have hsigned : dst.supportsSignedZero = true := by
        by_contra hunsigned
        have hsrc : src.encoding = .finiteUnsignedZero := by
          simpa [FloatFormat.supportsSignedZero, ← hencoding] using hunsigned
        have hbits : x.bits = 0 := by simpa [isZero, hsrc] using hzero
        simp [signBit, hbits] at hsign
      simp [zero, hsigned]

/-! ## Every direction -/

/--
**A finite cast is one rounding in every direction.** For an IEEE destination and a finite `x`
of any source format whose magnitude is within the destination's largest finite value, the cast
in the direction `mode` is finite and denotes `roundAt dst (toReal x) mode`.
-/
theorem cast_finite_roundAt {src dst : FloatFormat} (hdst : dst.isIEEE = true)
    (mode : IEEERoundingMode) {x : Model src} (hx : isFinite x = true)
    (hbound : |toReal x| ≤ toReal (posMaxFinite dst)) :
    isFinite (cast src dst x mode) = true ∧
      toReal (cast src dst x mode) = roundAt dst (toReal x) mode := by
  cases hwidens : KernelPath.widens src dst
  · obtain ⟨d, hd⟩ := exists_toDyadic?_of_isFinite hx
    have hreal : d.toReal = toReal x := by rw [toReal_eq, hd]
    rw [KernelPath.cast_of_finite mode x d hd hwidens, ← hreal]
    exact Internal.Directed.roundDyadic_finite_roundAt dst hdst mode d (hreal ▸ hbound)
  · obtain ⟨hexp, hbias, hencoding, hfrac⟩ := of_decide_eq_true hwidens
    rw [cast_eq_widenExact_of_compatibleWidening x hexp hbias hencoding hfrac hx mode]
    refine ⟨isFinite_widenExact x hexp hbias hencoding hfrac hx, ?_⟩
    rw [toReal_widenExact x hexp hbias hencoding hfrac hx, roundAt_eq_round]
    exact (Flocq.round_preserves_generic _ _
      (genericFormat_of_compatibleWidening hbias hfrac
        (toReal_genericFormat_of_isFinite x hx))).symm

/--
**The cast is monotone in every direction.** For an IEEE destination and finite `x` and `y`
within its largest finite value, `toReal x ≤ toReal y` gives the same order of the two casts.
-/
theorem toReal_cast_mono {src dst : FloatFormat} (hdst : dst.isIEEE = true)
    (mode : IEEERoundingMode) {x y : Model src} (hx : isFinite x = true)
    (hy : isFinite y = true) (hxbound : |toReal x| ≤ toReal (posMaxFinite dst))
    (hybound : |toReal y| ≤ toReal (posMaxFinite dst)) (hxy : toReal x ≤ toReal y) :
    toReal (cast src dst x mode) ≤ toReal (cast src dst y mode) := by
  rw [(cast_finite_roundAt hdst mode hx hxbound).2, (cast_finite_roundAt hdst mode hy hybound).2]
  exact roundAt_mono dst hxy mode

end Model

/-! ## A destination that holds every finite value of the source -/

namespace FloatFormat

/--
`src.Extends dst`: every finite value of `src` is a finite value of `dst`. The destination has at
least the precision of the source, its grid reaches at least as far down, and its largest finite
value is at least the source's.

The proposition is decidable from the two descriptors (`toReal_posMaxFinite_le_iff` turns the
third condition into a comparison of natural numbers), so `by decide` proves it for a pair of
concrete formats.
-/
def Extends (src dst : FloatFormat) : Prop :=
  src.fracWidth ≤ dst.fracWidth ∧ dst.minSubnormalExponent ≤ src.minSubnormalExponent ∧
    Model.toReal (Model.posMaxFinite src) ≤ Model.toReal (Model.posMaxFinite dst)

/--
The largest finite values of two formats compare as natural numbers. The largest finite value of
a format is `(2 ^ fracWidth + maxFiniteFracField) * 2 ^ e` with `e = maxNormalExponent -
fracWidth`, and the two significands are compared after bringing them to the smaller of the two
exponents. The right-hand side is written with shifts, which `decide` evaluates at any size.
-/
theorem toReal_posMaxFinite_le_iff (src dst : FloatFormat) :
    Model.toReal (Model.posMaxFinite src) ≤ Model.toReal (Model.posMaxFinite dst) ↔
      (1 <<< src.fracWidth + src.maxFiniteFracField) <<<
          ((src.maxNormalExponent - src.fracWidth) -
            (dst.maxNormalExponent - dst.fracWidth)).toNat ≤
        (1 <<< dst.fracWidth + dst.maxFiniteFracField) <<<
          ((dst.maxNormalExponent - dst.fracWidth) -
            (src.maxNormalExponent - src.fracWidth)).toNat := by
  rw [Model.toReal_posMaxFinite, Model.toReal_posMaxFinite]
  simp only [Model.pow2_eq_two_pow, Int.ofNat_eq_natCast, Nat.shiftLeft_eq, one_mul]
  generalize src.maxNormalExponent - (src.fracWidth : Int) = es
  generalize dst.maxNormalExponent - (dst.fracWidth : Int) = ed
  generalize 2 ^ src.fracWidth + src.maxFiniteFracField = ms
  generalize 2 ^ dst.fracWidth + dst.maxFiniteFracField = md
  have hpow (e : Int) : Model.bpow e = (2 : ℝ) ^ e := by
    simp [Model.bpow, Flocq.bpow, Numerics.binaryRadix, Numerics.Radix.toReal]
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have hcast : ms * 2 ^ (es - ed).toNat ≤ md * 2 ^ (ed - es).toNat ↔
      (ms : ℝ) * 2 ^ (es - ed).toNat ≤ (md : ℝ) * 2 ^ (ed - es).toNat := by
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    rfl
  rw [hpow, hpow, hcast]
  rcases le_total es ed with hle | hle
  · have hzero : (es - ed).toNat = 0 := by omega
    have hdiff : (((ed - es).toNat : Nat) : Int) = ed - es := by omega
    have hsplit : (md : ℝ) * 2 ^ ed = ((md : ℝ) * 2 ^ (ed - es).toNat) * 2 ^ es := by
      rw [mul_assoc, ← zpow_natCast, hdiff, ← zpow_add₀ htwo]
      congr 2
      ring
    rw [hzero, pow_zero, mul_one, hsplit]
    exact mul_le_mul_iff_left₀ (zpow_pos (by norm_num) es)
  · have hzero : (ed - es).toNat = 0 := by omega
    have hdiff : (((es - ed).toNat : Nat) : Int) = es - ed := by omega
    have hsplit : (ms : ℝ) * 2 ^ es = ((ms : ℝ) * 2 ^ (es - ed).toNat) * 2 ^ ed := by
      rw [mul_assoc, ← zpow_natCast, hdiff, ← zpow_add₀ htwo]
      congr 2
      ring
    rw [hzero, pow_zero, mul_one, hsplit]
    exact mul_le_mul_iff_left₀ (zpow_pos (by norm_num) ed)

/-- `Extends` is decided by evaluating three comparisons of the two descriptors. -/
instance (src dst : FloatFormat) : Decidable (src.Extends dst) :=
  decidable_of_iff _ (and_congr_right fun _ => and_congr_right fun _ =>
    (toReal_posMaxFinite_le_iff src dst).symm)

end FloatFormat

namespace Model

open FloatLib.Floats.Formats

variable {src dst : FloatFormat}

/-- A finite source value is within the largest finite value of a destination that extends it. -/
private theorem abs_toReal_le_of_extends (hext : src.Extends dst) {x : Model src}
    (hx : isFinite x = true) : |toReal x| ≤ toReal (posMaxFinite dst) :=
  (abs_toReal_le_posMaxFinite_of_isFinite x hx).trans hext.2.2

/-- A finite source value rounds to itself on the grid of a destination that extends its format. -/
private theorem roundAt_toReal_of_extends (hext : src.Extends dst) (mode : IEEERoundingMode)
    {x : Model src} (hx : isFinite x = true) : roundAt dst (toReal x) mode = toReal x := by
  rw [roundAt_eq_round]
  exact Flocq.round_preserves_generic _ _
    (genericFormat_of_gridExtension hext.1 hext.2.1 (toReal_genericFormat_of_isFinite x hx))

/--
A finite value cast into an IEEE format that extends its own is finite, in every rounding
direction.
-/
theorem isFinite_cast_of_extends (hext : src.Extends dst) (hdst : dst.isIEEE = true)
    (mode : IEEERoundingMode) {x : Model src} (hx : isFinite x = true) :
    isFinite (cast src dst x mode) = true :=
  (cast_finite_roundAt hdst mode hx (abs_toReal_le_of_extends hext hx)).1

/--
**Widening is exact.** A finite value cast into an IEEE format that extends its own keeps its
real value, in every rounding direction.
-/
theorem cast_exact_of_extends (hext : src.Extends dst) (hdst : dst.isIEEE = true)
    (mode : IEEERoundingMode) {x : Model src} (hx : isFinite x = true) :
    toReal (cast src dst x mode) = toReal x := by
  rw [(cast_finite_roundAt hdst mode hx (abs_toReal_le_of_extends hext hx)).2,
    roundAt_toReal_of_extends hext mode hx]

/--
A finite value cast into an IEEE format that extends its own is the same word in every rounding
direction, a zero included.
-/
theorem cast_eq_cast_nearest_of_extends (hext : src.Extends dst) (hdst : dst.isIEEE = true)
    (mode : IEEERoundingMode) {x : Model src} (hx : isFinite x = true) :
    cast src dst x mode = cast src dst x := by
  cases hzero : isZero x
  · refine eq_of_toReal_eq_of_nonzero ?_ ?_
    · rw [cast_exact_of_extends hext hdst mode hx, cast_exact_of_extends hext hdst .nearest hx]
    · rw [cast_exact_of_extends hext hdst mode hx]
      exact fun hreal => by simp [(isZero_eq_true_iff_toReal_eq_zero x hx).2 hreal] at hzero
  · rw [cast_of_isZero mode hzero, cast_of_isZero .nearest hzero]

/--
**Widening and narrowing back is the identity.** A finite value of an IEEE format, cast into an
IEEE format that extends it and cast back, is the value itself, bit for bit, whatever the two
rounding directions are. Signed zeros are included.
-/
theorem cast_cast_of_extends (hext : src.Extends dst) (hsrc : src.isIEEE = true)
    (hdst : dst.isIEEE = true) (mode back : IEEERoundingMode) {x : Model src}
    (hx : isFinite x = true) : cast dst src (cast src dst x mode) back = x := by
  cases hzero : isZero x
  · have hwide := isFinite_cast_of_extends hext hdst mode hx
    have hvalue := cast_exact_of_extends hext hdst mode hx
    have hback := cast_finite_roundAt (src := dst) (dst := src) hsrc back hwide
      (by rw [hvalue]; exact abs_toReal_le_posMaxFinite_of_isFinite x hx)
    have hround : roundAt src (toReal x) back = toReal x := by
      rw [roundAt_eq_round]
      exact Flocq.round_preserves_generic _ _ (toReal_genericFormat_of_isFinite x hx)
    have hreal : toReal (cast dst src (cast src dst x mode) back) = toReal x := by
      rw [hback.2, hvalue, hround]
    refine eq_of_toReal_eq_of_nonzero hreal ?_
    rw [hreal]
    exact fun hzeroReal => by
      simp [(isZero_eq_true_iff_toReal_eq_zero x hx).2 hzeroReal] at hzero
  · rw [cast_of_isZero mode hzero, cast_of_isZero back (isZero_zero dst _), signBit_zero,
      FloatFormat.supportsSignedZero_eq_true_of_isIEEE dst hdst, Bool.and_true]
    exact (eq_zero_of_isZero hzero).symm

end Model

end FloatLib.Floats.Formats.BinaryInterchange
