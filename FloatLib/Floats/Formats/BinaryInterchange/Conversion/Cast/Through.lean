/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.DirectedProof
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.DoubleRounding
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Finite
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Negation
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Exact

import FloatLib.Floats.Formats.BinaryInterchange.KernelPath.Cast

/-!
# Arithmetic through a wider format, on words

A reduction over 16-bit values often runs in binary32: widen the two operands, add or multiply
there, and narrow the result. This module says when that is the narrow operation itself, bit
for bit, for the words of two descriptors `narrow` and `wide`.

## Main statements

* `cast_add_cast`: for finite `a` and `b`, `cast wide narrow (cast narrow wide a + cast narrow
  wide b) = a + b`, when `wide` is an IEEE format that holds every finite value of `narrow`
  (`FloatFormat.Extends`) and has at least `2 * p + 2` bits of precision for the `p` of
  `narrow`.
* `cast_sub_cast`: the same for a difference, in a format `narrow` with a signed zero.
* `cast_mul_cast`: the same for a product, when `wide` has at least `2 * p` bits and its least
  subnormal exponent is at least `2 * p` below that of `narrow`.

The two sides are one word: signed zeros, subnormal results and overflow are included, also when
the wide operation overflows first, and `narrow` may use any encoding, such as OCP E4M3 without
an infinity. The premises
on the two descriptors are decided by evaluation, so `by decide` gives them for a concrete pair:
binary16 and bfloat16 through binary32, E4M3 and E5M2 through binary16. The real-number
statements, and the example that shows why a product needs its second premise, are in
`Analysis.DoubleRounding`.

The proofs go through the contract `RoundsTo` of one rounding. `roundDyadic_roundsTo` says that
nearest-even rounding of an exact dyadic number meets it in every format, with the sign of the
number (`signBit_roundDyadic`), and `RoundsTo.unique` that the contract determines the word.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics (binaryRadix)

variable {fmt narrow wide : FloatFormat}

/-! ## One rounding determines the word -/

/-- A rounding contract reads the number only through its rounding on the grid. -/
theorem RoundsTo.of_roundAt_eq {mode : IEEERoundingMode} {x y : ℝ} {sign : Bool}
    {result : Model fmt} (h : RoundsTo fmt mode x sign result)
    (hxy : roundAt fmt x mode = roundAt fmt y mode) : RoundsTo fmt mode y sign result :=
  ⟨fun hrange => hxy ▸ h.finite (hxy ▸ hrange), fun hrange => h.overflow (hxy ▸ hrange),
    h.signBit⟩

/--
**The contract determines the word.** Two results of rounding one number with one sign are the
same word, in every format: a finite nonzero result by its value, a zero by its sign bit or by
being the only zero of the format, and an overflow result by the rule of the direction.
-/
theorem RoundsTo.unique {mode : IEEERoundingMode} {x : ℝ} {sign : Bool} {left right : Model fmt}
    (hleft : RoundsTo fmt mode x sign left) (hright : RoundsTo fmt mode x sign right) :
    left = right := by
  by_cases hrange : |roundAt fmt x mode| ≤ toReal (posMaxFinite fmt)
  · obtain ⟨hfl, hvl⟩ := hleft.finite hrange
    obtain ⟨hfr, hvr⟩ := hright.finite hrange
    refine eq_of_toReal_eq hfl hfr (hvl.trans hvr.symm) fun hzero => ?_
    cases hsigned : fmt.supportsSignedZero
    · have hzl := (isZero_eq_true_iff_toReal_eq_zero left hfl).mpr hzero
      have hzr := (isZero_eq_true_iff_toReal_eq_zero right hfr).mpr
        ((hvr.trans hvl.symm).trans hzero)
      rw [eq_zero_of_isZero hzl, eq_zero_of_isZero hzr]
      simp [hsigned]
    · rw [hleft.signBit hsigned, hright.signBit hsigned]
  · rw [hleft.overflow (not_le.mp hrange), hright.overflow (not_le.mp hrange)]

/-- In a format with signed zeros, nearest-even rounding of a dyadic number keeps its sign bit,
also when the result is a zero or the overflow value. -/
theorem signBit_roundDyadic (hfmt : fmt.supportsSignedZero = true) (d : Numerics.Dyadic) :
    signBit (roundDyadic fmt d) = d.negative := by
  have hoverflow : signBit (nativeOverflow fmt d.negative) = d.negative :=
    AlgebraicRounding.signBit_directedOverflow hfmt d.negative true
  rw [← roundDyadicGeneral_eq_roundDyadic]
  unfold roundDyadicGeneral packRoundedSubnormal packRoundedNormal
  dsimp only
  split_ifs <;> simp [hfmt, hoverflow]

/--
**Nearest-even rounding of a dyadic number meets the contract of one rounding**, in every
format, with the sign of the number: in range the result is finite and denotes the grid
rounding, beyond it the result is the overflow word, and in a format with signed zeros the sign
bit is kept. A format with one zero keeps it only where its encoding can: its zero and its
overflow NaN have one sign bit each.
-/
theorem roundDyadic_roundsTo (fmt : FloatFormat) (d : Numerics.Dyadic) :
    RoundsTo fmt .nearest d.toReal d.negative (roundDyadic fmt d) where
  finite := (roundDyadic_spec fmt d).1
  overflow hrange := by
    rw [(roundDyadic_spec fmt d).2 hrange]
    simp [directedOverflow, IEEERoundingMode.overflowRoundsMagnitudeUp]
  signBit hfmt := signBit_roundDyadic hfmt d

/-! ## Narrowing a wide rounding -/

/-- A dyadic number with a nonzero significand is negative exactly when its sign is set. -/
private theorem negative_eq_decide_toReal_neg {d : Numerics.Dyadic} (hd : d.significand ≠ 0) :
    d.negative = decide (d.toReal < 0) := by
  have hproduct : (0 : ℝ) < (d.significand : ℝ) * (2 : ℝ) ^ d.exponent :=
    mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hd) (zpow_pos (by norm_num) _)
  cases hs : d.negative
  · simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand, hs, hproduct.le]
  · simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand, hs, hproduct]

/-- The sign of an exact sum depends on the summands only through their values and signs. -/
theorem addDyadic_negative_congr {a b a' b' : Numerics.Dyadic}
    (ha : a'.toReal = a.toReal) (hb : b'.toReal = b.toReal) (hsa : a'.negative = a.negative)
    (hsb : b'.negative = b.negative) :
    (addDyadic a' b').negative = (addDyadic a b).negative := by
  have hreal : (addDyadic a' b').toReal = (addDyadic a b).toReal := by
    rw [Dyadic.toReal_addDyadic, Dyadic.toReal_addDyadic, ha, hb]
  by_cases hzero : (addDyadic a b).significand = 0
  · have hzero' : (addDyadic a' b').significand = 0 :=
      (Dyadic.toReal_eq_zero_iff _).mp (hreal.trans ((Dyadic.toReal_eq_zero_iff _).mpr hzero))
    rw [show addDyadic a b = ⟨a.negative && b.negative, 0, 0⟩ from
        Numerics.Dyadic.add_of_significand_eq_zero a b hzero,
      show addDyadic a' b' = ⟨a'.negative && b'.negative, 0, 0⟩ from
        Numerics.Dyadic.add_of_significand_eq_zero a' b' hzero', hsa, hsb]
  · have hzero' : (addDyadic a' b').significand ≠ 0 := fun h =>
      hzero ((Dyadic.toReal_eq_zero_iff _).mp
        (hreal.symm.trans ((Dyadic.toReal_eq_zero_iff _).mpr h)))
    rw [negative_eq_decide_toReal_neg hzero, negative_eq_decide_toReal_neg hzero', hreal]

/-- A finite value cast into an IEEE format that extends its own keeps its sign bit. -/
private theorem signBit_cast_of_extends (hext : narrow.Extends wide) (hwide : wide.isIEEE = true)
    {x : Model narrow} (hx : isFinite x = true) :
    signBit (cast narrow wide x) = signBit x := by
  cases hzero : isZero x
  · have hfinite := isFinite_cast_of_extends hext hwide .nearest hx
    have hvalue := cast_exact_of_extends hext hwide .nearest hx
    have hne : toReal x ≠ 0 := fun h => by
      simp [(isZero_eq_true_iff_toReal_eq_zero x hx).mpr h] at hzero
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [signBit_eq_true_of_toReal_neg (hvalue ▸ hneg), signBit_eq_true_of_toReal_neg hneg]
    · rw [signBit_eq_false_of_toReal_pos hfinite (hvalue ▸ hpos),
        signBit_eq_false_of_toReal_pos hx hpos]
  · rw [cast_of_isZero .nearest hzero, signBit_zero,
      FloatFormat.supportsSignedZero_eq_true_of_isIEEE wide hwide, Bool.and_true]

/-- A finite value and its cast into an IEEE format that extends its own decode to dyadic
numbers with one value and one sign. -/
theorem toDyadic?_cast_of_extends (hext : narrow.Extends wide)
    (hwide : wide.isIEEE = true) {x : Model narrow} {d d' : Numerics.Dyadic}
    (hd : toDyadic? x = some d) (hd' : toDyadic? (cast narrow wide x) = some d') :
    d'.toReal = d.toReal ∧ d'.negative = d.negative := by
  have hx := isFinite_eq_true_of_toDyadic?_some hd
  refine ⟨?_, ?_⟩
  · have h := cast_exact_of_extends hext hwide .nearest hx
    simpa [toReal_eq, hd, hd'] using h
  · rw [sign_eq_signBit_of_toDyadic?_some hd, sign_eq_signBit_of_toDyadic?_some hd',
      signBit_cast_of_extends hext hwide hx]

/-- The cast of the overflow value of an IEEE format, an infinity, is the overflow value of the
destination with the same sign. -/
private theorem cast_nativeOverflow (hwide : wide.isIEEE = true) (sign : Bool) :
    cast wide narrow (nativeOverflow wide sign) = nativeOverflow narrow sign := by
  have hencoding := ((FloatFormat.isIEEE_eq_true_iff wide).mp hwide).1
  have hsupports : wide.supportsInfinity = true := by
    simp [FloatFormat.supportsInfinity, hencoding]
  have hinfinite : isInfinite (nativeOverflow wide sign) = true := by
    cases sign <;> simp [nativeOverflow, hencoding, hsupports]
  have hsign : signBit (nativeOverflow wide sign) = sign :=
    AlgebraicRounding.signBit_directedOverflow
      (FloatFormat.supportsSignedZero_eq_true_of_isIEEE wide hwide) sign true
  simp [cast, Internal.Nearest.cast, isNaN_eq_false_of_isInfinite_eq_true _ hinfinite,
    hinfinite, hsign]

/-- On the grid of an IEEE format, the next value after the largest finite one is the power of
two `2 ^ (maxNormalExponent + 1)`. -/
private theorem succ_posMaxFinite (hwide : wide.isIEEE = true) :
    succ (β := binaryRadix) (fexp := fexpOf wide) (toReal (posMaxFinite wide)) =
      bpow (wide.maxNormalExponent + 1) := by
  have hencoding := ((FloatFormat.isIEEE_eq_true_iff wide).mp hwide).1
  have hsignificand : pow2 wide.fracWidth + wide.maxFiniteFracField =
      2 ^ (wide.fracWidth + 1) - 1 := by
    have hpos := Nat.two_pow_pos wide.fracWidth
    simp only [pow2_eq_two_pow, FloatFormat.maxFiniteFracField, hencoding,
      FloatFormat.fracMaskNat, pow_succ]
    omega
  have htop : bpow (wide.maxNormalExponent + 1) = (2 : ℝ) ^ (wide.fracWidth + 1) *
      bpow (wide.maxNormalExponent - Int.ofNat wide.fracWidth) := by
    rw [← bpow_natCast, ← bpow_add]
    congr 1
    simp only [Int.ofNat_eq_natCast]
    push_cast
    ring
  have hvalue : toReal (posMaxFinite wide) = bpow (wide.maxNormalExponent + 1) -
      bpow (wide.maxNormalExponent - Int.ofNat wide.fracWidth) := by
    rw [toReal_posMaxFinite, hsignificand, htop,
      Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hunitle : bpow (wide.maxNormalExponent - Int.ofNat wide.fracWidth) ≤
      bpow wide.maxNormalExponent := bpow_le_bpow_of_le (by simp)
  have hdouble : bpow (wide.maxNormalExponent + 1) = bpow wide.maxNormalExponent * 2 := by
    rw [bpow_add, bpow_one]
  have hpositive : 0 < toReal (posMaxFinite wide) := toReal_posMaxFinite_pos wide
  have hmagnitude : magnitude binaryRadix (toReal (posMaxFinite wide)) =
      wide.maxNormalExponent + 1 := by
    apply magnitude_eq_of_bpow_bounds
    · rw [abs_of_pos hpositive, add_sub_cancel_right, hvalue]
      change bpow wide.maxNormalExponent ≤ _
      linarith
    · rw [abs_of_pos hpositive]
      exact toReal_posMaxFinite_lt_bpow wide
  have hcexp : cexp binaryRadix (fexpOf wide) (toReal (posMaxFinite wide)) =
      wide.maxNormalExponent - Int.ofNat wide.fracWidth := by
    have hmin := minNormalExponent_le_maxNormalExponent wide
    simp only [cexp, hmagnitude, fexpOf, fltExp, FloatFormat.minSubnormalExponent,
      Int.ofNat_eq_natCast]
    omega
  rw [succ_eq_of_nonneg hpositive.le, ulp.of_ne_zero _ _ _ hpositive.ne', hcexp]
  change toReal (posMaxFinite wide) + bpow _ = _
  rw [hvalue]
  ring

/-- A point of the wide grid beyond the largest finite wide value rounds beyond the largest
finite narrow value: it is at least the power of two that follows the finite wide range. -/
private theorem posMaxFinite_lt_abs_roundAt (hwide : wide.isIEEE = true)
    (hext : narrow.Extends wide) {y : ℝ}
    (hy : GenericRepresentable binaryRadix (fexpOf wide) y)
    (hbeyond : toReal (posMaxFinite wide) < |y|) :
    toReal (posMaxFinite narrow) < |roundAt narrow y| := by
  have habs : GenericRepresentable binaryRadix (fexpOf wide) |y| := by
    rcases abs_choice y with h | h
    · rwa [h]
    · rw [h]
      exact genericRepresentable_neg y hy
  have hlimit : bpow (wide.maxNormalExponent + 1) ≤ |y| := by
    rw [← succ_posMaxFinite hwide]
    exact succ_le_of_lt (toReal_genericFormat_of_isFinite _ (isFinite_posMaxFinite wide)) habs
      hbeyond
  have htop := toReal_posMaxFinite_lt_bpow wide
  have hexponent : narrow.minSubnormalExponent ≤ wide.maxNormalExponent + 1 := by
    have hlt := ((bpow_minNormal_le_posMaxFinite narrow).trans hext.2.2).trans_lt htop
    have hlt' := (bpow_lt_bpow_iff binaryRadix _ _).mp hlt
    simp only [FloatFormat.minSubnormalExponent, Int.ofNat_eq_natCast]
    omega
  have hround : bpow (wide.maxNormalExponent + 1) ≤ roundAt narrow |y| := by
    have h := roundAt_mono narrow hlimit
    rwa [roundAt_of_genericFormat narrow (genericFormat_bpow narrow hexponent)] at h
  have hsymmetric : |roundAt narrow y| = roundAt narrow |y| := by
    rcases le_total 0 y with hnonneg | hnonpos
    · rw [abs_of_nonneg hnonneg, abs_of_nonneg (roundAt_nonneg narrow hnonneg)]
    · rw [abs_of_nonpos hnonpos, abs_of_nonpos (roundAt_nonpos narrow hnonpos), roundAt_neg,
        IEEERoundingMode.negate_nearest]
  rw [hsymmetric]
  exact (hext.2.2.trans_lt htop).trans_le hround

/--
Narrowing the wide rounding of an exact value is the narrow rounding of that value, bit for
bit, when rounding it through the wide grid does not change its narrow rounding. A wide
rounding that overflows is an infinity, whose cast is the overflow value of the narrow format.
-/
private theorem cast_roundDyadic (hwide : wide.isIEEE = true) (hext : narrow.Extends wide)
    (hfrac : narrow.fracWidth < wide.fracWidth) {exact exact' : Numerics.Dyadic}
    (hreal : exact'.toReal = exact.toReal) (hsign : exact'.negative = exact.negative)
    (hround : roundAt narrow (roundAt wide exact.toReal) = roundAt narrow exact.toReal) :
    cast wide narrow (roundDyadic wide exact') = roundDyadic narrow exact := by
  by_cases hrange : |roundAt wide exact'.toReal| ≤ toReal (posMaxFinite wide)
  · have hfinite := ((roundDyadic_spec wide exact').1 hrange).1
    obtain ⟨d, hd⟩ := exists_toDyadic?_of_isFinite hfinite
    have hvalue : d.toReal = roundAt wide exact.toReal := by
      have h := toReal_roundDyadic_eq_roundAt wide hwide exact' hfinite
      rw [toReal_eq, hd, hreal] at h
      exact h
    have hnegative : d.negative = exact.negative := by
      rw [sign_eq_signBit_of_toDyadic?_some hd,
        signBit_roundDyadic (FloatFormat.supportsSignedZero_eq_true_of_isIEEE wide hwide), hsign]
    have hwidens : KernelPath.widens wide narrow = false := by
      simp only [KernelPath.widens, decide_eq_false_iff_not, not_and, not_le]
      exact fun _ _ _ => hfrac
    rw [KernelPath.cast_of_finite .nearest _ d hd hwidens]
    have hcontract := roundDyadic_roundsTo narrow d
    rw [hvalue, hnegative] at hcontract
    exact RoundsTo.unique (hcontract.of_roundAt_eq hround) (roundDyadic_roundsTo narrow exact)
  · have hbeyond := not_le.mp hrange
    rw [hreal] at hbeyond
    have hnarrow := posMaxFinite_lt_abs_roundAt hwide hext
      (genericFormat_roundAt wide exact.toReal) hbeyond
    rw [hround] at hnarrow
    rw [(roundDyadic_spec wide exact').2 (hreal ▸ hbeyond), cast_nativeOverflow hwide,
      (roundDyadic_spec narrow exact).2 hnarrow, hsign]

/-- The sum of two finite words is one nearest-even rounding of their exact dyadic sum. -/
theorem add_eq_roundDyadic {x y : Model fmt} {dx dy : Numerics.Dyadic}
    (hdx : toDyadic? x = some dx) (hdy : toDyadic? y = some dy) :
    add x y = roundDyadic fmt (addDyadic dx dy) := by
  simp [Proof.add_eq_spec, Spec.add, hdx, hdy]

/-- The product of two finite words is one nearest-even rounding of their exact dyadic
product. -/
theorem mul_eq_roundDyadic {x y : Model fmt} {dx dy : Numerics.Dyadic}
    (hdx : toDyadic? x = some dx) (hdy : toDyadic? y = some dy) :
    mul x y = roundDyadic fmt (mulDyadic dx dy) := by
  rw [Proof.mul_eq_spec]
  simp only [Spec.mul, hdx, hdy, mulDyadic]
  split_ifs with hzero
  · have hsignificand : dx.significand * dy.significand = 0 := by
      rcases Bool.or_eq_true_iff.mp hzero with h | h
      · rw [beq_iff_eq.mp h, zero_mul]
      · rw [beq_iff_eq.mp h, mul_zero]
    rw [← roundDyadicGeneral_eq_roundDyadic]
    simp [roundDyadicGeneral, hsignificand]
  · rfl

/--
**A sum through a wider format, on words.** For finite `a` and `b` of any format `narrow` and
an IEEE format `wide` that holds every finite value of `narrow` and has at least `2 * p + 2`
bits of precision for the `p` of `narrow`: widening the two operands, adding them in `wide` and
narrowing the sum gives the word `a + b`. Signed zeros and overflow are included: a sum that
overflows in `wide` overflows in `narrow`.
-/
theorem cast_add_cast (hwide : wide.isIEEE = true) (hext : narrow.Extends wide)
    (hprec : 2 * narrow.fracWidth + 3 ≤ wide.fracWidth) {a b : Model narrow}
    (ha : isFinite a = true) (hb : isFinite b = true) :
    cast wide narrow (add (cast narrow wide a) (cast narrow wide b)) = add a b := by
  obtain ⟨da, hda⟩ := exists_toDyadic?_of_isFinite ha
  obtain ⟨db, hdb⟩ := exists_toDyadic?_of_isFinite hb
  obtain ⟨da', hda'⟩ := exists_toDyadic?_of_isFinite
    (isFinite_cast_of_extends hext hwide .nearest ha)
  obtain ⟨db', hdb'⟩ := exists_toDyadic?_of_isFinite
    (isFinite_cast_of_extends hext hwide .nearest hb)
  obtain ⟨hra, hsa⟩ := toDyadic?_cast_of_extends hext hwide hda hda'
  obtain ⟨hrb, hsb⟩ := toDyadic?_cast_of_extends hext hwide hdb hdb'
  rw [add_eq_roundDyadic hda' hdb', add_eq_roundDyadic hda hdb]
  refine cast_roundDyadic hwide hext (by omega) ?_ (addDyadic_negative_congr hra hrb hsa hsb) ?_
  · rw [Dyadic.toReal_addDyadic, Dyadic.toReal_addDyadic, hra, hrb]
  · rw [toReal_addDyadic_of_toDyadic?_some hda hdb]
    exact roundAt_roundAt_add hprec hext.2.1 (toReal_genericFormat_of_isFinite a ha)
      (toReal_genericFormat_of_isFinite b hb) .nearest (.inl rfl)

/--
**A difference through a wider format, on words.** Under the premises of `cast_add_cast`, for a
format `narrow` with a signed zero: widening the two operands, subtracting them in `wide` and
narrowing the difference gives the word `a - b`. A difference is the sum with the negated
subtrahend, and the conversion commutes with negation.
-/
theorem cast_sub_cast (hwide : wide.isIEEE = true) (hext : narrow.Extends wide)
    (hprec : 2 * narrow.fracWidth + 3 ≤ wide.fracWidth)
    (hnarrow : narrow.supportsSignedZero = true) {a b : Model narrow}
    (ha : isFinite a = true) (hb : isFinite b = true) :
    cast wide narrow (sub (cast narrow wide a) (cast narrow wide b)) = sub a b := by
  have hsub (fmt : FloatFormat) (x y : Model fmt) : sub x y = add x (neg y) := by
    rw [← Internal.Directed.sub_eq, ← Internal.Directed.add_eq]
    rfl
  have hneg : neg (cast narrow wide b) = cast narrow wide (neg b) :=
    (cast_neg .nearest hb (.inl hnarrow)).symm
  rw [hsub, hsub, hneg]
  exact cast_add_cast hwide hext hprec ha (by rwa [isFinite_neg])

/--
**A product through a wider format, on words.** For finite `a` and `b` of any format `narrow`
and an IEEE format `wide` that holds every finite value of `narrow`, has at least `2 * p` bits
of precision for the `p` of `narrow` and a least subnormal exponent at least `2 * p` below that
of `narrow`: widening the two operands, multiplying them in `wide` and narrowing the product
gives the word `a * b`. Signed zeros, products that underflow and overflow are included.
-/
theorem cast_mul_cast (hwide : wide.isIEEE = true) (hext : narrow.Extends wide)
    (hprec : 2 * narrow.fracWidth + 1 ≤ wide.fracWidth)
    (hmin : wide.minSubnormalExponent + 2 * ((narrow.fracWidth + 1 : ℕ) : ℤ) ≤
      narrow.minSubnormalExponent) {a b : Model narrow}
    (ha : isFinite a = true) (hb : isFinite b = true) :
    cast wide narrow (mul (cast narrow wide a) (cast narrow wide b)) = mul a b := by
  obtain ⟨da, hda⟩ := exists_toDyadic?_of_isFinite ha
  obtain ⟨db, hdb⟩ := exists_toDyadic?_of_isFinite hb
  obtain ⟨da', hda'⟩ := exists_toDyadic?_of_isFinite
    (isFinite_cast_of_extends hext hwide .nearest ha)
  obtain ⟨db', hdb'⟩ := exists_toDyadic?_of_isFinite
    (isFinite_cast_of_extends hext hwide .nearest hb)
  obtain ⟨-, hsa⟩ := toDyadic?_cast_of_extends hext hwide hda hda'
  obtain ⟨-, hsb⟩ := toDyadic?_cast_of_extends hext hwide hdb hdb'
  rw [mul_eq_roundDyadic hda' hdb', mul_eq_roundDyadic hda hdb]
  have hproduct : (mulDyadic da db).toReal = toReal a * toReal b :=
    toReal_mulDyadic_of_toDyadic?_some hda hdb
  have hproduct' : (mulDyadic da' db').toReal = toReal a * toReal b := by
    have h := toReal_mulDyadic_of_toDyadic?_some hda' hdb'
    rw [cast_exact_of_extends hext hwide .nearest ha,
      cast_exact_of_extends hext hwide .nearest hb] at h
    exact h
  refine cast_roundDyadic hwide hext (by omega) (hproduct'.trans hproduct.symm) ?_ ?_
  · change (da'.negative ^^ db'.negative) = (da.negative ^^ db.negative)
    rw [hsa, hsb]
  · rw [hproduct]
    exact roundAt_roundAt_mul hprec hmin (toReal_genericFormat_of_isFinite a ha)
      (toReal_genericFormat_of_isFinite b hb) .nearest (.inl rfl)

end Model
end FloatLib.Floats.Formats.BinaryInterchange
