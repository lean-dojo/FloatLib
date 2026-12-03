/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Dyadic.Decode

/-!
# Complete-format decoding and classification

Arithmetic proofs read finiteness, sign, and zero status off the exact dyadic decoder. Decoding
succeeds if and only if the value is finite, and the decoded dyadic recovers the encoding's sign
and zero status. The same statements cover IEEE encodings, finite-only encodings, and finite
encodings with an unsigned-zero policy.

NaN selection is treated here as part of classification, which keeps exceptional control flow out
of the exact finite kernels and gives unary, binary, and ternary operations one shared account of
when `chooseNaN` can return `none`.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics

/-! ## Complete-format decoding theorems -/

/-- A propagated NaN is a NaN in every destination that has a NaN encoding. -/
theorem isNaN_propagatedNaN (fmt : FloatFormat) (negative : Bool) (payload : Nat)
    (h : fmt.encoding ≠ .finite) :
    isNaN (propagatedNaN fmt negative payload) = true := by
  have hexp : FloatFormat.expAllOnesNat fmt % 2 ^ fmt.expWidth = FloatFormat.expAllOnesNat fmt :=
    Nat.mod_eq_of_lt (by
      unfold FloatFormat.expAllOnesNat
      have := Nat.one_le_two_pow (n := fmt.expWidth)
      omega)
  have hfw := fmt.fracWidth_pos
  unfold propagatedNaN isNaN
  cases henc : fmt.encoding with
  | finite => exact absurd henc h
  | finiteUnsignedZero => simp [negZero, ofBits]
  | finiteMaxNaN =>
      have hm : FloatFormat.fracMaskNat fmt % 2 ^ fmt.fracWidth = FloatFormat.fracMaskNat fmt :=
        Nat.mod_eq_of_lt (by
          unfold FloatFormat.fracMaskNat
          have := Nat.one_le_two_pow (n := fmt.fracWidth)
          omega)
      simp [hexp, hm]
  | ieee =>
      have hq : 2 ^ fmt.fracWidth = 2 * 2 ^ (fmt.fracWidth - 1) := by
        rw [← Nat.pow_succ']; congr 1; omega
      have hpos := Nat.one_le_two_pow (n := fmt.fracWidth - 1)
      have hlt : 2 ^ (fmt.fracWidth - 1) + (if payload < 2 ^ (fmt.fracWidth - 1) then payload
        else 0)
          < 2 ^ fmt.fracWidth := by split <;> omega
      simp only [IEEE.isNaN, expField_ofFields, fracField_ofFields, hexp, Nat.mod_eq_of_lt hlt]
      simp

/-- Exact decoding succeeds if and only if the value is finite under the complete format. -/
theorem toDyadic?_isSome_eq_isFinite {fmt : FloatFormat} (x : Model fmt) :
    (toDyadic? x).isSome = isFinite x := by
  by_cases hieee : fmt.isIEEE = true
  · have hencoding : fmt.encoding = .ieee := by
      simp only [FloatFormat.isIEEE, Bool.and_eq_true, beq_iff_eq] at hieee
      exact hieee.1
    simpa [toDyadic?, hieee, isFinite, hencoding] using
      ieeeToDyadic?_isSome_eq_isFinite x
  · simp only [toDyadic?, hieee, Bool.false_eq_true, ite_false]
    cases hfinite : isFinite x
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      split
      · rfl
      · split <;> rfl

/-- Every finite value has an exact dyadic decoding. -/
theorem exists_toDyadic?_of_isFinite {fmt : FloatFormat} {x : Model fmt}
    (hfinite : isFinite x = true) :
    ∃ d, toDyadic? x = some d := by
  have hsome : (toDyadic? x).isSome = true := by
    rw [toDyadic?_isSome_eq_isFinite, hfinite]
  cases hdecode : toDyadic? x with
  | none => simp [hdecode] at hsome
  | some d => exact ⟨d, rfl⟩

/--
Extract the exact dyadic represented by a value already proved finite.

Complete binary descriptors make this operation total, because `toDyadic?` succeeds on the finite
encodings and nowhere else. The proof argument is erased, and extraction requires no default
dyadic.
-/
@[inline] def finiteDyadic {fmt : FloatFormat}
    (x : Model fmt) (hfinite : isFinite x = true) : Numerics.Dyadic :=
  (toDyadic? x).get (by
    rw [toDyadic?_isSome_eq_isFinite, hfinite])

/-- Proof-guided finite extraction returns the dyadic produced by exact decoding. -/
@[simp] theorem finiteDyadic_eq_of_toDyadic
    {fmt : FloatFormat} {x : Model fmt} {exact : Numerics.Dyadic}
    (hfinite : isFinite x = true) (hdecode : toDyadic? x = some exact) :
    finiteDyadic x hfinite = exact := by
  unfold finiteDyadic
  exact Option.get_of_eq_some _ hdecode

/-- For a conventional IEEE descriptor, policy-aware decoding agrees with Lean's model. -/
theorem toDyadic?_ieee_eq_model (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (x : Model fmt) :
    toDyadic? x = unpackedToDyadic? (toModel x) := by
  simpa [toDyadic?, hfmt] using
    ieeeToDyadic?_eq_unpackedToDyadic?_toModel x

/-! ## Complete-format classification -/

/-- Every value denoting zero is finite under the same complete format. -/
theorem isFinite_eq_true_of_isZero_eq_true {fmt : FloatFormat} (x : Model fmt)
    (hx : isZero x = true) :
    isFinite x = true := by
  have hall : FloatFormat.expAllOnesNat fmt ≠ 0 :=
    (FloatFormat.expAllOnesNat_pos fmt).ne'
  cases hencoding : fmt.encoding
  · simp only [isZero, hencoding] at hx
    simp only [isFinite, hencoding]
    have hfields : expField x = 0 ∧ fracField x = 0 := by
      simpa [IEEE.isZero, Bool.and_eq_true] using hx
    simp only [IEEE.isFinite, hfields.1]
    exact (bne_iff_ne).2 (fun hzero => hall hzero.symm)
  · simp only [isZero, hencoding] at hx
    have hfields : expField x = 0 ∧ fracField x = 0 := by
      simpa [IEEE.isZero, Bool.and_eq_true] using hx
    have hzeroNe : (0 : Nat) ≠ fmt.expAllOnesNat :=
      fun hzero => hall hzero.symm
    simp [isFinite, isNaN, hencoding, hfields.1, hzeroNe]
  · have hbits : x.bits = 0 := by
      simpa [isZero, hencoding] using hx
    have hzeroNe : (0 : FloatFormat.ExecWord fmt) ≠ fmt.signMask :=
      fun hzero => FloatFormat.signMask_ne_zero fmt hzero.symm
    simp only [isFinite, isNaN, hencoding, hbits]
    exact (bne_iff_ne).2 hzeroNe
  · simp [isFinite, hencoding]

/-- Finite values are not NaNs. -/
theorem isNaN_eq_false_of_isFinite_eq_true {fmt : FloatFormat} (x : Model fmt)
    (hx : isFinite x = true) :
    isNaN x = false := by
  cases hencoding : fmt.encoding with
  | ieee =>
      have hxIEEE : IEEE.isFinite x = true := by
        simpa [isFinite, hencoding] using hx
      have hexp : expField x ≠ FloatFormat.expAllOnesNat fmt :=
        (bne_iff_ne).1 hxIEEE
      simp [isNaN, hencoding, IEEE.isNaN, hexp]
  | finiteMaxNaN | finiteUnsignedZero =>
      simpa [isFinite, hencoding] using hx
  | finite =>
      simp [isNaN, hencoding]

/-- A non-NaN, non-infinite bit pattern is finite. -/
theorem isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false
    {fmt : FloatFormat} (x : Model fmt)
    (hnan : isNaN x = false) (hinf : isInfinite x = false) :
    isFinite x = true := by
  cases hencoding : fmt.encoding with
  | ieee =>
      have hnanIEEE : IEEE.isNaN x = false := by
        simpa [isNaN, hencoding] using hnan
      have hinfIEEE : IEEE.isInfinite x = false := by
        simpa [isInfinite, hencoding] using hinf
      by_cases hexp : expField x = FloatFormat.expAllOnesNat fmt
      · by_cases hfrac : fracField x = 0
        · have : IEEE.isInfinite x = true := by simp [IEEE.isInfinite, hexp, hfrac]
          simp [hinfIEEE] at this
        · have : IEEE.isNaN x = true := by simp [IEEE.isNaN, hexp, hfrac]
          simp [hnanIEEE] at this
      · simpa [isFinite, hencoding, IEEE.isFinite] using (bne_iff_ne).2 hexp
  | finiteMaxNaN | finiteUnsignedZero =>
      simp [isFinite, hencoding, hnan]
  | finite =>
      simp [isFinite, hencoding]

/-! ## NaN-selection classification -/

/-- Unary NaN selection returns `none` if and only if its operand is not a NaN. -/
theorem chooseNaN1_eq_none_iff {fmt : FloatFormat} (x : Model fmt) :
    chooseNaN1 x = none ↔ isNaN x = false := by
  simp [chooseNaN1]

/-- Binary NaN selection returns `none` if and only if neither operand is a NaN. -/
theorem chooseNaN2_eq_none_iff {fmt : FloatFormat} (x y : Model fmt) :
    chooseNaN2 x y = none ↔ isNaN x = false ∧ isNaN y = false := by
  constructor
  · intro hnone
    unfold chooseNaN2 at hnone
    split_ifs at hnone with _ _ hx hy
    exact ⟨Bool.eq_false_iff.mpr hx, Bool.eq_false_iff.mpr hy⟩
  · rintro ⟨hxNaN, hyNaN⟩
    have hxSNaN := isSignaling_eq_false_of_isNaN_eq_false x hxNaN
    have hySNaN := isSignaling_eq_false_of_isNaN_eq_false y hyNaN
    simp [chooseNaN2, hxSNaN, hySNaN, hxNaN, hyNaN]


/--
NaN selection does not depend on the order of its operands unless both are NaNs. With two NaNs
the left one is selected among two of one kind.
-/
theorem chooseNaN2_comm {fmt : FloatFormat} (x y : Model fmt)
    (h : ¬(isNaN x = true ∧ isNaN y = true)) : chooseNaN2 x y = chooseNaN2 y x := by
  unfold chooseNaN2
  cases hx : isNaN x <;> cases hy : isNaN y
  · simp [isSignaling_eq_false_of_isNaN_eq_false x hx,
      isSignaling_eq_false_of_isNaN_eq_false y hy]
  · simp [isSignaling_eq_false_of_isNaN_eq_false x hx]
  · simp [isSignaling_eq_false_of_isNaN_eq_false y hy]
  · exact absurd ⟨hx, hy⟩ h

/-- Binary NaN selection returns a NaN if and only if an operand is one. -/
theorem chooseNaN2_isSome_iff {fmt : FloatFormat} (x y : Model fmt) :
    (chooseNaN2 x y).isSome = true ↔ isNaN x = true ∨ isNaN y = true := by
  rw [Option.isSome_iff_ne_none, Ne, chooseNaN2_eq_none_iff]
  cases isNaN x <;> cases isNaN y <;> simp

/-- Ternary NaN selection returns `none` if and only if none of its operands is a NaN. -/
theorem chooseNaN3_eq_none_iff {fmt : FloatFormat} (x y z : Model fmt) :
    chooseNaN3 x y z = none ↔
      isNaN x = false ∧ isNaN y = false ∧ isNaN z = false := by
  constructor
  · intro hnone
    unfold chooseNaN3 at hnone
    split_ifs at hnone with _ _ _ hx hy hz
    exact ⟨Bool.eq_false_iff.mpr hx, Bool.eq_false_iff.mpr hy, Bool.eq_false_iff.mpr hz⟩
  · rintro ⟨hxNaN, hyNaN, hzNaN⟩
    have hxSNaN := isSignaling_eq_false_of_isNaN_eq_false x hxNaN
    have hySNaN := isSignaling_eq_false_of_isNaN_eq_false y hyNaN
    have hzSNaN := isSignaling_eq_false_of_isNaN_eq_false z hzNaN
    simp [chooseNaN3, hxSNaN, hySNaN, hzSNaN, hxNaN, hyNaN, hzNaN]

/-- A finite-only encoding contains no NaN bit pattern. -/
theorem isNaN_eq_false_of_encoding_finite {fmt : FloatFormat}
    (hfmt : fmt.encoding = .finite) (x : Model fmt) :
    isNaN x = false := by
  simp [isNaN, hfmt]

/-- Every bit pattern of a finite-only encoding denotes a finite value. -/
theorem isFinite_eq_true_of_encoding_finite {fmt : FloatFormat}
    (hfmt : fmt.encoding = .finite) (x : Model fmt) :
    isFinite x = true := by
  simp [isFinite, hfmt]

/-- Every non-IEEE encoding in this library excludes infinity. -/
theorem isInfinite_eq_false_of_encoding_ne_ieee {fmt : FloatFormat}
    (hfmt : fmt.encoding ≠ .ieee) (x : Model fmt) :
    isInfinite x = false := by
  cases h : fmt.encoding <;> simp_all [isInfinite]

/-- In FNUZ, a value is zero if and only if all stored bits are zero. -/
theorem isZero_eq_true_iff_of_encoding_finiteUnsignedZero {fmt : FloatFormat}
    (hfmt : fmt.encoding = .finiteUnsignedZero) (x : Model fmt) :
    isZero x = true ↔ x.bits = 0 := by
  simp [isZero, hfmt]

/-- In FNUZ, the would-be negative-zero word is NaN rather than a second zero. -/
theorem signMask_isNaN_of_encoding_finiteUnsignedZero {fmt : FloatFormat}
    (hfmt : fmt.encoding = .finiteUnsignedZero) :
    isNaN (ofBits fmt.signMask : Model fmt) = true := by
  simp [isNaN, hfmt, ofBits]

/-- A NaN bit pattern is not finite under the same format descriptor. -/
theorem isFinite_eq_false_of_isNaN {fmt : FloatFormat} {x : Model fmt}
    (hx : isNaN x = true) : isFinite x = false := by
  cases hfinite : isFinite x
  · rfl
  · simp [isNaN_eq_false_of_isFinite_eq_true x hfinite] at hx

/-- A NaN bit pattern cannot be decoded as a finite dyadic. -/
theorem toDyadic?_eq_none_of_isNaN {fmt : FloatFormat} {x : Model fmt}
    (hx : isNaN x = true) : toDyadic? x = none := by
  have hfinite := isFinite_eq_false_of_isNaN hx
  have hsome : (toDyadic? x).isSome = false := by
    rw [toDyadic?_isSome_eq_isFinite, hfinite]
  cases hdecode : toDyadic? x with
  | none => rfl
  | some value => simp [hdecode] at hsome

/-- Successful exact decoding excludes the format's NaN encodings. -/
theorem isNaN_eq_false_of_toDyadic?_some {fmt : FloatFormat}
    {x : Model fmt} {d : Numerics.Dyadic} (hx : toDyadic? x = some d) :
    isNaN x = false := by
  cases hnan : isNaN x
  · rfl
  · have hnone := toDyadic?_eq_none_of_isNaN hnan
    rw [hx] at hnone
    contradiction

/-- Successful exact decoding characterizes a finite stored value. -/
theorem isFinite_eq_true_of_toDyadic?_some {fmt : FloatFormat}
    {x : Model fmt} {d : Numerics.Dyadic} (hx : toDyadic? x = some d) :
    isFinite x = true := by
  have hsome := congrArg Option.isSome hx
  rw [toDyadic?_isSome_eq_isFinite] at hsome
  simpa using hsome

/-- Successful exact decoding excludes signaling NaNs. -/
theorem isSignaling_eq_false_of_toDyadic?_some {fmt : FloatFormat}
    {x : Model fmt} {d : Numerics.Dyadic} (hx : toDyadic? x = some d) :
    isSignaling x = false :=
  isSignaling_eq_false_of_isNaN_eq_false x
    (isNaN_eq_false_of_toDyadic?_some hx)

/-- Successful exact decoding excludes infinity. -/
theorem isInfinite_eq_false_of_toDyadic?_some {fmt : FloatFormat}
    {x : Model fmt} {d : Numerics.Dyadic} (hx : toDyadic? x = some d) :
    isInfinite x = false := by
  have hfinite := isFinite_eq_true_of_toDyadic?_some hx
  cases hencoding : fmt.encoding
  · simp only [isFinite, hencoding] at hfinite
    simp only [isInfinite, hencoding]
    simp only [IEEE.isFinite, bne_iff_ne, ne_eq, IEEE.isInfinite, Bool.and_eq_false_imp, beq_iff_eq,
      beq_eq_false_iff_ne] at hfinite ⊢
    exact fun hinf _ => hfinite hinf
  · simp [isInfinite, hencoding]
  · simp [isInfinite, hencoding]
  · simp [isInfinite, hencoding]

/--
Outside the IEEE descriptors a successful decode comes from a finite value and is the policy zero,
a subnormal read at the least subnormal exponent, or a normal value with its implicit leading bit
under the declared bias.
-/
private theorem toDyadic?_eq_some_cases_of_not_isIEEE {fmt : FloatFormat}
    (hieee : ¬fmt.isIEEE = true) {x : Model fmt} {d : Numerics.Dyadic}
    (hx : toDyadic? x = some d) :
    isFinite x = true ∧
      ((isZero x = true ∧ d = { negative := signBit x, significand := 0, exponent := 0 }) ∨
        (isZero x = false ∧ expField x = 0 ∧
          d = { negative := signBit x
                significand := fracField x
                exponent := fmt.minSubnormalExponent }) ∨
        (isZero x = false ∧ expField x ≠ 0 ∧
          d = { negative := signBit x
                significand := pow2 fmt.fracWidth + fracField x
                exponent := Int.ofNat (expField x) - Int.ofNat fmt.exponentBias -
                  Int.ofNat fmt.fracWidth })) := by
  simp only [toDyadic?, hieee, Bool.false_eq_true, ite_false] at hx
  split at hx <;> rename_i hfinite
  · simp at hx
  · refine ⟨by cases h : isFinite x <;> simp_all, ?_⟩
    split at hx <;> rename_i hzero
    · exact Or.inl ⟨hzero, (Option.some.inj hx).symm⟩
    · have hzeroFalse : isZero x = false := by simpa using hzero
      split at hx <;> rename_i hexponent
      · exact Or.inr (Or.inl ⟨hzeroFalse, by simpa using hexponent, (Option.some.inj hx).symm⟩)
      · exact Or.inr (Or.inr ⟨hzeroFalse, by simpa using hexponent, (Option.some.inj hx).symm⟩)

/-- Complete-format dyadic decoding preserves the stored sign bit. -/
theorem sign_eq_signBit_of_toDyadic?_some
    {fmt : FloatFormat} {x : Model fmt} {d : Numerics.Dyadic}
    (hx : toDyadic? x = some d) :
    d.negative = signBit x := by
  by_cases hieee : fmt.isIEEE = true
  · apply sign_eq_signBit_of_ieeeToDyadic?_some
    simpa [toDyadic?, hieee] using hx
  · rcases toDyadic?_eq_some_cases_of_not_isIEEE hieee hx with
      ⟨-, ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ <;> rfl

/-- A complete-format dyadic decode has zero mantissa only for a policy zero. -/
theorem isZero_eq_true_of_toDyadic?_some_of_mant_eq_zero
    {fmt : FloatFormat} {x : Model fmt} {d : Numerics.Dyadic}
    (hx : toDyadic? x = some d) (hmant : d.significand = 0) :
    isZero x = true := by
  by_cases hieee : fmt.isIEEE = true
  · have hencoding : fmt.encoding = .ieee :=
      ((FloatFormat.isIEEE_eq_true_iff fmt).mp hieee).1
    have hdecode : ieeeToDyadic? x = some d := by
      simpa [toDyadic?, hieee] using hx
    have hzero :=
      isZero_eq_true_of_ieeeToDyadic?_some_of_mant_eq_zero hdecode hmant
    simpa [isZero, hencoding] using hzero
  · rcases toDyadic?_eq_some_cases_of_not_isIEEE hieee hx with
      ⟨hfiniteTrue, ⟨hzero, -⟩ | ⟨-, hexponentZero, rfl⟩ | ⟨-, -, rfl⟩⟩
    · exact hzero
    · -- A zero fraction at a zero exponent is a zero; in the unsigned-zero encoding the
      -- negative pattern is the NaN, which a successful decode excludes.
      have hfraction : fracField x = 0 := hmant
      have hreconstructZero : ofFields fmt (signBit x) 0 0 = x := by
        simpa [hexponentZero, hfraction] using ofFields_signBit_expField_fracField x
      cases hencoding : fmt.encoding with
      | ieee | finiteMaxNaN | finite =>
          simp [isZero, hencoding, IEEE.isZero, hexponentZero, hfraction]
      | finiteUnsignedZero =>
          cases hsign : signBit x with
          | false =>
              have hbits : x.bits = 0 := by
                simpa [hsign, posZero, ofNatBits, ofBits, FloatFormat.ofWordNat] using
                  (congrArg (fun value : Model fmt => value.bits) hreconstructZero).symm
              simp [isZero, hencoding, hbits]
          | true =>
              have hbits : x.bits = fmt.signMask := by
                simpa [hsign, negZero, ofBits] using
                  (congrArg (fun value : Model fmt => value.bits) hreconstructZero).symm
              have hnan : isNaN x = true := by
                simp [isNaN, hencoding, hbits]
              have hfiniteFalse := isFinite_eq_false_of_isNaN hnan
              rw [hfiniteTrue] at hfiniteFalse
              contradiction
    · simp [pow2_eq_two_pow] at hmant

/-- A zero value decodes to the zero dyadic, preserving its meaningful sign bit. -/
theorem toDyadic?_eq_zero_of_isZero_eq_true {fmt : FloatFormat}
    (x : Model fmt) (hx : isZero x = true) :
    toDyadic? x = some { negative := signBit x, significand := 0, exponent := 0 } := by
  have hfinite := isFinite_eq_true_of_isZero_eq_true x hx
  by_cases hieee : fmt.isIEEE = true
  · have hencoding : fmt.encoding = .ieee :=
      ((FloatFormat.isIEEE_eq_true_iff fmt).mp hieee).1
    have hfields : expField x = 0 ∧ fracField x = 0 := by
      simpa [isZero, hencoding, IEEE.isZero, Bool.and_eq_true] using hx
    have hzeroNotAll : (0 : Nat) ≠ fmt.expAllOnesNat :=
      fun hzero => (FloatFormat.expAllOnesNat_pos fmt).ne' hzero.symm
    simp [toDyadic?, hieee, ieeeToDyadic?, IEEE.isNaN, IEEE.isInfinite, hfields,
      hzeroNotAll]
  · simp [toDyadic?, hieee, hfinite, hx]

/-- Once a value has decoded to a dyadic, zero classification is the significand-zero test. -/
theorem isZero_eq_beq_zero_of_toDyadic?_some
    {fmt : FloatFormat} {x : Model fmt} {d : Numerics.Dyadic}
    (hx : toDyadic? x = some d) :
    isZero x = (d.significand == 0) := by
  by_cases hmant : d.significand = 0
  · simp [hmant, isZero_eq_true_of_toDyadic?_some_of_mant_eq_zero hx]
  · have hzero : isZero x = false := by
      apply Bool.eq_false_of_not_eq_true
      intro hxzero
      have hdecode := toDyadic?_eq_zero_of_isZero_eq_true x hxzero
      rw [hx] at hdecode
      have hd :=
        congrArg Numerics.Dyadic.significand (Option.some.inj hdecode)
      exact hmant (by simpa using hd)
    simp [hmant, hzero]

/-- The policy-aware zero constructor always denotes zero. -/
@[simp] theorem isZero_zero (fmt : FloatFormat) (sign : Bool) :
    isZero (zero fmt sign) = true := by
  cases hencoding : fmt.encoding
  · cases sign <;>
      simp [zero, FloatFormat.supportsSignedZero, hencoding, isZero, IEEE.isZero,
        ← ofFields_false_zero_zero, ← ofFields_true_zero_zero]
  · cases sign <;>
      simp [zero, FloatFormat.supportsSignedZero, hencoding, isZero, IEEE.isZero,
        ← ofFields_false_zero_zero, ← ofFields_true_zero_zero]
  · cases sign <;>
      simp [zero, FloatFormat.supportsSignedZero, hencoding, isZero, posZero,
        ofNatBits, ofBits, FloatFormat.ofWordNat]
  · cases sign <;>
      simp [zero, FloatFormat.supportsSignedZero, hencoding, isZero, IEEE.isZero,
        ← ofFields_false_zero_zero, ← ofFields_true_zero_zero]

/-- The policy-aware zero constructor is never a NaN. -/
@[simp] theorem isNaN_zero (fmt : FloatFormat) (sign : Bool) :
    isNaN (zero fmt sign) = false :=
  isNaN_eq_false_of_isFinite_eq_true _ <|
    isFinite_eq_true_of_isZero_eq_true _ (isZero_zero fmt sign)

/-- The policy-aware zero constructor decodes to the exact zero dyadic. -/
@[simp] theorem toDyadic?_zero (fmt : FloatFormat) (sign : Bool) :
    toDyadic? (zero fmt sign) =
      some { negative := signBit (zero fmt sign), significand := 0, exponent := 0 } :=
  toDyadic?_eq_zero_of_isZero_eq_true (zero fmt sign) (isZero_zero fmt sign)


end Model

end FloatLib.Floats.Formats.BinaryInterchange
