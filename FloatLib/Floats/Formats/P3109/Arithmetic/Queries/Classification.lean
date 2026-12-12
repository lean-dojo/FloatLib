/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.P3109.Arithmetic.Queries.Neighbors

/-!
# Exact meanings of P3109 value queries

Strict monotonicity of the magnitude decoder identifies the first normal code and puts the
positive subnormal codes strictly below it. These bounds relate the classification queries to
exact decoding; the other value queries are related to decoding or order. The statements hold
for every valid descriptor, precision one included.

Reference: P3109 Interim Report v4.1 (unapproved draft), §4.13.
-/

@[expose] public section

open FloatLib.Numerics

namespace FloatLib.Floats.Formats.P3109.Format

/-- A magnitude code denotes a strictly positive rational exactly when the code is nonzero. -/
theorem decodePositiveFinite_toRat_pos_iff (format : Format) (bits : Nat) :
    0 < (format.decodePositiveFinite bits).toRat ↔ 0 < bits := by
  simpa using format.decodePositiveFinite_strictMono.lt_iff_lt (a := 0) (b := bits)

/-- A positive finite code denotes a value at or above the first normal value if and only if it is a
normal magnitude code. -/
theorem minNormal_le_decodePositiveFinite_iff (format : Format) (bits : Nat) :
    (format.decodePositiveFinite (2 ^ format.trailingBits)).toRat ≤
      (format.decodePositiveFinite bits).toRat ↔ 2 ^ format.trailingBits ≤ bits :=
  format.decodePositiveFinite_strictMono.le_iff_le

/-- A positive code is subnormal if and only if it denotes a nonzero value below the first normal
value. -/
theorem decodePositiveFinite_subnormal_iff (format : Format) (bits : Nat) :
    (0 < (format.decodePositiveFinite bits).toRat ∧
      (format.decodePositiveFinite bits).toRat <
        (format.decodePositiveFinite (2 ^ format.trailingBits)).toRat) ↔
      0 < bits ∧ bits < 2 ^ format.trailingBits := by
  rw [decodePositiveFinite_toRat_pos_iff, format.decodePositiveFinite_strictMono.lt_iff_lt]

end FloatLib.Floats.Formats.P3109.Format

namespace FloatLib.Floats.ExecFloat.P3109

open Formats.P3109

variable {format : Format}

/-- The raw natural-number decoder and the public decoder have the same exact observation. -/
theorem decode_eq_decodeNat (value : ExecFloat.P3109 format) :
    value.decode = format.decodeNat value.toNatBits := by
  rw [decode_eq_format_decode]
  rfl

/-- `IsInfinite` is true iff exact decoding produces a signed infinity. -/
theorem isInf_iff_decode (value : ExecFloat.P3109 format) :
    value.IsInfinite = true ↔ ∃ negative, value.decode = .infinity negative := by
  rw [decode_eq_decodeNat]
  have hmodulus := format.modulus_eq_two_mul_signBoundary
  have hboundary := format.one_lt_signBoundary
  cases hs : format.signedness <;> cases hd : format.domain <;>
    (by_cases hn : value.toNatBits = format.nanBits) <;>
    (by_cases hp : value.toNatBits = format.positiveInfinityBits) <;>
    (by_cases hm : value.toNatBits = format.negativeInfinityBits) <;>
    (by_cases hsign : format.signBoundary < value.toNatBits) <;>
    simp_all only [Format.positiveInfinityBits, Format.nanBits, Format.negativeInfinityBits,
      lt_self_iff_false, not_false_eq_true, IsInfinite, BEq.rfl, Bool.and_self, Bool.or_self,
      Bool.and_true, beq_iff_eq, reduceCtorEq, Format.decodeNat, ↓reduceIte, exists_const,
      Bool.true_and, Bool.true_or, Bool.or_true, Bool.and_eq_true, Bool.or_eq_true, or_self,
      and_self, tsub_le_iff_right, le_add_iff_nonneg_right, zero_le, Nat.sub_eq_zero_of_le,
      Format.decodePositiveFinite_zero, Dyadic.neg_eq, Dyadic.zero_negative, Bool.not_false,
      Dyadic.zero_significand, Dyadic.zero_exponent, not_lt, Bool.exists_bool, false_iff, not_or,
      Format.decodePositiveFinite_negative, iff_false, not_true_eq_false,
      NumericalValue.infinity.injEq, Bool.false_eq, exists_eq, Bool.true_eq] <;>
    (try split_ifs) <;> (try simp_all only [not_false_eq_true, and_self, not_lt, tsub_le_iff_right,
      le_add_iff_nonneg_right, zero_le]) <;> omega

/-- The NaN code is the only code that decodes to an exceptional value. -/
private theorem isNaN_of_decode_eq_exceptional (value : ExecFloat.P3109 format)
    (exception : ExceptionalValue) (hdecode : value.decode = .exceptional exception) :
    value.IsNaN = true := by
  rw [decode_eq_decodeNat] at hdecode
  simp only [IsNaN, beq_iff_eq]
  cases hs : format.signedness <;> cases hd : format.domain <;>
    simp only [Format.decodeNat, Format.nanBits, hs, hd] at hdecode ⊢ <;>
    split_ifs at hdecode <;> assumption

/-- `isFinite` is true iff exact decoding produces a finite dyadic. -/
theorem isFinite_iff_decode (value : ExecFloat.P3109 format) :
    value.IsFinite = true ↔ ∃ exact, value.decode = .finite exact := by
  have hnan := isNaN_iff_decode value
  have hinfinite := isInf_iff_decode value
  simp only [IsFinite, Bool.not_eq_true', Bool.or_eq_false_iff]
  cases hdecode : value.decode with
  | finite exact => simp_all
  | infinity negative => simp_all
  | exceptional exception =>
      simp [isNaN_of_decode_eq_exceptional value exception hdecode]

/-- Testing for one agrees with equality of the exact rational observation to one. -/
theorem isOne_iff_toClosedRat (value : ExecFloat.P3109 format) :
    value.IsOne = true ↔ value.toClosedRat = .finite 1 := by
  unfold IsOne toClosedRat
  cases hdecode : value.decode with
  | finite exact =>
      simp only [Arithmetic.toRat, NumericalValue.finite.injEq]
      rw [Dyadic.Internal.compareScalable_eq_compare]
      simp only [beq_iff_eq, Dyadic.compare_eq_eq_iff]
      simp
  | infinity negative => simp [Arithmetic.toRat]
  | exceptional exception => simp [Arithmetic.toRat, Arithmetic.nan]

/-- Removing the sign partition gives the exact absolute value of every finite datum. -/
theorem abs_toRat_of_decode_finite (value : ExecFloat.P3109 format) (exact : Numerics.Dyadic)
    (hdecode : value.decode = .finite exact) :
    |exact.toRat| = (format.decodePositiveFinite value.magnitudeBits).toRat := by
  have hnonneg (bits : Nat) : 0 ≤ (format.decodePositiveFinite bits).toRat := by
    simpa using format.decodePositiveFinite_strictMono.monotone (Nat.zero_le bits)
  rw [decode_eq_decodeNat] at hdecode
  cases hs : format.signedness <;> cases hd : format.domain <;>
    simp only [Format.decodeNat, hs, hd] at hdecode <;>
    split_ifs at hdecode <;> cases hdecode <;>
    (try simp only [Dyadic.neg_toRat, abs_neg]) <;>
    rw [abs_of_nonneg (hnonneg _)] <;>
    simp only [hs, magnitudeBits, BEq.rfl, Bool.true_and, decide_eq_true_eq, not_lt,
      Format.nanBits, Bool.and_eq_true, beq_iff_eq, reduceCtorEq, false_and, ↓reduceIte] at * <;>
    split_ifs <;> first | rfl | omega

/-- A finite datum whose magnitude code satisfies `P` is a datum decoding to a finite value whose
absolute value satisfies `Q`, for any `P` and `Q` that agree through the decoding of magnitude
codes. -/
private theorem isFinite_and_iff_decode (value : ExecFloat.P3109 format) (P : Nat → Prop)
    (Q : Rat → Prop) (h : ∀ bits, P bits ↔ Q (format.decodePositiveFinite bits).toRat) :
    (value.IsFinite = true ∧ P value.magnitudeBits) ↔
      ∃ exact, value.decode = .finite exact ∧ Q |exact.toRat| := by
  constructor
  · rintro ⟨hfinite, hp⟩
    obtain ⟨exact, hdecode⟩ := (isFinite_iff_decode value).mp hfinite
    refine ⟨exact, hdecode, ?_⟩
    rw [abs_toRat_of_decode_finite value exact hdecode]
    exact (h _).mp hp
  · rintro ⟨exact, hdecode, hq⟩
    rw [abs_toRat_of_decode_finite value exact hdecode] at hq
    exact ⟨(isFinite_iff_decode value).mpr ⟨exact, hdecode⟩, (h _).mpr hq⟩

/-- Normality is an exact absolute-value bound at the first normal magnitude code. -/
theorem isNormal_iff_decode (value : ExecFloat.P3109 format) :
    value.IsNormal = true ↔ ∃ exact, value.decode = .finite exact ∧
      (format.decodePositiveFinite (2 ^ format.trailingBits)).toRat ≤ |exact.toRat| := by
  simp only [IsNormal, Bool.and_eq_true, decide_eq_true_eq]
  exact isFinite_and_iff_decode value (2 ^ format.trailingBits ≤ ·)
    ((format.decodePositiveFinite (2 ^ format.trailingBits)).toRat ≤ ·)
    fun bits => (format.minNormal_le_decodePositiveFinite_iff bits).symm

/-- Subnormality is an exact nonzero absolute-value bound below the first normal value. -/
theorem isSubnormal_iff_decode (value : ExecFloat.P3109 format) :
    value.IsSubnormal = true ↔ ∃ exact, value.decode = .finite exact ∧
      0 < |exact.toRat| ∧
      |exact.toRat| < (format.decodePositiveFinite (2 ^ format.trailingBits)).toRat := by
  simp only [IsSubnormal, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  exact isFinite_and_iff_decode value (fun bits => 0 < bits ∧ bits < 2 ^ format.trailingBits)
    (fun x => 0 < x ∧ x < (format.decodePositiveFinite (2 ^ format.trailingBits)).toRat)
    fun bits => (format.decodePositiveFinite_subnormal_iff bits).symm

/-- The zero code is the only datum whose exact rational observation is zero. -/
theorem isZero_iff_toClosedRat (value : ExecFloat.P3109 format) :
    value.IsZero = true ↔ value.toClosedRat = .finite 0 := by
  simp only [IsZero, beq_iff_eq]
  constructor
  · intro hzero
    rw [toClosedRat, decode_eq_decodeNat]
    rw [hzero]
    have hdecode : format.decodeNat 0 = .finite .zero := by
      simpa only [Format.decode, BitVec.toNat_ofNat, Nat.zero_mod] using format.decode_zero
    rw [hdecode]
    simp [Arithmetic.toRat]
  · intro hzero
    unfold toClosedRat at hzero
    cases hdecode : value.decode with
    | finite exact =>
        simp only [hdecode, Arithmetic.toRat, NumericalValue.finite.injEq] at hzero
        rw [decode_eq_format_decode] at hdecode
        exact (format.significand_eq_zero_iff_of_decode_eq_finite _ exact hdecode).mp
          ((Numerics.Dyadic.toRat_eq_zero_iff exact).mp hzero)
    | infinity negative => simp only [hdecode, Arithmetic.toRat, reduceCtorEq] at hzero
    | exceptional exception =>
        simp only [hdecode, Arithmetic.toRat, Arithmetic.nan, reduceCtorEq] at hzero

/-- `isSignMinus` agrees with strict comparison against zero, under which NaN is unordered. -/
theorem isSignMinus_iff_less_zero (value : ExecFloat.P3109 format) :
    value.IsSignMinus = true ↔ value.CompareLess (zero (format := format)) = true := by
  rw [less_iff_orderIndex]
  have hboundary := format.one_lt_signBoundary
  cases hs : format.signedness <;>
    (by_cases hsign : format.signBoundary < value.toNatBits) <;>
    simp [IsSignMinus, IsNaN, orderIndex, Format.orderIndex, Format.nanBits, hs, hsign]
  omega

end FloatLib.Floats.ExecFloat.P3109
