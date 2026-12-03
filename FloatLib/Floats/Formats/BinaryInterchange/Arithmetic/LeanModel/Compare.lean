/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.LeanModel.MulDiv
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.Compare.Finite

/-!
# Classification and comparison agree with Lean's floating-point model

Lean's logical model of its native floats unpacks a word into an inductive value and compares
two such values by cases: a NaN is unordered, infinities are ordered by sign, the zeros are
equal, and finite values of one sign are ordered by exponent and then by significand. For every
IEEE descriptor that comparison is FloatLib's own (`compare_toModel`), on every pair of words,
NaNs and infinities included. So are the three tests of the model: NaN (`isNaN_toModel`),
infinity (`isInf_toModel`) and, in `LeanModel.MulDiv`, finiteness.

The comparison by exponent and then significand is right because the unpacked value of a word is
in canonical form (`toModel_finite_bounds`): its significand has at most `fracWidth + 1` bits,
and it has exactly that many unless the exponent is the least one.

The statements are about Lean definitions on both sides. They assume nothing about the machine
instructions that a compiled native comparison runs.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

open Float.Model (UnpackedFloat)
open Float.Model.UnpackedFloat

variable {fmt : FloatFormat}

/-! ## The unpacked value of a word, by its class -/

/-- For an IEEE descriptor, Lean's model unpacks a NaN to its one NaN. -/
theorem toModel_of_isNaN (hfmt : fmt.isIEEE = true) (x : Model fmt) (hx : isNaN x = true) :
    toModel x = .notANumber := by
  have hencoding := ((FloatFormat.isIEEE_eq_true_iff fmt).mp hfmt).1
  exact (toModel_eq_notANumber_iff x).2 (by simpa [isNaN, hencoding] using hx)

/-- An all-ones exponent field is the all-ones exponent word of Lean's model. -/
private theorem unpackExponent_eq_ones (x : Model fmt) (h : expField x = fmt.expAllOnesNat) :
    unpackExponent (toModelBits x) = -1#_ := by
  apply BitVec.toNat_inj.mp
  rw [unpackExponent_toNat, h, toNat_neg_one_exponentBits]

/-- For an IEEE descriptor, Lean's model unpacks an infinity to the infinity of its sign. -/
theorem toModel_of_isInfinite (hfmt : fmt.isIEEE = true) (x : Model fmt)
    (hx : isInfinite x = true) : toModel x = .infinity (modelSign (signBit x)) := by
  have hencoding := ((FloatFormat.isIEEE_eq_true_iff fmt).mp hfmt).1
  have hparts : expField x = fmt.expAllOnesNat ∧ fracField x = 0 := by
    simpa [isInfinite, hencoding, IEEE.isInfinite] using hx
  have hm : unpackMantissa (toModelBits x) = 0#_ := by
    apply BitVec.toNat_inj.mp
    simpa only [unpackMantissa_toNat, BitVec.toNat_ofNat, Nat.zero_mod] using hparts.2
  have hs : Sign.ofBitVec (unpackSign (toModelBits x)) = modelSign (signBit x) := by
    have h := modelSignBit_ofBitVec_unpackSign x
    cases hsign : Sign.ofBitVec (unpackSign (toModelBits x)) <;>
      cases hbit : signBit x <;> simp_all [modelSignBit, modelSign]
  simp [toModel, unpack, unpackExponent_eq_ones x hparts.1, hm, hs]

/-- For an IEEE descriptor, Lean's model unpacks a zero to the zero of its sign. -/
theorem toModel_of_isZero (hfmt : fmt.isIEEE = true) (x : Model fmt) (hx : isZero x = true) :
    toModel x = .zero (modelSign (signBit x)) := by
  apply toModel_eq_zero_of_ieeeToDyadic?_eq_some x (signBit x) 0
  simpa [toDyadic?, hfmt] using toDyadic?_eq_zero_of_isZero_eq_true x hx

/-- For an IEEE descriptor, Lean's NaN test on the unpacked value is the format's. -/
theorem isNaN_toModel (hfmt : fmt.isIEEE = true) (x : Model fmt) :
    (toModel x).isNaN = isNaN x := by
  cases hx : isNaN x
  · have hencoding := ((FloatFormat.isIEEE_eq_true_iff fmt).mp hfmt).1
    have hne : toModel x ≠ .notANumber := fun h => by
      have := (toModel_eq_notANumber_iff x).1 h
      simp [isNaN, hencoding, this] at hx
    cases hm : toModel x <;> simp_all [UnpackedFloat.isNaN]
  · rw [toModel_of_isNaN hfmt x hx]
    rfl

/-- For an IEEE descriptor, Lean's infinity test on the unpacked value is the format's. -/
theorem isInf_toModel (hfmt : fmt.isIEEE = true) (x : Model fmt) :
    (toModel x).isInf = isInfinite x := by
  cases hinf : isInfinite x
  · cases hnan : isNaN x
    · have hfinite := isFinite_toModel hfmt x
      rw [isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false x hnan hinf] at hfinite
      cases hm : toModel x <;> simp_all [UnpackedFloat.isFinite, UnpackedFloat.isInf]
    · rw [toModel_of_isNaN hfmt x hnan]
      rfl
  · rw [toModel_of_isInfinite hfmt x hinf]
    rfl

/-! ## Canonical form -/

/--
**The unpacked value of a word is in canonical form.** When Lean's model unpacks a word to a
finite nonzero value, its significand is below `2 ^ (fracWidth + 1)`, its exponent is at least
the least subnormal exponent, and the significand is at least `2 ^ fracWidth` unless the exponent
is that least one. This holds for every descriptor, since the model reads only the field widths.
-/
theorem toModel_finite_bounds {x : Model fmt} {sign : Sign} {mantissa : Nat} {exponent : Int}
    {hmantissa : 0 < mantissa} (hx : toModel x = .finite sign mantissa exponent hmantissa) :
    mantissa < 2 ^ (fmt.fracWidth + 1) ∧ fmt.ieeeMinSubnormalExponent ≤ exponent ∧
      (exponent = fmt.ieeeMinSubnormalExponent ∨ 2 ^ fmt.fracWidth ≤ mantissa) := by
  have hdecode : ieeeToDyadic? x = some ⟨modelSignBit sign, mantissa, exponent⟩ := by
    rw [ieeeToDyadic?_eq_unpackedToDyadic?_toModel, hx]
    rfl
  have hfrac := fracField_lt_pow2 x
  rcases ieeeToDyadic?_eq_some_cases hdecode with ⟨-, -, hd⟩ | ⟨-, -, hd⟩ | ⟨hexp, hd⟩
  · have hzero : mantissa = 0 := congrArg Numerics.Dyadic.significand hd
    omega
  · have hm : mantissa = fracField x := congrArg Numerics.Dyadic.significand hd
    have he : exponent = fmt.ieeeMinSubnormalExponent := congrArg Numerics.Dyadic.exponent hd
    exact ⟨by rw [hm, pow_succ]; omega, he.ge, .inl he⟩
  · have hm : mantissa = pow2 fmt.fracWidth + fracField x :=
      congrArg Numerics.Dyadic.significand hd
    have he : exponent = Int.ofNat (expField x) -
        Int.ofNat (FloatFormat.ieeeNormalMantissaExpOffset fmt) :=
      congrArg Numerics.Dyadic.exponent hd
    rw [pow2_eq_two_pow] at hm
    refine ⟨by rw [hm, pow_succ]; omega, ?_, .inr (by omega)⟩
    simp only [he, FloatFormat.ieeeMinSubnormalExponent, FloatFormat.ieeeNormalMantissaExpOffset,
      Int.ofNat_eq_natCast]
    push_cast
    omega

/-- The condition of `toModel_finite_bounds` on an unpacked value: canonical form at fraction
width `f` and least exponent `emin`. -/
private def Canonical (f : Nat) (emin : Int) : UnpackedFloat → Prop
  | .finite _ mantissa exponent _ =>
      mantissa < 2 ^ (f + 1) ∧ emin ≤ exponent ∧ (exponent = emin ∨ 2 ^ f ≤ mantissa)
  | _ => True

/-- The unpacked value of every word is in canonical form. -/
private theorem canonical_toModel (x : Model fmt) :
    Canonical fmt.fracWidth fmt.ieeeMinSubnormalExponent (toModel x) := by
  cases hx : toModel x with
  | finite sign mantissa exponent hmantissa => exact toModel_finite_bounds hx
  | _ => trivial

/-! ## Comparison -/

/--
Positive values in canonical form are ordered by exponent and then by significand: a larger
exponent means a normal significand, which outweighs every significand of a smaller exponent.
-/
private theorem compare_then_eq_compare_mul {f : Nat} {emin : Int} {m₁ m₂ : Nat} {e₁ e₂ : Int}
    (h₁ : m₁ < 2 ^ (f + 1) ∧ emin ≤ e₁ ∧ (e₁ = emin ∨ 2 ^ f ≤ m₁))
    (h₂ : m₂ < 2 ^ (f + 1) ∧ emin ≤ e₂ ∧ (e₂ = emin ∨ 2 ^ f ≤ m₂)) :
    (Ord.compare e₁ e₂).then (Ord.compare m₁ m₂) =
      Ord.compare ((m₁ : ℝ) * (2 : ℝ) ^ e₁) ((m₂ : ℝ) * (2 : ℝ) ^ e₂) := by
  have below : ∀ {m m' : Nat} {e e' : Int}, m < 2 ^ (f + 1) → 2 ^ f ≤ m' → e < e' →
      (m : ℝ) * (2 : ℝ) ^ e < (m' : ℝ) * (2 : ℝ) ^ e' := by
    intro m m' e e' hm hm' he
    have hpos : (0 : ℝ) < 2 ^ e := zpow_pos two_pos _
    calc (m : ℝ) * 2 ^ e < (2 : ℝ) ^ (f + 1) * 2 ^ e :=
          mul_lt_mul_of_pos_right (by exact_mod_cast hm) hpos
      _ = 2 ^ f * 2 ^ (e + 1) := by
          rw [pow_succ, zpow_add_one₀ two_ne_zero]
          ring
      _ ≤ 2 ^ f * 2 ^ e' :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two (by omega)) (by positivity)
      _ ≤ (m' : ℝ) * 2 ^ e' :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm') (by positivity)
  rcases lt_trichotomy e₁ e₂ with he | rfl | he
  · rw [compare_lt_iff_lt.mpr he,
      compare_lt_iff_lt.mpr (below h₁.1 (h₂.2.2.resolve_left (by omega)) he)]
    rfl
  · rw [compare_eq_iff_eq.mpr rfl]
    change Ord.compare m₁ m₂ = _
    have hpos : (0 : ℝ) < 2 ^ e₁ := zpow_pos two_pos _
    rcases lt_trichotomy m₁ m₂ with hm | rfl | hm
    · rw [compare_lt_iff_lt.mpr hm,
        compare_lt_iff_lt.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast hm) hpos)]
    · rw [compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr rfl]
    · rw [compare_gt_iff_gt.mpr hm,
        compare_gt_iff_gt.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast hm) hpos)]
  · rw [compare_gt_iff_gt.mpr he,
      compare_gt_iff_gt.mpr (below h₂.1 (h₁.2.2.resolve_left (by omega)) he)]
    rfl

/-- Negating both sides swaps a comparison of reals. -/
private theorem compare_neg_neg (a b : ℝ) :
    Ord.compare (-a) (-b) = (Ord.compare a b).swap := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [compare_lt_iff_lt.mpr h, compare_gt_iff_gt.mpr (neg_lt_neg h)]
    rfl
  · rw [compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr rfl]
    rfl
  · rw [compare_gt_iff_gt.mpr h, compare_lt_iff_lt.mpr (neg_lt_neg h)]
    rfl

/--
Lean's comparison of two finite unpacked values in one canonical form is the comparison of their
real values.
-/
private theorem compare_eq_compare_unpackedToReal {f : Nat} {emin : Int} {u₁ u₂ : UnpackedFloat}
    (hf₁ : u₁.isFinite = true) (hf₂ : u₂.isFinite = true) (hc₁ : Canonical f emin u₁)
    (hc₂ : Canonical f emin u₂) :
    u₁.compare u₂ = some (Ord.compare (unpackedToReal u₁) (unpackedToReal u₂)) := by
  have pos : ∀ {m : ℕ} (e : ℤ), 0 < m → (0 : ℝ) < (m : ℝ) * (2 : ℝ) ^ e :=
    fun e hm => by positivity
  cases u₁ with
  | notANumber => cases hf₁
  | infinity sign => cases hf₁
  | zero sign₁ =>
      cases u₂ with
      | notANumber => cases hf₂
      | infinity sign => cases hf₂
      | zero sign₂ => simp [UnpackedFloat.compare]
      | finite sign₂ m₂ e₂ h₂ =>
          have hpos := pos e₂ h₂
          cases sign₂ <;>
            simp only [UnpackedFloat.compare, unpackedToReal_zero, unpackedToReal_finite,
              modelSignBit, Flocq.bpow_binaryRadix, Option.some.injEq] <;> symm
          · exact compare_gt_iff_gt.mpr (by simpa using hpos)
          · exact compare_lt_iff_lt.mpr (by simpa using hpos)
  | finite sign₁ m₁ e₁ h₁ =>
      have hpos₁ := pos e₁ h₁
      cases u₂ with
      | notANumber => cases hf₂
      | infinity sign => cases hf₂
      | zero sign₂ =>
          cases sign₁ <;>
            simp only [UnpackedFloat.compare, unpackedToReal_zero, unpackedToReal_finite,
              modelSignBit, Flocq.bpow_binaryRadix, Option.some.injEq] <;> symm
          · exact compare_lt_iff_lt.mpr (by simpa using hpos₁)
          · exact compare_gt_iff_gt.mpr (by simpa using hpos₁)
      | finite sign₂ m₂ e₂ h₂ =>
          have hpos₂ := pos e₂ h₂
          have hlex := compare_then_eq_compare_mul hc₁ hc₂
          cases sign₁ <;> cases sign₂ <;>
            simp only [UnpackedFloat.compare, unpackedToReal_finite, modelSignBit,
              Flocq.bpow_binaryRadix, Option.some.injEq] <;> symm
          · simpa [neg_mul] using (compare_neg_neg _ _).trans (congrArg Ordering.swap hlex.symm)
          · exact compare_lt_iff_lt.mpr (by
              simp only [Bool.false_eq_true, ite_true, ite_false]
              linarith)
          · exact compare_gt_iff_gt.mpr (by
              simp only [Bool.false_eq_true, ite_true, ite_false]
              linarith)
          · simpa using hlex.symm

/--
**Lean's comparison is FloatLib's.** For an IEEE descriptor and any two words, the comparison of
Lean's floating-point model on their unpacked values is `Model.compare`: unordered when either is
a NaN, infinities by sign, the two zeros equal, and finite values by their real values.
-/
theorem compare_toModel (hfmt : fmt.isIEEE = true) (x y : Model fmt) :
    (toModel x).compare (toModel y) = compare x y := by
  cases hxNaN : isNaN x
  swap
  · rw [toModel_of_isNaN hfmt x hxNaN, (compare_eq_none_iff x y).2 (.inl hxNaN)]
    rfl
  cases hyNaN : isNaN y
  swap
  · rw [toModel_of_isNaN hfmt y hyNaN, (compare_eq_none_iff x y).2 (.inr hyNaN)]
    cases toModel x <;> rfl
  rw [compare_eq_some_compareNonNaN x y hxNaN hyNaN]
  have hxInf := isInf_toModel hfmt x
  have hyInf := isInf_toModel hfmt y
  have hxNot := isNaN_toModel hfmt x
  have hyNot := isNaN_toModel hfmt y
  rw [hxNaN] at hxNot
  rw [hyNaN] at hyNot
  cases hxi : isInfinite x <;> cases hyi : isInfinite y
  · -- Both finite: both sides compare the real values.
    have hx := isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false x hxNaN hxi
    have hy := isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false y hyNaN hyi
    obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite hx
    obtain ⟨dy, hdy⟩ := exists_toDyadic?_of_isFinite hy
    have hright : compareNonNaN x y hxNaN hyNaN = Ord.compare (toReal x) (toReal y) := by
      have h := compare_eq_some_cmpDyadic_of_toDyadic? x y hdx hdy
      rw [compare_eq_some_compareNonNaN x y hxNaN hyNaN, Option.some.injEq] at h
      rw [h, cmpDyadic_eq_compare, toReal_eq, toReal_eq, hdx, hdy]
    rw [hright, toReal_eq_unpackedToReal_toModel hfmt x, toReal_eq_unpackedToReal_toModel hfmt y]
    exact compare_eq_compare_unpackedToReal (by rw [isFinite_toModel hfmt, hx])
      (by rw [isFinite_toModel hfmt, hy]) (canonical_toModel x) (canonical_toModel y)
  · -- A finite value against an infinity.
    rw [toModel_of_isInfinite hfmt y hyi]
    rw [hxi] at hxInf
    cases hm : toModel x <;> cases hs : signBit y <;>
      simp_all [UnpackedFloat.compare, UnpackedFloat.isInf, UnpackedFloat.isNaN, compareNonNaN,
        modelSign]
  · -- An infinity against a finite value.
    rw [toModel_of_isInfinite hfmt x hxi]
    rw [hyi] at hyInf
    cases hm : toModel y <;> cases hs : signBit x <;>
      simp_all [UnpackedFloat.compare, UnpackedFloat.isInf, UnpackedFloat.isNaN, compareNonNaN,
        modelSign]
  · -- Two infinities are ordered by sign.
    rw [toModel_of_isInfinite hfmt x hxi, toModel_of_isInfinite hfmt y hyi]
    cases hsx : signBit x <;> cases hsy : signBit y <;>
      simp [UnpackedFloat.compare, compareNonNaN, hxi, hyi, hsx, hsy, modelSign] <;> rfl

end FloatLib.Floats.Formats.BinaryInterchange.Model
