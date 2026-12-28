/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Adjacent
public import FloatLib.Floats.Formats.OCP.MX.Standard.Format

/-!
# OCP MX decoding in a binary format

`Tensor.decode_finite` gives the exact value of a stored position, an element times a power of
two, with no range limit. A decoder that returns binary32 computes that product in binary32. Here
we prove that it loses nothing: inside the finite range of the destination the exact value is a
value of the destination (`Tensor.toRat?_ofRat_decode`), so the one rounded multiplication of the
element by the scale returns it (`Tensor.toRat?_mul_decode`). Binary32 holds every element and
every scale, so there the statement assumes nothing of the factors
(`Tensor.toRat?_mul_decode_binary32`).

The destination is any IEEE format with at least 6 fraction bits whose least subnormal is at most
`2 ^ (-143)`, such as binary32 and binary64. An element of the six profiles is `m * 2 ^ e` with
`|m| < 2 ^ 7` and `-16 ≤ e ≤ 15` (`Element.exists_eq_int_mul_zpow`), and an E8M0 exponent is at
least `-127`, so `2 ^ (-143)` is the finest step of a decoded value. Bfloat16 has the precision, but
its least subnormal is `2 ^ (-133)`.

The theorems are about values. They say nothing of the sign of a zero.

Reference: OCP Microscaling Formats (MX) Specification v1.0, §§5.1-5.4.
-/

public section

namespace FloatLib.Floats.Formats.OCP.MX.Standard

open FloatLib.Numerics FloatLib.Floats.Formats
open FloatLib.Floats.Formats.BinaryInterchange

/-- Every finite element word is a multiple `m * 2 ^ e` with `|m| < 2 ^ 7` and `-16 ≤ e ≤ 15`,
checked on the finite words of the six profiles. -/
private theorem Element.candidates_dyadic (profile : Profile) :
    ∀ c ∈ Element.candidates profile, ∃ k ∈ List.range 32,
      (c.2 / 2 ^ ((k : ℤ) - 16)).den = 1 ∧ (c.2 / 2 ^ ((k : ℤ) - 16)).num.natAbs < 2 ^ 7 := by
  cases profile <;> decide +kernel

/-- The value of a finite element word of any profile is `m * 2 ^ e` with `|m| < 2 ^ 7` and
`-16 ≤ e ≤ 15`. The INT8 value `127 / 64` needs the 7 bits, and the least E5M2 subnormal the
exponent `-16`. -/
theorem Element.exists_eq_int_mul_zpow {profile : Profile} {word : Element profile} {q : ℚ}
    (h : Element.toRat? word = some q) :
    ∃ m e : ℤ, q = m * 2 ^ e ∧ m.natAbs < 2 ^ 7 ∧ -16 ≤ e ∧ e ≤ 15 := by
  obtain ⟨k, hk, hden, hnum⟩ :=
    Element.candidates_dyadic profile (word, q) (Element.mem_candidates.mpr h)
  have := List.mem_range.mp hk
  refine ⟨_, (k : ℤ) - 16, ?_, hnum, by omega, by omega⟩
  rw [Rat.intCast_num_of_den_eq_one hden, div_mul_cancel₀ _ (zpow_ne_zero _ two_ne_zero)]

/-- A rational `m * 2 ^ e` within the precision, the least exponent and the finite range of an
IEEE format converts to that format with no error. -/
private theorem toRat?_ofRat_int_mul_zpow {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)
    {m e : ℤ} (hm : m.natAbs < 2 ^ (fmt.fracWidth + 1)) (he : fmt.minSubnormalExponent ≤ e)
    (hrange : |((m * 2 ^ e : ℚ) : ℝ)| ≤ Model.toReal (Model.posMaxFinite fmt)) :
    Model.toRat? (Model.ofRat fmt (m * 2 ^ e)) = some (m * 2 ^ e : ℚ) := by
  have hd : (Numerics.Dyadic.ofScaledInt m e).toRat = m * 2 ^ e :=
    Numerics.Dyadic.ofScaledInt_toRat m e
  have hgrid := Model.Dyadic.genericFormat_of_significand_lt fmt
    (Numerics.Dyadic.ofScaledInt m e) hm he
  rw [← Numerics.Dyadic.cast_toRat, hd] at hgrid
  have hfinite := Model.isFinite_ofRat (format := fmt) _ hfmt hrange
  refine Model.Algebraic.toRat?_eq_some_of_toReal_eq hfinite ?_
  rw [Model.toReal_ofRat_eq_roundAt _ hfmt hfinite, Model.roundAt_of_genericFormat fmt hgrid]

namespace Tensor

variable {ι γ : Type} {group : ι → γ} {profile : Profile} {overflow : OverflowMode}
  {fmt : FloatFormat}

/-- A position that decodes to a finite value has a finite scale `2 ^ exponent` and a finite
element, and its value is their product. -/
private theorem exists_value_eq_mul (t : Block.Tensor (format group profile overflow)) (i : ι)
    {v : SignedRat} (h : t.decode i = .finite v) :
    ∃ exponent q, (scaleCode t i).exponent? = some exponent ∧
      Element.toRat? (t.elements i) = some q ∧ v.value = q * 2 ^ exponent := by
  cases hscale : (scaleCode t i).exponent? with
  | none => simp [decode_of_nan_scale t i hscale] at h
  | some exponent =>
    cases hword : Element.decode (t.elements i) with
    | finite w =>
      rw [decode_finite t i hscale hword, NumericalValue.finite.injEq] at h
      exact ⟨exponent, w.value, rfl, by simp [Element.toRat?, hword], by simp [← h]⟩
    | infinity negative => simp [decode_infinity t i hscale hword] at h
    | exceptional e =>
      rw [Block.Tensor.decode_exceptional t i
        ((isFinite_iff t i).mpr ⟨exponent, hscale⟩) hword] at h
      cases h

/-- **A decoded OCP MX value is a value of binary32.** In an IEEE format with at least 6 fraction
bits and a least subnormal of at most `2 ^ (-143)`, the finite value of any stored position
converts with no error whenever its magnitude is at most the largest finite value. The range is a
hypothesis because the largest E5M2 element at the scale `2 ^ 127` is beyond binary32. -/
theorem toRat?_ofRat_decode (hfmt : fmt.isIEEE = true) (hfrac : 6 ≤ fmt.fracWidth)
    (hmin : fmt.minSubnormalExponent ≤ -143)
    (t : Block.Tensor (format group profile overflow)) (i : ι) {v : SignedRat}
    (h : t.decode i = .finite v)
    (hrange : |(v.value : ℝ)| ≤ Model.toReal (Model.posMaxFinite fmt)) :
    Model.toRat? (Model.ofRat fmt v.value) = some v.value := by
  obtain ⟨exponent, q, hscale, hq, hv⟩ := exists_value_eq_mul t i h
  obtain ⟨m, e, rfl, hm, he, -⟩ := Element.exists_eq_int_mul_zpow hq
  have hexponent := (E8M0.exponent?_bounds hscale).1
  rw [mul_assoc, ← zpow_add₀ two_ne_zero] at hv
  rw [hv] at hrange ⊢
  exact toRat?_ofRat_int_mul_zpow hfmt
    (hm.trans_le (Nat.pow_le_pow_right two_pos (by omega))) (by omega) hrange

/-- **Decoding by one multiplication is exact.** Under the hypotheses of `toRat?_ofRat_decode`,
let `x` hold the element and `y` the scale `2 ^ exponent` of a position, both exactly. Their
product, rounded once in the destination, has the exact value the position decodes to. -/
theorem toRat?_mul_decode (hfmt : fmt.isIEEE = true) (hfrac : 6 ≤ fmt.fracWidth)
    (hmin : fmt.minSubnormalExponent ≤ -143)
    (t : Block.Tensor (format group profile overflow)) (i : ι) {v : SignedRat}
    (h : t.decode i = .finite v) (hrange : |(v.value : ℝ)| ≤ Model.toReal (Model.posMaxFinite fmt))
    {exponent : Int} (hscale : (scaleCode t i).exponent? = some exponent) {x y : Model fmt} {q : ℚ}
    (hq : Element.toRat? (t.elements i) = some q) (hx : Model.toRat? x = some q)
    (hy : Model.toRat? y = some (2 ^ exponent)) :
    Model.toRat? (Model.mul x y) = some v.value := by
  obtain ⟨exponent', q', hscale', hq', hv⟩ := exists_value_eq_mul t i h
  obtain rfl : exponent' = exponent := Option.some.inj (hscale'.symm.trans hscale)
  obtain rfl : q' = q := Option.some.inj (hq'.symm.trans hq)
  have hz := toRat?_ofRat_decode hfmt hfrac hmin t i h hrange
  rw [hv] at hz ⊢
  exact Model.toRat?_mul_of_representable hfmt hx hy hz

/-- **Decoding by one binary32 multiplication is exact in range.** Convert the element and the scale
of a position to binary32 and multiply once. When the magnitude of the decoded value is at most the
largest finite binary32 value, the rounded product is that value. -/
theorem toRat?_mul_decode_binary32 (t : Block.Tensor (format group profile overflow)) (i : ι)
    {v : SignedRat} (h : t.decode i = .finite v)
    (hrange : |(v.value : ℝ)| ≤ Model.toReal (Model.posMaxFinite .binary32)) {exponent : Int}
    (hscale : (scaleCode t i).exponent? = some exponent) {q : ℚ}
    (hq : Element.toRat? (t.elements i) = some q) :
    Model.toRat? (Model.mul (Model.ofRat .binary32 q) (Model.ofRat .binary32 (2 ^ exponent))) =
      some v.value := by
  have hmax : Model.toReal (Model.posMaxFinite .binary32) = (((2 ^ 24 - 1) * 2 ^ 104 : ℚ) : ℝ) :=
    Model.Algebraic.toReal_of_toRat?_eq_some (by decide +kernel)
  obtain ⟨hlow, hhigh⟩ := E8M0.exponent?_bounds hscale
  have hscaleExact : Model.toRat? (Model.ofRat .binary32 (2 ^ exponent)) = some (2 ^ exponent) := by
    have hpow : (2 : ℚ) ^ exponent ≤ (2 ^ 24 - 1) * 2 ^ 104 :=
      (zpow_le_zpow_right₀ one_le_two hhigh).trans (by norm_num)
    have := toRat?_ofRat_int_mul_zpow (fmt := .binary32) (by decide) (m := 1) (e := exponent)
      (by decide) (le_trans (by decide) hlow) (by
        rw [hmax, ← Rat.cast_abs, Rat.cast_le, Int.cast_one, one_mul, abs_of_pos (by positivity)]
        exact hpow)
    simpa using this
  have helementExact : Model.toRat? (Model.ofRat .binary32 q) = some q := by
    obtain ⟨m, e, rfl, hm, he, he'⟩ := Element.exists_eq_int_mul_zpow hq
    refine toRat?_ofRat_int_mul_zpow (by decide) (hm.trans (by decide))
      (le_trans (by decide) he) ?_
    have hm' : |(m : ℚ)| ≤ 2 ^ 7 := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hm.le
    rw [hmax, ← Rat.cast_abs, Rat.cast_le, abs_mul, abs_of_pos (show (0 : ℚ) < 2 ^ e by positivity)]
    calc |(m : ℚ)| * 2 ^ e ≤ 2 ^ 7 * 2 ^ (15 : ℤ) :=
          mul_le_mul hm' (zpow_le_zpow_right₀ one_le_two he') (by positivity) (by positivity)
      _ ≤ (2 ^ 24 - 1) * 2 ^ 104 := by norm_num
  exact toRat?_mul_decode (by decide) (by decide) (by decide) t i h hrange hscale hq helementExact
    hscaleExact

end Tensor

end FloatLib.Floats.Formats.OCP.MX.Standard
