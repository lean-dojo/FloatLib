/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.ExactRational
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.Instances
public import FloatLib.Floats.Formats.IEEE754.Native.Integer.Constructors
public import FloatLib.Floats.Formats.IEEE754.Native.Integer.FromInt
public import FloatLib.Floats.Formats.IEEE754.Native.MulDiv

import FloatLib.Floats.Formats.BinaryInterchange.Configured.Rounding.Proof
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Basic

/-!
# Lean's scientific literals are decimals rounded once

Lean's logical model computes the value `m * 10 ^ e` of a scientific literal by one product or
one quotient of exact operands, after two cutoffs that spare it huge powers of ten: an infinity
for `e > 2 ^ w`, and a zero for `e < -(2 ^ w + log₂ m)`, with `w` the exponent width.

* `ofModel_ofScientific`: for an IEEE descriptor whose fraction width is at most `2 * 2 ^ w`,
  the packed result is `ofRat fmt (m * 10 ^ e)`, the decimal rounded once to nearest even, for
  every `m` and `e`: a subnormal, a zero and an infinity included.
* `ofFloat32_ofScientific`, `ofFloat_ofScientific`: a scientific literal of `Float32` or `Float`
  imports as the literal of `Binary32` or `Binary64`, which is `ofRat` of the decimal. For a
  short mantissa and exponent Lean multiplies or divides by an entry of a table of powers of
  ten instead of calling its model: the operands are exact there, so that is one rounding too.
* `toModel_ofFloat32_ofUInt64`, `toModel_ofFloat_ofUInt64`: the conversion of an unsigned 64-bit
  integer, which that short path starts from. The same integer-import law holds for `UInt8`,
  `UInt16`, `UInt32` and `USize`.

The fraction-width bound suffices for the lower cutoff; without any width restriction the
agreement is false. With two exponent bits and 32 fraction bits, the model returns `+0` for
`1e-5`, but nearest-even rounding in units of `2 ^ -32` gives fraction field `42950`.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

open Float.Model.UnpackedFloat
open FloatLib.Numerics

variable {fmt : FloatFormat}

/-- The conversion of a natural number times a power of ten rounds that natural number. -/
private theorem ofRat_natCast_mul_pow (fmt : FloatFormat) (m k : Nat) :
    ofRat fmt ((m : ℚ) * 10 ^ (k : ℤ)) = roundRat fmt false (m * 10 ^ k) 1 := by
  rw [roundRat_eq_ofRat fmt false _ 1 one_ne_zero fun _ => rfl]
  congr 1
  simp

/-- The conversion of a natural number over a power of ten rounds that quotient. -/
private theorem ofRat_natCast_div_pow (fmt : FloatFormat) (m k : Nat) :
    ofRat fmt ((m : ℚ) * 10 ^ (-(k : ℤ))) = roundRat fmt false m (10 ^ k) := by
  rw [roundRat_eq_ofRat fmt false m (10 ^ k) (by positivity) fun _ => rfl]
  congr 1
  simp [div_eq_mul_inv]

/-- A power of ten is at least the power of two of the same exponent. -/
private theorem two_pow_le_mul_ten_pow {m : Nat} (hm : m ≠ 0) (k : Nat) : 2 ^ k ≤ m * 10 ^ k :=
  (Nat.pow_le_pow_left (by decide : 2 ≤ 10) k).trans
    (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm))

/-- Below the lower cutoff of Lean's model, a decimal is under half the least subnormal of a
format whose fraction width is at most twice `2 ^ expWidth`. -/
private theorem decimal_lt_half_minSubnormal (hfmt : fmt.isIEEE = true)
    (hwide : fmt.fracWidth ≤ 2 * 2 ^ fmt.expWidth) {m k : Nat}
    (hk : 2 ^ fmt.expWidth + m.log2 < k) :
    (m : ℝ) / 10 ^ k < bpow (fmt.minSubnormalExponent - 1) := by
  have hbias := FloatFormat.two_pow_expWidth_eq_two_mul_bias_add_two fmt
  have hexponent : fmt.minSubnormalExponent - 1 = -((fmt.bias + fmt.fracWidth : ℕ) : ℤ) := by
    rw [FloatFormat.minSubnormalExponent_eq_ieee fmt hfmt, FloatFormat.ieeeMinSubnormalExponent]
    push_cast
    simp only [Int.ofNat_eq_natCast]
    ring
  have hnat : m * 2 ^ (fmt.bias + fmt.fracWidth) < 10 ^ k := by
    have hm : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self
    have hsum : m.log2 + 1 + (fmt.bias + fmt.fracWidth) ≤ 3 * k := by
      generalize 2 ^ fmt.expWidth = width at hbias hwide hk
      omega
    calc m * 2 ^ (fmt.bias + fmt.fracWidth)
        < 2 ^ (m.log2 + 1) * 2 ^ (fmt.bias + fmt.fracWidth) :=
          Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos _)
      _ = 2 ^ (m.log2 + 1 + (fmt.bias + fmt.fracWidth)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by decide) hsum
      _ = 8 ^ k := by rw [pow_mul]; rfl
      _ ≤ 10 ^ k := Nat.pow_le_pow_left (by decide) k
  rw [hexponent, show bpow (-((fmt.bias + fmt.fracWidth : ℕ) : ℤ)) =
      (2 : ℝ) ^ (-((fmt.bias + fmt.fracWidth : ℕ) : ℤ)) from Flocq.bpow_binaryRadix _,
    zpow_neg, zpow_natCast, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hnat

/-- Lean's natural-number constructor packs the rounding of that natural number. -/
private theorem ofModel_ofNat_eq_roundRat (hfmt : fmt.isIEEE = true) (n : Nat) :
    ofModel fmt (Float.Model.UnpackedFloat.ofNat (FloatFormat.toModel fmt) n) =
      roundRat fmt false n 1 := by
  change ofModel fmt (Float.Model.UnpackedFloat.ofInt (FloatFormat.toModel fmt) (n : Int)) = _
  rw [ofModel_ofInt_eq_roundRat fmt hfmt]
  simp [SignedRat.negative_ofRat, show ¬(n : Rat) < 0 from not_lt.mpr (Nat.cast_nonneg n)]

/--
**Lean's scientific literal is the decimal rounded once.** For an IEEE descriptor whose fraction
width is at most `2 * 2 ^ expWidth`, the word that Lean's model packs for the literal
`m * 10 ^ e` is `ofRat fmt (m * 10 ^ e)`, for every `m` and `e`: the nearest value, a subnormal,
`+0` below half the least subnormal and `+inf` beyond the range.
-/
theorem ofModel_ofScientific (hfmt : fmt.isIEEE = true)
    (hwide : fmt.fracWidth ≤ 2 * 2 ^ fmt.expWidth) (m : Nat) (e : Int) :
    ofModel fmt (Float.Model.UnpackedFloat.ofScientific (FloatFormat.toModel fmt) m e) =
      ofRat fmt ((m : ℚ) * 10 ^ e) := by
  unfold Float.Model.UnpackedFloat.ofScientific
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceDIte, Nat.cast_zero, zero_mul]
    rw [ofRat_zero, posZero_eq_ofModel_zero]
  simp only [hm, ↓reduceDIte]
  have hbias := FloatFormat.two_pow_expWidth_eq_two_mul_bias_add_two fmt
  change ofModel fmt (if e > 2 ^ fmt.expWidth then _ else
    if e < -((2 ^ fmt.expWidth : Int) + m.log2) then _ else _) = _
  have hwidth : (0 : ℤ) ≤ 2 ^ fmt.expWidth := by positivity
  split_ifs with hbig hsmall hsign
  · -- Beyond the upper cutoff the decimal overflows.
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (hwidth.trans hbig.le)
    have hpos : m * 10 ^ k ≠ 0 := Nat.mul_ne_zero hm (by positivity)
    rw [ofRat_natCast_mul_pow, roundRat, ← posInf_eq_ofModel_infinity]
    refine (roundRatScaled_false_eq_posInf_of_maxNormal_lt fmt _ 1 0 hfmt hpos one_ne_zero
      ?_).symm
    rw [floorLog2_den_one _ hpos, add_zero, FloatFormat.maxNormalExponent_eq_ieee fmt hfmt]
    have hlog : fmt.bias + 1 ≤ (m * 10 ^ k).log2 := by
      rw [Nat.le_log2 hpos]
      refine le_trans (Nat.pow_le_pow_right (by decide) ?_) (two_pow_le_mul_ten_pow hm k)
      have hk : 2 ^ fmt.expWidth < k := by exact_mod_cast hbig
      omega
    simp only [FloatFormat.ieeeMaxNormalExponent, Int.ofNat_eq_natCast]
    omega
  · -- Below the lower cutoff it rounds to zero.
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, e = -(k : ℤ) := ⟨(-e).toNat, by omega⟩
    have hk : 2 ^ fmt.expWidth + m.log2 < k := by
      have h : ((2 ^ fmt.expWidth + m.log2 : ℕ) : ℤ) < k := by push_cast; omega
      exact_mod_cast h
    rw [ofRat_natCast_div_pow, roundRat, ← posZero_eq_ofModel_zero]
    refine (roundRatScaled_false_eq_posZero_of_lt_minSubnormal_sub_one fmt m (10 ^ k) 0 hfmt hm
      (by positivity) ?_).symm
    by_contra hnot
    have hlow := (scaledRatToReal_floorLog2_bounds m (10 ^ k) 0 hm (by positivity)).1
    have hle : bpow (fmt.minSubnormalExponent - 1) ≤ (m : ℝ) / 10 ^ k := by
      refine le_trans ((Flocq.bpow_le_bpow_iff binaryRadix _ _).2 (not_lt.mp hnot)) ?_
      simpa [scaledRatToReal] using hlow
    exact absurd (decimal_lt_half_minSubnormal hfmt hwide hk) (not_lt.mpr hle)
  · -- A decimal with a nonnegative exponent is a natural number, rounded once.
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hsign
    have hpos : m * 10 ^ k ≠ 0 := Nat.mul_ne_zero hm (by positivity)
    rw [ofRat_natCast_mul_pow, ← ofModel_ofNat_eq_roundRat hfmt]
    change ofModel fmt (roundWithAccuracy (FloatFormat.toModel fmt) .positive
      ((m <<< (FloatFormat.toModel fmt).mantissaBits) * 10 ^ ((k : ℤ).toNat))
      (-((FloatFormat.toModel fmt).mantissaBits : ℤ) + 0) .exact) = _
    rw [Int.toNat_natCast, add_zero,
      show (m <<< (FloatFormat.toModel fmt).mantissaBits) * 10 ^ k =
        (m * 10 ^ k) <<< (FloatFormat.toModel fmt).mantissaBits by
          simp only [Nat.shiftLeft_eq]; ring,
      roundWithAccuracy_shiftLeft_eq_ofNat _ hpos _ (by omega)]
  · -- A decimal with a negative exponent is a quotient, rounded once.
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, e = -(k : ℤ) := ⟨(-e).toNat, by omega⟩
    rw [ofRat_natCast_div_pow, roundRat]
    have h := roundRatScaled_eq_ofModel_div hfmt .positive .positive m (10 ^ k) 0 0
      (Nat.pos_of_ne_zero hm) (by positivity)
    simpa using h.symm

/-- Lean's natural-number constructor packs the conversion of that natural number. -/
theorem ofModel_ofNat_eq_ofRat (hfmt : fmt.isIEEE = true) (n : Nat) :
    ofModel fmt (Float.Model.UnpackedFloat.ofNat (FloatFormat.toModel fmt) n) =
      ofRat fmt (n : ℚ) := by
  rw [ofModel_ofNat_eq_roundRat hfmt, roundRat_eq_ofRat fmt false n 1 one_ne_zero fun _ => rfl]
  congr 1
  simp

/-- The decimal of a literal with a decimal exponent of either sign. -/
private theorem decimal_eq_ofScientific (m : Nat) (s : Bool) (e : Nat) :
    (m : ℚ) * 10 ^ (if s then Int.negOfNat e else Int.ofNat e) =
      (OfScientific.ofScientific m s e : ℚ) := by
  change _ = Rat.ofScientific m s e
  cases s
  · rw [Rat.ofScientific_false_def]
    simp
  · rw [Rat.ofScientific_true_def, Rat.mkRat_eq_div]
    simp [Int.negOfNat_eq, div_eq_mul_inv]

/--
The short path of a literal: a natural number up to `2 ^ p` in range, times or over a value that
is a power of ten exactly, is the decimal rounded once.
-/
private theorem natCast_mul_div_pow_ten (hfmt : fmt.isIEEE = true) {m : ℕ}
    (hm : (m : ℝ) ≤ 2 ^ (fmt.fracWidth + 1)) (hrange : (m : ℝ) ≤ toReal (posMaxFinite fmt))
    {y : Model fmt} {k : ℕ} (hy : toRat? y = some ((10 : ℚ) ^ k)) (hsign : signBit y = false)
    (s : Bool) :
    (if s then div (ofRat fmt (m : ℚ)) y else mul (ofRat fmt (m : ℚ)) y) =
      ofRat fmt (OfScientific.ofScientific m s k : ℚ) := by
  have hx := toRat?_ofRat_natCast hfmt m hm hrange
  have hsigns : signBit (ofRat fmt (m : ℚ)) = signBit y := by
    rw [signBit_ofRat hfmt, hsign]
    simp
  rw [← decimal_eq_ofScientific]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [mul_eq_ofRat hx hy fun _ => hsigns]
    simp
  · simp only [↓reduceIte]
    rw [div_eq_ofRat hfmt hx hy (by positivity) fun _ => hsigns]
    congr 1
    simp [Int.negOfNat_eq, div_eq_mul_inv]

/-- The largest finite value of an IEEE descriptor is at least `2 ^ n` for `n` up to the largest
exponent. -/
private theorem two_pow_le_toReal_posMaxFinite (fmt : FloatFormat) {n : ℕ}
    (hn : (n : ℤ) ≤ fmt.maxNormalExponent) : (2 : ℝ) ^ n ≤ toReal (posMaxFinite fmt) := by
  refine le_trans ?_ (bpow_maxNormalExponent_le_toReal_posMaxFinite fmt)
  rw [show bpow fmt.maxNormalExponent = (2 : ℝ) ^ fmt.maxNormalExponent from
    Flocq.bpow_binaryRadix _, ← zpow_natCast]
  exact zpow_le_zpow_right₀ (by norm_num) hn

end FloatLib.Floats.Formats.BinaryInterchange.Model

namespace FloatLib.Floats.ExecFloat.Binary

open Formats.BinaryInterchange

set_option hygiene false in
/--
`native_literal carrier conversion target format model bound entries` declares, for the native
type `carrier` that `conversion` imports into the configured type `target` of the descriptor
`format`, that a scientific literal imports as the configured literal: Lean takes its short
path, a product or a quotient by an entry of its table of powers of ten, for a mantissa below
`2 ^ bound` and a decimal exponent below `entries`, and its model otherwise.
-/
local macro "native_literal " carrier:ident conversion:ident target:ident format:ident
    model:ident bound:num entries:num : command => do
  let table := Lean.mkIdent (carrier.getId ++ `exactlyRepresentablePowersOfTen)
  let literal := Lean.mkIdent (carrier.getId ++ `ofScientific)
  let pack := Lean.mkIdent (carrier.getId ++ `Model ++ `ofScientific)
  let powers := Lean.mkIdent (Lean.Name.mkSimple s!"{conversion.getId}_powersOfTen")
  let name := Lean.mkIdent (Lean.Name.mkSimple s!"{conversion.getId}_ofScientific")
  let unsigned := Lean.mkIdent (Lean.Name.mkSimple s!"toModel_{conversion.getId}_ofUInt64")
  let mul := Lean.mkIdent (Lean.Name.mkSimple s!"toModel_{conversion.getId}_mul_of_isFinite")
  let div := Lean.mkIdent (Lean.Name.mkSimple s!"toModel_{conversion.getId}_div_of_isFinite")
  let read := Lean.mkIdent (Lean.Name.mkSimple s!"toModel_{conversion.getId}")
  let packed := Lean.mkIdent (`Model ++ Lean.Name.mkSimple s!"{model.getId}_pack")
  let word := Lean.mkIdent (`Model ++ model.getId)
  let unsignedLaws ← #[`UInt8, `UInt16, `UInt32, `UInt64, `USize].mapM fun type => do
    let convert := Lean.mkIdent (type ++ Lean.Name.mkSimple s!"to{carrier.getId}")
    let law := Lean.mkIdent (Lean.Name.mkSimple s!"toModel_{conversion.getId}_of{type}")
    let type := Lean.mkIdent type
    `(/-- Importing the native unsigned conversion gives `ofRat` of the integer's value,
      rounded once to nearest even. -/
      theorem $law (n : $type) :
          toModel ($conversion ($convert n) : $target) = Model.ofRat $format (n.toNat : ℚ) := by
        rw [$read:ident]
        change Model.ofModel $format
          (Float.Model.UnpackedFloat.ofNat (FloatFormat.toModel $format) n.toNat) = _
        exact Model.ofModel_ofNat_eq_ofRat (by decide) n.toNat)
  let scientific ← `(/-- Lean's table of powers of ten holds them exactly, with a clear sign bit. -/
    private theorem $powers : ∀ e : Fin $entries,
        Model.toRat? (toModel ($conversion ($table[e.val]'(by
          have := e.isLt; simp [$table:ident])) : $target)) = some ((10 : ℚ) ^ e.val) ∧
          Model.signBit (toModel ($conversion ($table[e.val]'(by
            have := e.isLt; simp [$table:ident])) : $target)) = false := by
      decide +kernel
    /-- **A native scientific literal is the decimal rounded once.** Its import is the
    configured literal, the conversion of the rational `m * 10 ^ ±e` to nearest even, for
    every mantissa and exponent: a subnormal, a zero and an infinity included. -/
    theorem $name (m : Nat) (s : Bool) (e : Nat) :
        ($conversion ($literal m s e) : $target) = OfScientific.ofScientific m s e := by
      apply Configured.Family.toModel_injective
      change toModel ($conversion ($literal m s e) : $target) =
        toModel (ofRat (OfScientific.ofScientific m s e : ℚ) : $target)
      rw [toModel_ofRat]
      unfold $literal
      split
      · rename_i h
        obtain ⟨hm, he⟩ := h
        obtain ⟨hpower, hsign⟩ := $powers ⟨e, by omega⟩
        have hcast : m.toUInt64.toNat = m := by
          simp only [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : m < 2 ^ 64)]
        have hmantissa := $unsigned m.toUInt64
        rw [hcast] at hmantissa
        have hbound : (m : ℝ) ≤ 2 ^ (($format).fracWidth + 1) :=
          (show (m : ℝ) ≤ 2 ^ $bound by exact_mod_cast hm.le).trans
            (pow_le_pow_right₀ (by norm_num) (by decide))
        have hrange : (m : ℝ) ≤ Model.toReal (Model.posMaxFinite $format) :=
          hbound.trans (Model.two_pow_le_toReal_posMaxFinite $format (by decide))
        have hfinite : ∀ x : $carrier, ∀ q : ℚ,
            Model.toRat? (toModel ($conversion x : $target)) = some q → x.isFinite = true :=
          fun x q hx => (Model.isFinite_toModel (fmt := $format) (by decide)
            ($word x.toModel)).trans (Model.isFinite_of_toRat?_eq_some hx)
        have hshort := Model.natCast_mul_div_pow_ten (fmt := $format) (by decide) hbound hrange
          hpower hsign s
        rw [← hmantissa] at hshort
        have hleft := hfinite _ _ (hmantissa ▸ Model.toRat?_ofRat_natCast (fmt := $format)
          (by decide) m hbound hrange)
        have hright := hfinite _ _ hpower
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte] at hshort ⊢
          rw [$mul:ident _ _ hleft hright]
          exact hshort
        · simp only [↓reduceIte] at hshort ⊢
          rw [$div:ident _ _ hleft hright]
          exact hshort
      · rw [$read:ident]
        change $word ($pack m (if s then Int.negOfNat e else Int.ofNat e)) = _
        rw [$pack:ident, $packed:ident]
        exact (Model.ofModel_ofScientific (fmt := $format) (by decide) (by decide) m _).trans
          (congrArg (Model.ofRat $format) (Model.decimal_eq_ofScientific m s e)))
  return ⟨Lean.mkNullNode ((unsignedLaws.map (·.raw)).push scientific.raw)⟩

native_literal Float32 ofFloat32 Binary32 FloatFormat.binary32 ofFloat32Model 23 11
native_literal Float ofFloat Binary64 FloatFormat.binary64 ofFloatModel 53 23

end FloatLib.Floats.ExecFloat.Binary
