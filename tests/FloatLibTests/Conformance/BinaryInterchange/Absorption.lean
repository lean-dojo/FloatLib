/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Absorption
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Constants
public import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog

/-!
# Absorption next to a power of two

`2 ^ 24` in binary32 has the ulp `2` above it and the spacing `1` below it. The first section
checks in the kernel what the sum of `2 ^ 24` and a small addend rounds to: `-3 / 4` is below
half an ulp in magnitude and is not absorbed, which is the counterexample to "anything under
half an ulp is absorbed". The second section applies the theorems of `Analysis.Absorption`, at
`2 ^ 24` and at the words `1` and `2 ^ -149`.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.Absorption

open FloatLib.Floats.Formats.BinaryInterchange

/-- A binary32 word. -/
private abbrev b32 (bits : Nat) : Model .binary32 := Model.ofNatBits bits

/-- `2 ^ 24` in binary32. -/
private abbrev big : Model .binary32 := b32 0x4b800000

/-! ## Words around `2 ^ 24` -/

-- Not absorbed, although `3 / 4` is less than half the ulp `2`: the grid below `2 ^ 24` has
-- spacing `1`, and `2 ^ 24 - 3 / 4` is nearer to `2 ^ 24 - 1`.
example : (Model.add big (b32 0xbf400000)).toNatBits = 0x4b7fffff := by decide +kernel

-- Absorbed: `-1 / 4` is within a quarter of an ulp below, and `3 / 4` within half an ulp above.
example : Model.add big (b32 0xbe800000) = big := by decide +kernel
example : Model.add big (b32 0x3f400000) = big := by decide +kernel

-- The two ties, `-1 / 2` and `1`, go to `2 ^ 24`, whose significand is even.
example : Model.add big (b32 0xbf000000) = big := by decide +kernel
example : Model.add big (b32 0x3f800000) = big := by decide +kernel

-- With ties away from zero the upper tie leaves `2 ^ 24`, and `3 / 2` leaves it in both.
example : (Model.add big (b32 0x3f800000) (mode := .nearestAway)).toNatBits = 0x4b800001 := by
  decide +kernel
example : (Model.add big (b32 0x3fc00000)).toNatBits = 0x4b800001 := by decide +kernel

/-! ## The theorems -/

/-- The ulp of `2 ^ 24` in binary32 is `2`. -/
private theorem ulpAt_big : Model.ulpAt .binary32 (Model.bpow 24) = 2 := by
  rw [Model.ulpAt_bpow, show max ((24 : ℤ) - (FloatFormat.binary32.fracWidth : ℤ))
    FloatFormat.binary32.minSubnormalExponent = 1 by decide, Model.bpow_one]

/-- `2 ^ 24 - 1 / 5` rounds to `2 ^ 24`: a quarter of the ulp `2` is `1 / 2`. -/
example : Model.roundAt .binary32 (Model.bpow 24 + -1 / 5) = Model.bpow 24 :=
  Model.roundAt_bpow_add_eq .binary32 (by decide) (by rw [ulpAt_big]; norm_num)
    (by rw [ulpAt_big]; norm_num) (.inl rfl)

/-- `2 ^ 24 + 9 / 10` rounds to `2 ^ 24` with either tie rule: half the ulp is `1`. -/
example (mode : Model.IEEERoundingMode) (hmode : mode = .nearest ∨ mode = .nearestAway) :
    Model.roundAt .binary32 (Model.bpow 24 + 9 / 10) mode = Model.bpow 24 :=
  Model.roundAt_bpow_add_eq .binary32 (by decide) (by rw [ulpAt_big]; norm_num)
    (by rw [ulpAt_big]; norm_num) hmode

/-- With ties to even both ends are absorbed: `2 ^ 24 - 1 / 2` and `2 ^ 24 + 1` round to
`2 ^ 24`, as the two word sums above do. -/
example : Model.roundAt .binary32 (Model.bpow 24 + -1 / 2) = Model.bpow 24 ∧
    Model.roundAt .binary32 (Model.bpow 24 + 1) = Model.bpow 24 :=
  ⟨Model.roundAt_bpow_add_eq_of_le .binary32 (by decide) (by rw [ulpAt_big]; norm_num)
      (by rw [ulpAt_big]; norm_num),
    Model.roundAt_bpow_add_eq_of_le .binary32 (by decide) (by rw [ulpAt_big]; norm_num)
      (by rw [ulpAt_big]; norm_num)⟩

/-- Toward negative infinity a power of two absorbs every addend in `[0, ulp)`, in any format. -/
example (fmt : FloatFormat) {k : ℤ} (hk : fmt.minSubnormalExponent ≤ k) {b : ℝ} (hlower : 0 ≤ b)
    (hupper : b < Model.ulpAt fmt (Model.bpow k)) :
    Model.roundAt fmt (Model.bpow k + b) .down = Model.bpow k :=
  Model.roundAt_add_down_eq fmt (Model.genericFormat_bpow fmt hk) hlower (by
    rw [Model.succ_eq_add_ulpAt fmt (Model.bpow_nonneg k)]
    linarith)

/-- Toward positive infinity it absorbs the addends in `(-ulp / 2, 0]`, above the smallest
normal value. -/
example (fmt : FloatFormat) {k : ℤ} (hk : fmt.minNormalExponent < k) {b : ℝ}
    (hlower : -Model.halfUlpAt fmt (Model.bpow k) < b) (hupper : b ≤ 0) :
    Model.roundAt fmt (Model.bpow k + b) .up = Model.bpow k :=
  Model.roundAt_add_up_eq fmt
    (Model.genericFormat_bpow fmt (by
      simp only [FloatFormat.minSubnormalExponent, Int.ofNat_eq_natCast]
      omega))
    (by linarith [Model.bpow_sub_pred_eq_halfUlpAt fmt hk]) hupper

/-- The largest finite binary32 value. -/
private theorem toReal_posMaxFinite_binary32 :
    Model.toReal (Model.posMaxFinite .binary32) = (16777215 : ℝ) * 2 ^ (104 : ℤ) :=
  mod_cast Model.toReal_posMaxFinite_of_eq .binary32 (significand := 16777215) (exponent := 104)
    (by decide +kernel) (by decide)

/-- `1 + 2 ^ -149` is the word `1`, in binary32: the least subnormal is absorbed. -/
example : Model.add (Model.posOne .binary32) (Model.posMinSubnormal .binary32) =
    Model.posOne .binary32 := by
  have hulp : Model.ulpAt .binary32 (Model.bpow 0) = Model.bpow (-23) := by
    rw [Model.ulpAt_bpow, show max ((0 : ℤ) - (FloatFormat.binary32.fracWidth : ℤ))
      FloatFormat.binary32.minSubnormalExponent = -23 by decide]
  have hsmall : Model.bpow FloatFormat.binary32.minSubnormalExponent = (2 : ℝ) ^ (-149 : ℤ) := by
    rw [show FloatFormat.binary32.minSubnormalExponent = -149 by decide]
    simp [Model.bpow, FloatLib.Floats.Formats.Flocq.bpow, FloatLib.Numerics.binaryRadix,
      FloatLib.Numerics.Radix.toReal]
  have hgap : Model.bpow (-23) = (2 : ℝ) ^ (-23 : ℤ) := by
    simp [Model.bpow, FloatLib.Floats.Formats.Flocq.bpow, FloatLib.Numerics.binaryRadix,
      FloatLib.Numerics.Radix.toReal]
  have hbelow := Model.bpow_sub_pred_eq_halfUlpAt .binary32 (k := 0) (by decide)
  have habove := Model.succ_eq_add_ulpAt .binary32 (Model.bpow_nonneg 0)
  rw [Model.halfUlpAt, hulp, hgap, Model.bpow_zero] at hbelow
  rw [hulp, hgap, Model.bpow_zero] at habove
  refine Model.add_eq_left_of_between (by decide) (Model.isFinite_posOne _)
    (Model.isFinite_posMinSubnormal _) (by simp) ?_ ?_ ?_ (.inl rfl)
  · rw [Model.toReal_posOne, Model.toReal_posMinSubnormal, hsmall, toReal_posMaxFinite_binary32]
    norm_num
  · rw [Model.toReal_posOne, Model.toReal_posMinSubnormal, hsmall]
    have : (0 : ℝ) < 2 ^ (-149 : ℤ) := by positivity
    have : (0 : ℝ) < 2 ^ (-23 : ℤ) := by positivity
    linarith
  · rw [Model.toReal_posOne, Model.toReal_posMinSubnormal, hsmall, habove]
    norm_num

end FloatLibTests.Conformance.BinaryInterchange.Absorption
