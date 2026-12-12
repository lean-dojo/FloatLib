/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Dyadic.Core.Runtime
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Signed

/-!
# Core directed rounding of exact dyadics

These are the core lemmas of directed dyadic rounding. Floor and ceiling normalization bounds
characterize the executable underflow, subnormal, normal and overflow branches, including the
one-bit carry that upward rounding can produce. Other lemmas connect exponent alignment to real
rounding before field packing.

Every result is uniform in `FloatFormat`.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Floats

section

/-! ## Leading-bit normalization -/

/-- Downward leading-bit normalization never exceeds upward normalization. -/
theorem roundMantissaToLeadingBitDown_le_up (mantissa leadingBit : Nat) :
    roundMantissaToLeadingBitDown mantissa leadingBit ≤
      roundMantissaToLeadingBitUp mantissa leadingBit := by
  by_cases hle : leadingBit ≤ mantissa.log2
  · simp only [roundMantissaToLeadingBitDown, roundMantissaToLeadingBitUp,
      ite_eq_left hle]
    exact Numerics.shiftRight_le_shiftRightCeil _ _
  · simp [roundMantissaToLeadingBitDown, roundMantissaToLeadingBitUp, hle]

/-- A nonzero mantissa normalized downward to leading position `p` is at least `2^p`. -/
theorem pow2_le_roundMantissaToLeadingBitDown
    (mantissa leadingBit : Nat) (hm : mantissa ≠ 0) :
    pow2 leadingBit ≤ roundMantissaToLeadingBitDown mantissa leadingBit := by
  unfold roundMantissaToLeadingBitDown
  split <;> rename_i hle
  · have hdiv :
        2 ^ leadingBit ≤ mantissa / 2 ^ (mantissa.log2 - leadingBit) := by
      rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))]
      rw [show 2 ^ leadingBit * 2 ^ (mantissa.log2 - leadingBit) =
          2 ^ mantissa.log2 by
        rw [Nat.mul_comm, Nat.pow_sub_mul_pow 2 hle]]
      exact Nat.log2_self_le hm
    simpa [pow2_eq_two_pow, Nat.shiftRight_eq_div_pow] using hdiv
  · have hlogLe : 2 ^ mantissa.log2 ≤ mantissa := Nat.log2_self_le hm
    have hmul := Nat.mul_le_mul_right (2 ^ (leadingBit - mantissa.log2)) hlogLe
    rw [show 2 ^ mantissa.log2 * 2 ^ (leadingBit - mantissa.log2) =
        2 ^ leadingBit by
      rw [Nat.mul_comm, Nat.pow_sub_mul_pow 2 (Nat.le_of_not_ge hle)]] at hmul
    simpa [pow2_eq_two_pow, Nat.shiftLeft_eq] using hmul

/-- Downward leading-bit normalization stays strictly below `2^(p+1)`. -/
theorem roundMantissaToLeadingBitDown_lt_pow2_succ
    (mantissa leadingBit : Nat) :
    roundMantissaToLeadingBitDown mantissa leadingBit < pow2 (leadingBit + 1) := by
  by_cases hm : mantissa = 0
  · simp [roundMantissaToLeadingBitDown, hm, pow2_pos]
  · unfold roundMantissaToLeadingBitDown
    split <;> rename_i hle
    · have hdiv :
          mantissa / 2 ^ (mantissa.log2 - leadingBit) < 2 ^ (leadingBit + 1) := by
        have hexponent :
            leadingBit + 1 + (mantissa.log2 - leadingBit) =
              mantissa.log2 + 1 := by
          omega
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
        rw [show 2 ^ (leadingBit + 1) * 2 ^ (mantissa.log2 - leadingBit) =
            2 ^ (mantissa.log2 + 1) by
          rw [← Nat.pow_add, hexponent]]
        simpa [pow2_eq_two_pow] using lt_pow2_log2_add_one mantissa
      simpa [pow2_eq_two_pow, Nat.shiftRight_eq_div_pow] using hdiv
    · have hlt : mantissa < 2 ^ (mantissa.log2 + 1) := by
        simpa [pow2_eq_two_pow] using lt_pow2_log2_add_one mantissa
      have hpowPos : 0 < 2 ^ (leadingBit - mantissa.log2) := Nat.pow_pos (by decide)
      have hmul := Nat.mul_lt_mul_of_pos_right hlt hpowPos
      have hexponent :
          mantissa.log2 + 1 + (leadingBit - mantissa.log2) =
            leadingBit + 1 := by
        omega
      rw [show 2 ^ (mantissa.log2 + 1) * 2 ^ (leadingBit - mantissa.log2) =
          2 ^ (leadingBit + 1) by
        rw [← Nat.pow_add, hexponent]] at hmul
      simpa [pow2_eq_two_pow, Nat.shiftLeft_eq] using hmul

/-- A nonzero mantissa normalized upward to leading position `p` is at least `2^p`. -/
theorem pow2_le_roundMantissaToLeadingBitUp
    (mantissa leadingBit : Nat) (hm : mantissa ≠ 0) :
    pow2 leadingBit ≤ roundMantissaToLeadingBitUp mantissa leadingBit :=
  (pow2_le_roundMantissaToLeadingBitDown mantissa leadingBit hm).trans
    (roundMantissaToLeadingBitDown_le_up mantissa leadingBit)

/-- Upward leading-bit normalization can produce only the one-bit carry `2^(p+1)`. -/
theorem roundMantissaToLeadingBitUp_le_pow2_succ
    (mantissa leadingBit : Nat) :
    roundMantissaToLeadingBitUp mantissa leadingBit ≤ pow2 (leadingBit + 1) := by
  by_cases hle : leadingBit ≤ mantissa.log2
  · have hfloor :=
      roundMantissaToLeadingBitDown_lt_pow2_succ mantissa leadingBit
    have hceil :=
      Numerics.shiftRightCeil_le_shiftRight_add_one mantissa
        (mantissa.log2 - leadingBit)
    simp only [roundMantissaToLeadingBitDown, roundMantissaToLeadingBitUp, hle,
      ite_true] at hfloor ⊢
    exact hceil.trans (Nat.succ_le_iff.mpr hfloor)
  · have hfloor :=
      roundMantissaToLeadingBitDown_lt_pow2_succ mantissa leadingBit
    simpa [roundMantissaToLeadingBitDown, roundMantissaToLeadingBitUp, hle] using hfloor.le

/-- Upward leading-bit normalization of a nonzero mantissa is nonzero. -/
theorem roundMantissaToLeadingBitUp_ne_zero
    (mantissa leadingBit : Nat) (hm : mantissa ≠ 0) :
    roundMantissaToLeadingBitUp mantissa leadingBit ≠ 0 := by
  have hlower := pow2_le_roundMantissaToLeadingBitUp mantissa leadingBit hm
  exact Nat.ne_of_gt ((pow2_pos leadingBit).trans_le hlower)

/-! ## Exponent alignment -/

/--
At the exponent that puts the leading bit at `leadingBit ≤ log2 mantissa`, alignment shifts right
by `log2 mantissa - leadingBit`.
-/
private theorem toNat_leadingExponent_sub_exponent {mantissa leadingBit : Nat} (exponent : Int)
    (hle : leadingBit ≤ mantissa.log2) :
    (((mantissa.log2 : Int) + exponent - (leadingBit : Int)) - exponent).toNat =
      mantissa.log2 - leadingBit := by
  omega

/--
At the exponent that puts the leading bit at `leadingBit > log2 mantissa`, alignment shifts left
by `leadingBit - log2 mantissa`.
-/
private theorem toNat_exponent_sub_leadingExponent {mantissa leadingBit : Nat} (exponent : Int)
    (hlt : ¬leadingBit ≤ mantissa.log2) :
    (exponent - ((mantissa.log2 : Int) + exponent - (leadingBit : Int))).toNat =
      leadingBit - mantissa.log2 := by
  omega

/-- Rounding down at the exponent that puts the leading bit at `leadingBit` normalizes downward. -/
theorem roundMantissaAtExponentDown_eq_roundMantissaToLeadingBitDown
    (mantissa leadingBit : Nat) (exponent : Int) :
    roundMantissaAtExponentDown mantissa exponent
        ((mantissa.log2 : Int) + exponent - (leadingBit : Int)) =
      roundMantissaToLeadingBitDown mantissa leadingBit := by
  by_cases hle : leadingBit ≤ mantissa.log2
  · simp [roundMantissaAtExponentDown, roundMantissaToLeadingBitDown, hle,
      show exponent ≤ (mantissa.log2 : Int) + exponent - (leadingBit : Int) by omega,
      toNat_leadingExponent_sub_exponent exponent hle]
  · simp [roundMantissaAtExponentDown, roundMantissaToLeadingBitDown, hle,
      show ¬exponent ≤ (mantissa.log2 : Int) + exponent - (leadingBit : Int) by omega,
      toNat_exponent_sub_leadingExponent exponent hle]

/-- Rounding up at the exponent that puts the leading bit at `leadingBit` normalizes upward. -/
theorem roundMantissaAtExponentUp_eq_roundMantissaToLeadingBitUp
    (mantissa leadingBit : Nat) (exponent : Int) :
    roundMantissaAtExponentUp mantissa exponent
        ((mantissa.log2 : Int) + exponent - (leadingBit : Int)) =
      roundMantissaToLeadingBitUp mantissa leadingBit := by
  by_cases hle : leadingBit ≤ mantissa.log2
  · simp [roundMantissaAtExponentUp, roundMantissaToLeadingBitUp, hle,
      show exponent ≤ (mantissa.log2 : Int) + exponent - (leadingBit : Int) by omega,
      toNat_leadingExponent_sub_exponent exponent hle]
  · simp [roundMantissaAtExponentUp, roundMantissaToLeadingBitUp, hle,
      show ¬exponent ≤ (mantissa.log2 : Int) + exponent - (leadingBit : Int) by omega,
      toNat_exponent_sub_leadingExponent exponent hle]

/-! ## Executable exponent alignment -/

/--
Exponent alignment with right shift `shiftRight`, which fixes its argument at shift zero, takes
the branch form of the executable rounders: a nonnegative `exponent - targetExponent` shifts left
by it, and a negative one `-(shift + 1)` shifts right by `shift + 1`.
-/
private theorem alignment_eq_match (shiftRight : Nat → Nat → Nat)
    (hzero : ∀ mantissa, shiftRight mantissa 0 = mantissa)
    (mantissa : Nat) (exponent targetExponent : Int) :
    (if exponent ≤ targetExponent then
        shiftRight mantissa (targetExponent - exponent).toNat
      else
        Nat.shiftLeft mantissa (exponent - targetExponent).toNat) =
      match exponent - targetExponent with
      | .ofNat shift => Nat.shiftLeft mantissa shift
      | .negSucc shift => shiftRight mantissa (shift + 1) := by
  cases hdiff : exponent - targetExponent with
  | ofNat shift =>
      cases shift with
      | zero =>
          have heq : exponent = targetExponent := by
            norm_num at hdiff
            omega
          simp [heq, hzero]
      | succ shift =>
          have hnot : ¬exponent ≤ targetExponent := by
            norm_num at hdiff
            omega
          simp [hnot]
  | negSucc shift =>
      have hle : exponent ≤ targetExponent := by
        omega
      have htoNat : (targetExponent - exponent).toNat = shift + 1 := by
        have hneg : targetExponent - exponent = Int.ofNat (shift + 1) := by
          norm_num at hdiff ⊢
          omega
        rw [hneg]
        rfl
      simp [hle, htoNat]

/-- The branch form used by the executable downward rounder is floor exponent alignment. -/
theorem roundMantissaAtExponentDown_eq_match
    (mantissa : Nat) (exponent targetExponent : Int) :
    roundMantissaAtExponentDown mantissa exponent targetExponent =
      match exponent - targetExponent with
      | .ofNat shift => Nat.shiftLeft mantissa shift
      | .negSucc shift => Nat.shiftRight mantissa (shift + 1) :=
  alignment_eq_match Nat.shiftRight (fun _ => rfl) mantissa exponent targetExponent

/-- The branch form used by the executable upward rounder is ceiling exponent alignment. -/
theorem roundMantissaAtExponentUp_eq_match
    (mantissa : Nat) (exponent targetExponent : Int) :
    roundMantissaAtExponentUp mantissa exponent targetExponent =
      match exponent - targetExponent with
      | .ofNat shift => Nat.shiftLeft mantissa shift
      | .negSucc shift => Numerics.shiftRightCeil mantissa (shift + 1) :=
  alignment_eq_match Numerics.shiftRightCeil (fun _ => by simp [Numerics.shiftRightCeil])
    mantissa exponent targetExponent

/-! ## Exact rounded-real alignment -/

/-- On an IEEE grid, `up = true` rounds a nonnegative dyadic by ceiling alignment of its
natural mantissa; `up = false` uses floor alignment at the same target exponent. -/
theorem roundAt_directed_pos_eq (fmt : FloatFormat) (mantissa : Nat) (exponent : Int) (up : Bool)
    (hfmt : fmt.isIEEE = true) :
    roundAt fmt ((mantissa : ℝ) * bpow exponent) (if up then .up else .down) =
      let target := dyadicTargetExponent fmt mantissa exponent
      let align := if up then roundMantissaAtExponentUp else roundMantissaAtExponentDown
      (align mantissa exponent target : ℝ) * bpow target := by
  have h := roundAt_directed_dyadic_eq fmt ⟨false, mantissa, exponent⟩ up hfmt
  cases up <;> simpa [Numerics.Dyadic.toReal, roundSignedMantissaAtExponentDown,
    roundSignedMantissaAtExponentUp, bpow, Flocq.bpow, Numerics.binaryRadix,
    Numerics.Radix.toReal] using h

/-- On an IEEE grid, downward rounding of a nonnegative dyadic floors its mantissa at the
target exponent. -/
theorem roundAt_down_pos_eq
    (fmt : FloatFormat) (mantissa : Nat) (exponent : Int)
    (hfmt : fmt.isIEEE = true) :
    let target :=
      (FloatFormat.toModel fmt).targetExponent
        (Float.Model.totalExponent mantissa exponent)
    roundAt fmt ((mantissa : ℝ) * bpow exponent) .down =
      (roundMantissaAtExponentDown mantissa exponent target : ℝ) *
        bpow target :=
  roundAt_directed_pos_eq fmt mantissa exponent false hfmt

/-- On an IEEE grid, upward rounding of a nonnegative dyadic takes the ceiling of its mantissa
at the target exponent. -/
theorem roundAt_up_pos_eq
    (fmt : FloatFormat) (mantissa : Nat) (exponent : Int)
    (hfmt : fmt.isIEEE = true) :
    let target :=
      (FloatFormat.toModel fmt).targetExponent
        (Float.Model.totalExponent mantissa exponent)
    roundAt fmt ((mantissa : ℝ) * bpow exponent) .up =
      (roundMantissaAtExponentUp mantissa exponent target : ℝ) *
        bpow target :=
  roundAt_directed_pos_eq fmt mantissa exponent true hfmt

/-- A mantissa whose leading bit lies below `bits + shift` keeps fewer than `bits` bits after a
right shift by `shift`. -/
private theorem shiftRight_lt_two_pow_of_log2_lt {mantissa bits shift : Nat}
    (h : mantissa.log2 < bits + shift) :
    mantissa >>> shift < 2 ^ bits := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos shift), ← Nat.pow_add]
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) h)

/-- Below the subnormal grid, downward alignment has zero mantissa. -/
theorem roundMantissaAtExponentDown_eq_zero_of_lt_minSubnormal
    (fmt : FloatFormat) (mantissa : Nat) (exponent : Int)
    (hunderflow :
      (mantissa.log2 : Int) + exponent < fmt.minSubnormalExponent) :
    roundMantissaAtExponentDown mantissa exponent
        (fmt.minSubnormalExponent) = 0 := by
  have hexponentLe : exponent ≤ fmt.minSubnormalExponent := by
    omega
  let shift := (fmt.minSubnormalExponent - exponent).toNat
  have hshiftInt :
      (shift : Int) = fmt.minSubnormalExponent - exponent :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hexponentLe)
  have hlog : mantissa.log2 < 0 + shift := by
    have : (mantissa.log2 : Int) < shift := by
      rw [hshiftInt]
      omega
    omega
  have hshift := shiftRight_lt_two_pow_of_log2_lt hlog
  simp only [pow_zero, Nat.lt_one_iff] at hshift
  simp [roundMantissaAtExponentDown, hexponentLe, shift, hshift]

/-- Below the subnormal grid, upward alignment has the minimum positive mantissa. -/
theorem roundMantissaAtExponentUp_eq_one_of_lt_minSubnormal
    (fmt : FloatFormat) (mantissa : Nat) (exponent : Int)
    (hm : mantissa ≠ 0)
    (hunderflow :
      (mantissa.log2 : Int) + exponent < fmt.minSubnormalExponent) :
    roundMantissaAtExponentUp mantissa exponent
        (fmt.minSubnormalExponent) = 1 := by
  have hdown :
      roundMantissaAtExponentDown mantissa exponent
          (fmt.minSubnormalExponent) = 0 :=
    roundMantissaAtExponentDown_eq_zero_of_lt_minSubnormal
      fmt mantissa exponent hunderflow
  have hupLe :=
    roundMantissaAtExponentUp_le_down_add_one mantissa exponent
      (fmt.minSubnormalExponent)
  have hupNe :=
    roundMantissaAtExponentUp_ne_zero mantissa exponent
      (fmt.minSubnormalExponent) hm
  rw [hdown] at hupLe
  omega

/-!
## Positive executable branches

`roundDyadicPosDown` and `roundDyadicPosUp` pick a branch from the leading exponent
`Nat.log2 mantissa + exponent` alone. These lemmas describe those branches without assuming
`mantissa ≠ 0`. For a zero mantissa, where `Nat.log2 0 = 0`, an equation names the branch the
function takes and says nothing about rounding zero. The signed rounders `roundDyadicDown` and
`roundDyadicUp` return a zero for a zero significand before they ever reach these helpers.
-/

/-- Downward positive rounding saturates at the largest finite value on overflow. -/
theorem roundDyadicPosDown_eq_posMaxFinite_of_overflow
    (fmt : FloatFormat) (mantissa : Nat) (exponent : Int)
    (hoverflow :
      fmt.maxNormalExponent <
        (mantissa.log2 : Int) + exponent) :
    roundDyadicPosDown fmt mantissa exponent = posMaxFinite fmt := by
  have hoverflow' :
      fmt.maxNormalExponent <
        Int.ofNat mantissa.log2 + exponent := by
    simpa only [Int.ofNat_eq_natCast] using hoverflow
  unfold roundDyadicPosDown roundDyadicMagnitudeDown
  rw [ite_eq_left hoverflow']
  rfl

/-- Upward positive rounding returns the format's positive overflow value. -/
theorem roundDyadicPosUp_eq_nativeOverflow_of_overflow
    (fmt : FloatFormat) (mantissa : Nat) (exponent : Int)
    (hoverflow :
      fmt.maxNormalExponent <
        (mantissa.log2 : Int) + exponent) :
    roundDyadicPosUp fmt mantissa exponent = nativeOverflow fmt false := by
  have hoverflow' :
      fmt.maxNormalExponent <
        Int.ofNat mantissa.log2 + exponent := by
    simpa only [Int.ofNat_eq_natCast] using hoverflow
  unfold roundDyadicPosUp roundDyadicMagnitudeUp
  rw [ite_eq_left hoverflow']

/--
A leading exponent below the normal range is within the overflow bound, in the `Int.ofNat` form
that the executable rounders test.
-/
private theorem ofNat_log2_add_le_maxNormalExponent {fmt : FloatFormat} {mantissa : Nat}
    {exponent : Int} (h : (mantissa.log2 : Int) + exponent < fmt.minNormalExponent) :
    Int.ofNat mantissa.log2 + exponent ≤ fmt.maxNormalExponent := by
  simpa only [Int.ofNat_eq_natCast] using h.le.trans (minNormalExponent_le_maxNormalExponent fmt)

/-- Downward positive rounding below the subnormal grid is format zero. -/
theorem roundDyadicPosDown_eq_zero_of_underflow
    (fmt : FloatFormat) (mantissa : Nat) (exponent : Int)
    (hunderflow :
      (mantissa.log2 : Int) + exponent < fmt.minSubnormalExponent) :
    roundDyadicPosDown fmt mantissa exponent = zero fmt false := by
  have hmax' := ofNat_log2_add_le_maxNormalExponent
    (hunderflow.trans (minSubnormalExponent_lt_minNormalExponent fmt))
  have hunderflow' :
      Int.ofNat mantissa.log2 + exponent <
        fmt.minSubnormalExponent := by
    simpa only [Int.ofNat_eq_natCast] using hunderflow
  unfold roundDyadicPosDown roundDyadicMagnitudeDown
  rw [ite_eq_right (not_lt_of_ge hmax'), ite_eq_left hunderflow']

/-- Upward positive rounding below the subnormal grid is the smallest positive subnormal. -/
theorem roundDyadicPosUp_eq_posMinSubnormal_of_underflow
    (fmt : FloatFormat) (mantissa : Nat) (exponent : Int)
    (hunderflow :
      (mantissa.log2 : Int) + exponent < fmt.minSubnormalExponent) :
    roundDyadicPosUp fmt mantissa exponent = posMinSubnormal fmt := by
  have hmax' := ofNat_log2_add_le_maxNormalExponent
    (hunderflow.trans (minSubnormalExponent_lt_minNormalExponent fmt))
  have hunderflow' :
      Int.ofNat mantissa.log2 + exponent <
        fmt.minSubnormalExponent := by
    simpa only [Int.ofNat_eq_natCast] using hunderflow
  unfold roundDyadicPosUp roundDyadicMagnitudeUp
  rw [ite_eq_right (not_lt_of_ge hmax'), ite_eq_left hunderflow']
  exact (posMinSubnormal_eq_ofFields fmt).symm

/-- The executable downward subnormal branch is floor alignment to the minimum grid. -/
theorem roundDyadicPosDown_eq_subnormal
    (fmt : FloatFormat) (mantissa : Nat) (exponent : Int)
    (hlow :
      fmt.minSubnormalExponent ≤ (mantissa.log2 : Int) + exponent)
    (hhigh :
      (mantissa.log2 : Int) + exponent <
        fmt.minNormalExponent) :
    roundDyadicPosDown fmt mantissa exponent =
      let rounded :=
        roundMantissaAtExponentDown mantissa exponent
          (fmt.minSubnormalExponent)
      if rounded = 0 then zero fmt false else ofFields fmt false 0 rounded := by
  have hmax' := ofNat_log2_add_le_maxNormalExponent hhigh
  have hlow' :
      fmt.minSubnormalExponent ≤
        Int.ofNat mantissa.log2 + exponent := by
    simpa only [Int.ofNat_eq_natCast] using hlow
  have hhigh' :
      Int.ofNat mantissa.log2 + exponent <
        fmt.minNormalExponent := by
    simpa only [Int.ofNat_eq_natCast] using hhigh
  unfold roundDyadicPosDown roundDyadicMagnitudeDown
  rw [ite_eq_right (not_lt_of_ge hmax'), ite_eq_right (not_lt_of_ge hlow'),
    ite_eq_left hhigh']
  rw [roundMantissaAtExponentDown_eq_match]
  simp only [beq_iff_eq]
  rfl

/-- The executable upward subnormal branch is ceiling alignment to the minimum grid. -/
theorem roundDyadicPosUp_eq_subnormal
    (fmt : FloatFormat) (mantissa : Nat) (exponent : Int)
    (hlow :
      fmt.minSubnormalExponent ≤ (mantissa.log2 : Int) + exponent)
    (hhigh :
      (mantissa.log2 : Int) + exponent <
        fmt.minNormalExponent) :
    roundDyadicPosUp fmt mantissa exponent =
      let rounded :=
        roundMantissaAtExponentUp mantissa exponent
          (fmt.minSubnormalExponent)
      if rounded = 0 then
        posMinSubnormal fmt
      else if pow2 fmt.fracWidth ≤ rounded then
        ofFields fmt false 1 0
      else
        ofFields fmt false 0 rounded := by
  have hmax' := ofNat_log2_add_le_maxNormalExponent hhigh
  have hlow' :
      fmt.minSubnormalExponent ≤
        Int.ofNat mantissa.log2 + exponent := by
    simpa only [Int.ofNat_eq_natCast] using hlow
  have hhigh' :
      Int.ofNat mantissa.log2 + exponent <
        fmt.minNormalExponent := by
    simpa only [Int.ofNat_eq_natCast] using hhigh
  unfold roundDyadicPosUp roundDyadicMagnitudeUp
  rw [ite_eq_right (not_lt_of_ge hmax'), ite_eq_right (not_lt_of_ge hlow'),
    ite_eq_left hhigh']
  rw [roundMantissaAtExponentUp_eq_match]
  simp only [packRoundedSubnormal, beq_iff_eq]
  rw [posMinSubnormal_eq_ofFields]
  rfl

/-- The downward normal branch packs the mantissa or saturates if the fields exceed the range. -/
theorem roundDyadicPosDown_eq_normal
    (fmt : FloatFormat) (mantissa : Nat) (exponent : Int)
    (hnormal :
      fmt.minNormalExponent ≤
        (mantissa.log2 : Int) + exponent)
    (hmax :
      (mantissa.log2 : Int) + exponent ≤
        fmt.maxNormalExponent) :
    roundDyadicPosDown fmt mantissa exponent =
      let totalExponent := (mantissa.log2 : Int) + exponent
      let rounded :=
        roundMantissaToLeadingBitDown mantissa fmt.fracWidth
      let encodedExponent :=
        Int.toNat (totalExponent + Int.ofNat fmt.exponentBias)
      let fraction := rounded - pow2 fmt.fracWidth
      if encodedExponent > fmt.maxFiniteExpField ||
          (encodedExponent == fmt.maxFiniteExpField &&
            fraction > fmt.maxFiniteFracField) then
        posMaxFinite fmt
      else
        ofFields fmt false encodedExponent fraction := by
  have hnormal' :
      fmt.minNormalExponent ≤
        Int.ofNat mantissa.log2 + exponent := by
    simpa only [Int.ofNat_eq_natCast] using hnormal
  have hmax' :
      Int.ofNat mantissa.log2 + exponent ≤
        fmt.maxNormalExponent := by
    simpa only [Int.ofNat_eq_natCast] using hmax
  unfold roundDyadicPosDown roundDyadicMagnitudeDown
  rw [ite_eq_right (not_lt_of_ge hmax'),
    ite_eq_right (not_lt_of_ge
      ((minSubnormalExponent_lt_minNormalExponent fmt).le.trans hnormal')),
    ite_eq_right (not_lt_of_ge hnormal')]
  rfl

/--
In the normal range, upward positive rounding packs the upward leading-bit normalization with
`packRoundedNormal`, whose overflow result is the format's positive overflow value.
-/
private theorem roundDyadicPosUp_eq_packRoundedNormal
    (fmt : FloatFormat) (mantissa : Nat) (exponent : Int)
    (hnormal : fmt.minNormalExponent ≤ (mantissa.log2 : Int) + exponent)
    (hmax : (mantissa.log2 : Int) + exponent ≤ fmt.maxNormalExponent) :
    roundDyadicPosUp fmt mantissa exponent =
      packRoundedNormal fmt false (nativeOverflow fmt false) (Int.ofNat mantissa.log2 + exponent)
        (roundMantissaToLeadingBitUp mantissa fmt.fracWidth) := by
  have hnormal' :
      fmt.minNormalExponent ≤
        Int.ofNat mantissa.log2 + exponent := by
    simpa only [Int.ofNat_eq_natCast] using hnormal
  have hmax' :
      Int.ofNat mantissa.log2 + exponent ≤
        fmt.maxNormalExponent := by
    simpa only [Int.ofNat_eq_natCast] using hmax
  unfold roundDyadicPosUp roundDyadicMagnitudeUp
  rw [ite_eq_right (not_lt_of_ge hmax'),
    ite_eq_right (not_lt_of_ge
      ((minSubnormalExponent_lt_minNormalExponent fmt).le.trans hnormal')),
    ite_eq_right (not_lt_of_ge hnormal')]
  rfl

/-- Without a carry, the upward normal branch packs the mantissa or returns the overflow value. -/
theorem roundDyadicPosUp_eq_normal_of_no_carry
    (fmt : FloatFormat) (mantissa : Nat) (exponent : Int)
    (hnormal :
      fmt.minNormalExponent ≤
        (mantissa.log2 : Int) + exponent)
    (hmax :
      (mantissa.log2 : Int) + exponent ≤
        fmt.maxNormalExponent)
    (hcarry :
      roundMantissaToLeadingBitUp mantissa fmt.fracWidth ≠
        pow2 (fmt.fracWidth + 1)) :
    roundDyadicPosUp fmt mantissa exponent =
      let encodedExponent :=
        Int.toNat
          ((mantissa.log2 : Int) + exponent + Int.ofNat fmt.exponentBias)
      let fraction :=
        roundMantissaToLeadingBitUp mantissa fmt.fracWidth -
          pow2 fmt.fracWidth
      if encodedExponent > fmt.maxFiniteExpField ||
          (encodedExponent == fmt.maxFiniteExpField &&
            fraction > fmt.maxFiniteFracField) then
        nativeOverflow fmt false
      else
        ofFields fmt false encodedExponent fraction := by
  have hmax' :
      Int.ofNat mantissa.log2 + exponent ≤
        fmt.maxNormalExponent := by
    simpa only [Int.ofNat_eq_natCast] using hmax
  rw [roundDyadicPosUp_eq_packRoundedNormal fmt mantissa exponent hnormal hmax]
  simp only [packRoundedNormal, hcarry, beq_iff_eq, ite_false]
  rw [ite_eq_right (not_lt_of_ge hmax')]
  rfl

/-- Upward positive rounding packs the renormalized mantissa after a finite carry. -/
theorem roundDyadicPosUp_eq_normal_of_carry
    (fmt : FloatFormat) (mantissa : Nat) (exponent : Int)
    (hnormal :
      fmt.minNormalExponent ≤
        (mantissa.log2 : Int) + exponent)
    (hcarry :
      roundMantissaToLeadingBitUp mantissa fmt.fracWidth =
        pow2 (fmt.fracWidth + 1))
    (hcarryMax :
      (mantissa.log2 : Int) + exponent + 1 ≤
        fmt.maxNormalExponent) :
    roundDyadicPosUp fmt mantissa exponent =
      ofFields fmt false
        (Int.toNat
          ((mantissa.log2 : Int) + exponent + 1 + Int.ofNat fmt.exponentBias))
        0 := by
  have hnormal' :
      fmt.minNormalExponent ≤
        Int.ofNat mantissa.log2 + exponent := by
    simpa only [Int.ofNat_eq_natCast] using hnormal
  have hcarryMax' :
      Int.ofNat mantissa.log2 + exponent + 1 ≤
        fmt.maxNormalExponent := by
    simpa only [Int.ofNat_eq_natCast] using hcarryMax
  rw [roundDyadicPosUp_eq_packRoundedNormal fmt mantissa exponent hnormal (by omega)]
  simp only [packRoundedNormal, hcarry, beq_iff_eq, ite_true]
  rw [ite_eq_right (not_lt_of_ge hcarryMax')]
  simp only [Nat.sub_self]
  have hencoded :
      Int.toNat
          (Int.ofNat mantissa.log2 + exponent + 1 +
            Int.ofNat fmt.exponentBias) ≤
        fmt.maxFiniteExpField := by
    have hpositive :
        0 <
          Int.ofNat mantissa.log2 + exponent + 1 +
            Int.ofNat fmt.exponentBias := by
      unfold FloatFormat.minNormalExponent at hnormal'
      omega
    have hexact :
        Int.ofNat
            (Int.toNat
              (Int.ofNat mantissa.log2 + exponent + 1 +
                Int.ofNat fmt.exponentBias)) =
          Int.ofNat mantissa.log2 + exponent + 1 +
            Int.ofNat fmt.exponentBias :=
      Int.toNat_of_nonneg hpositive.le
    have hbound :
        Int.ofNat
            (Int.toNat
              (Int.ofNat mantissa.log2 + exponent + 1 +
                Int.ofNat fmt.exponentBias)) ≤
          Int.ofNat fmt.maxFiniteExpField := by
      rw [hexact]
      unfold FloatFormat.maxNormalExponent at hcarryMax'
      omega
    exact Int.ofNat_le.mp hbound
  have hencodedNot :
      ¬Int.toNat
          (Int.ofNat mantissa.log2 + exponent + 1 +
            Int.ofNat fmt.exponentBias) >
        fmt.maxFiniteExpField :=
    not_lt_of_ge hencoded
  have hfractionNot : ¬0 > fmt.maxFiniteFracField := by omega
  simp only [hencodedNot, hfractionNot, decide_false, Bool.and_false,
    Bool.or_false, Bool.false_eq_true, ite_false]
  simp only [Int.ofNat_eq_natCast]

/-- A normalization carry beyond the largest exponent produces the format's overflow value. -/
theorem roundDyadicPosUp_eq_nativeOverflow_of_carry_overflow
    (fmt : FloatFormat) (mantissa : Nat) (exponent : Int)
    (hnormal :
      fmt.minNormalExponent ≤
        (mantissa.log2 : Int) + exponent)
    (hmax :
      (mantissa.log2 : Int) + exponent ≤
        fmt.maxNormalExponent)
    (hcarry :
      roundMantissaToLeadingBitUp mantissa fmt.fracWidth =
        pow2 (fmt.fracWidth + 1))
    (hcarryOverflow :
      fmt.maxNormalExponent <
        (mantissa.log2 : Int) + exponent + 1) :
    roundDyadicPosUp fmt mantissa exponent = nativeOverflow fmt false := by
  have hcarryOverflow' :
      fmt.maxNormalExponent <
        Int.ofNat mantissa.log2 + exponent + 1 := by
    simpa only [Int.ofNat_eq_natCast] using hcarryOverflow
  rw [roundDyadicPosUp_eq_packRoundedNormal fmt mantissa exponent hnormal hmax]
  simp only [packRoundedNormal, hcarry, beq_iff_eq, ite_true]
  rw [ite_eq_left hcarryOverflow']

/-! ## Subnormal-grid bounds -/

/--
Downward rounding below the normal range stays strictly below the smallest normal mantissa.
-/
theorem roundMantissaAtExponentDown_minSubnormal_lt_pow2
    (fmt : FloatFormat) (mantissa : Nat) (exponent : Int)
    (hk : (mantissa.log2 : Int) + exponent <
      fmt.minNormalExponent) :
    roundMantissaAtExponentDown mantissa exponent (fmt.minSubnormalExponent) <
      pow2 fmt.fracWidth := by
  have hscale :
      fmt.minSubnormalExponent + (fmt.fracWidth : Int) =
        fmt.minNormalExponent := by
    simpa only [Int.ofNat_eq_natCast] using minSubnormalExponent_add_fracWidth fmt
  by_cases hle : exponent ≤ fmt.minSubnormalExponent
  · let shift := (fmt.minSubnormalExponent - exponent).toNat
    have hshiftInt :
        (shift : Int) = fmt.minSubnormalExponent - exponent :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hle)
    have hlogNat : mantissa.log2 < fmt.fracWidth + shift := by
      omega
    have hq : mantissa >>> shift < pow2 fmt.fracWidth := by
      rw [pow2_eq_two_pow]
      exact shiftRight_lt_two_pow_of_log2_lt hlogNat
    simpa [roundMantissaAtExponentDown, hle, shift] using hq
  · have hlt : fmt.minSubnormalExponent < exponent := lt_of_not_ge hle
    let shift := (exponent - fmt.minSubnormalExponent).toNat
    have hshiftInt :
        (shift : Int) = exponent - fmt.minSubnormalExponent :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hlt.le)
    have hraw :=
      Nat.shiftLeft_lt (m := shift) (Nat.lt_log2_self (n := mantissa))
    have hexponent : mantissa.log2 + 1 + shift ≤ fmt.fracWidth := by
      omega
    have hpow : 2 ^ (mantissa.log2 + 1 + shift) ≤ 2 ^ fmt.fracWidth :=
      Nat.pow_le_pow_right (by decide) hexponent
    simpa [roundMantissaAtExponentDown, hle, shift, pow2_eq_two_pow] using
      hraw.trans_le hpow

/--
Upward rounding below the normal range reaches at most the smallest normal mantissa.
-/
theorem roundMantissaAtExponentUp_minSubnormal_le_pow2
    (fmt : FloatFormat) (mantissa : Nat) (exponent : Int)
    (hk : (mantissa.log2 : Int) + exponent <
      fmt.minNormalExponent) :
    roundMantissaAtExponentUp mantissa exponent (fmt.minSubnormalExponent) ≤
      pow2 fmt.fracWidth := by
  have hdown := roundMantissaAtExponentDown_minSubnormal_lt_pow2 fmt mantissa exponent hk
  have hup := roundMantissaAtExponentUp_le_down_add_one mantissa exponent fmt.minSubnormalExponent
  omega

end

end Model
end FloatLib.Floats.Formats.BinaryInterchange
