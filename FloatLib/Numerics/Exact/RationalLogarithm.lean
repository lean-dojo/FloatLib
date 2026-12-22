module

public import FloatLib.Numerics.Exact.RationalBinary
public import Mathlib.Data.Int.Log

/-!
# Binary exponent bounds for a natural quotient

The shift-based exponent selector works in natural and integer arithmetic. Its specification works
over any linearly ordered semifield: the returned exponent puts a positive quotient between two
consecutive powers of two. Both rational quantizers and real-valued error proofs use these bounds.
For any natural base greater than one, two consecutive powers determine the integer logarithm
(`log_eq_of_zpow_bounds`), and dividing by a power of the base lowers it by the exponent
(`log_div_zpow`).
-/

public section

namespace FloatLib.Numerics.RationalBinary

variable {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The two shift tests compare the same natural numbers, even when the denominator vanishes. -/
theorem atLeastPowerOfTwo_eq_not_lessThanPowerOfTwo (numerator denominator : ℕ) (exponent : ℤ) :
    atLeastPowerOfTwo numerator denominator exponent =
      !lessThanPowerOfTwo numerator denominator exponent := by
  cases exponent <;> simp [atLeastPowerOfTwo, lessThanPowerOfTwo, ← decide_not, not_lt]

/-- The strict shift test compares the quotient with an integer power of two. -/
theorem lessThanPowerOfTwo_eq_true_iff (numerator denominator : ℕ) (exponent : ℤ)
    (hd : denominator ≠ 0) : lessThanPowerOfTwo numerator denominator exponent = true ↔
      (numerator : K) / denominator < (2 : K) ^ exponent := by
  rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))]
  cases exponent with
  | ofNat shift =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, mul_comm]
    simp only [lessThanPowerOfTwo, decide_eq_true_eq]
    norm_cast
    rw [show denominator.shiftLeft shift = denominator * 2 ^ shift from Nat.shiftLeft_eq _ _]
  | negSucc shift =>
    rw [zpow_negSucc, ← div_eq_inv_mul, lt_div_iff₀ (pow_pos (zero_lt_two : (0 : K) < 2) _)]
    simp only [lessThanPowerOfTwo, decide_eq_true_eq]
    norm_cast
    rw [show numerator.shiftLeft (shift + 1) = numerator * 2 ^ (shift + 1) from
      Nat.shiftLeft_eq _ _]

/-- The non-strict shift test is the complementary quotient comparison. -/
theorem atLeastPowerOfTwo_eq_true_iff (numerator denominator : ℕ) (exponent : ℤ)
    (hd : denominator ≠ 0) : atLeastPowerOfTwo numerator denominator exponent = true ↔
      (2 : K) ^ exponent ≤ (numerator : K) / denominator := by
  rw [atLeastPowerOfTwo_eq_not_lessThanPowerOfTwo, Bool.not_eq_true', ← not_lt,
    ← lessThanPowerOfTwo_eq_true_iff _ _ _ hd]
  exact Bool.eq_false_iff

/-- Subtracting one from the exponent difference advances the denominator by one power. -/
theorem zpow_sub_sub_one {G : Type*} [GroupWithZero G] (base : G) (hb : base ≠ 0)
    (left right : ℕ) :
    base ^ ((left : ℤ) - right - 1) = base ^ left / base ^ right.succ := by
  rw [show (left : ℤ) - right - 1 = left - (right.succ : ℤ) by omega]
  exact zpow_natCast_sub_natCast₀ hb _ _

/-- Adding one to the exponent difference advances the numerator by one power. -/
theorem zpow_sub_add_one {G : Type*} [GroupWithZero G] (base : G) (hb : base ≠ 0)
    (left right : ℕ) :
    base ^ ((left : ℤ) - right + 1) = base ^ left.succ / base ^ right := by
  rw [show (left : ℤ) - right + 1 = (left.succ : ℤ) - right by omega]
  exact zpow_natCast_sub_natCast₀ hb _ _

/-- The difference of leading-bit positions locates a positive quotient to within one exponent. -/
theorem log2_sub_log2_bounds (numerator denominator : ℕ) (hn : numerator ≠ 0)
    (hd : denominator ≠ 0) :
    let initial := leadingBitDifference Nat.log2 numerator denominator
    (2 : K) ^ (initial - 1) ≤ (numerator : K) / denominator ∧
      (numerator : K) / denominator < (2 : K) ^ (initial + 1) := by
  have bounds (value : ℕ) (hv : value ≠ 0) :
      (2 : K) ^ value.log2 ≤ value ∧ (value : K) < (2 : K) ^ (value.log2 + 1) := by
    exact_mod_cast (Nat.log2_eq_iff hv).1 (rfl : value.log2 = _)
  obtain ⟨hnl, hnu⟩ := bounds numerator hn
  obtain ⟨hdl, hdu⟩ := bounds denominator hd
  dsimp only [leadingBitDifference, Int.ofNat_eq_natCast]
  rw [zpow_sub_sub_one 2 two_ne_zero, zpow_sub_add_one 2 two_ne_zero]
  exact ⟨div_le_div₀ (Nat.cast_nonneg _) hnl (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)) hdu.le,
    div_lt_div₀ hnu hdl (pow_nonneg zero_le_two _) (pow_pos zero_lt_two _)⟩

/-- The selected exponent brackets the quotient with a closed lower and a strict upper bound. -/
theorem floorLog2_bounds (numerator denominator : ℕ) (hn : numerator ≠ 0) (hd : denominator ≠ 0) :
    let exponent := floorLog2 numerator denominator
    (2 : K) ^ exponent ≤ (numerator : K) / denominator ∧
      (numerator : K) / denominator < (2 : K) ^ (exponent + 1) := by
  let initial := leadingBitDifference Nat.log2 numerator denominator
  let lower := if lessThanPowerOfTwo numerator denominator initial then initial - 1 else initial
  have coarse := log2_sub_log2_bounds (K := K) numerator denominator hn hd
  have strict := lessThanPowerOfTwo_eq_true_iff (K := K) numerator denominator initial hd
  have bounds : (2 : K) ^ lower ≤ (numerator : K) / denominator ∧
      (numerator : K) / denominator < (2 : K) ^ (lower + 1) := by
    by_cases hlt : lessThanPowerOfTwo numerator denominator initial = true
    · simpa [lower, hlt] using And.intro coarse.1 (strict.mp hlt)
    · simpa [lower, hlt] using And.intro (not_lt.mp (hlt ∘ strict.mpr)) coarse.2
  have hfinal : atLeastPowerOfTwo numerator denominator (lower + 1) = false :=
    Bool.eq_false_iff.mpr <| (not_le_of_gt bounds.2) ∘
      (atLeastPowerOfTwo_eq_true_iff (K := K) numerator denominator (lower + 1) hd).mp
  rw [floorLog2_eq_log2]
  change let exponent :=
      if atLeastPowerOfTwo numerator denominator (lower + 1) then lower + 1 else lower
    (2 : K) ^ exponent ≤ (numerator : K) / denominator ∧
      (numerator : K) / denominator < (2 : K) ^ (exponent + 1)
  simpa [hfinal] using bounds

/-- Consecutive powers determine the integer logarithm for any natural base greater than one. -/
theorem log_eq_of_zpow_bounds [FloorSemiring K] {base : ℕ} {value : K} {exponent : ℤ}
    (hb : 1 < base) (hl : (base : K) ^ exponent ≤ value)
    (hu : value < (base : K) ^ (exponent + 1)) : Int.log base value = exponent := by
  have hpos := (zpow_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hb)) exponent).trans_le hl
  have hlo := (Int.zpow_le_iff_le_log hb hpos).mp hl
  have hhi := (Int.lt_zpow_iff_log_lt hb hpos).mp hu
  omega

/-- Dividing a positive value by `base ^ z` lowers its integer logarithm by `z`, for any natural
base greater than one. -/
theorem log_div_zpow [FloorSemiring K] {base : ℕ} (hb : 1 < base) {value : K} (hv : 0 < value)
    (z : ℤ) : Int.log base (value / (base : K) ^ z) = Int.log base value - z := by
  have hbase : (0 : K) < base := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hb)
  have hpow : (0 : K) < (base : K) ^ z := zpow_pos hbase z
  apply log_eq_of_zpow_bounds hb
  · rw [le_div_iff₀ hpow, ← zpow_add₀ hbase.ne', sub_add_cancel]
    exact Int.zpow_log_le_self hb hv
  · rw [div_lt_iff₀ hpow, ← zpow_add₀ hbase.ne', sub_add_eq_add_sub, sub_add_cancel]
    exact Int.lt_zpow_succ_log_self hb value

/-- The executable integer equals the mathematical floor logarithm of the positive quotient. -/
theorem floorLog2_eq_int_log [FloorSemiring K] (numerator denominator : ℕ)
    (hn : numerator ≠ 0) (hd : denominator ≠ 0) :
    floorLog2 numerator denominator = Int.log 2 ((numerator : K) / denominator) := by
  obtain ⟨hl, hu⟩ := floorLog2_bounds (K := K) numerator denominator hn hd
  exact (log_eq_of_zpow_bounds (by decide : 1 < 2) hl hu).symm

end FloatLib.Numerics.RationalBinary
