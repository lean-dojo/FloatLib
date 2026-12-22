/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Quantization.Deterministic
public import FloatLib.Numerics.ShiftRightJam

import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

/-!
# Nearest-even rounding through guard and sticky bits

Our width-generic rounder `Numerics.roundShiftRightEven` inspects the guard bit, retained parity,
and sticky bits, so kernels can compress discarded bits before rounding a sum or fused multiply-add.
Below we show how far that compression may go and how it interacts with alignment and subtraction.

* `roundShiftRightEven_eq_guard_sticky`, from `Quantization.Deterministic.ShiftRight`, is the
  three-bit form of nearest-even rounding that these proofs build on.
* `roundShiftRight_shiftRightJam` shows that jamming every bit below position `j` into one sticky
  bit doesn't change a later rounding by at least `j + 2` bits, under every `MagnitudeRounding`
  rule. `roundShiftRightEven_shiftRightJam` is its nearest-even case. Applying this to an addition
  result needs a further argument relating that result to its jammed value.
* `roundShiftRightEven_mul_two_pow` and `roundShiftRightEven_mul_two_pow_of_le` relate rounding of a
  scaled value to rounding of the original.
* `shiftRightJam_add_mul_two_pow` and `shiftRightJam_mul_two_pow_sub` describe the jammed quotient
  of an aligned sum or difference in terms of the two operands, and `log2_shiftRightJam` locates its
  leading bit.
* `compare_shiftRightJam` shows that jamming changes no comparison with an even multiple of the
  jammed unit, which is what lets exact comparisons read the jammed value.

These statements are about natural numbers, whatever their storage. Fixed-word and limb-array
kernels use them to justify their rounding steps.
-/

@[expose] public section

namespace FloatLib.Numerics

/-! ## The guard-and-sticky form -/

/-- The number one has no bits above position zero. -/
theorem testBit_one_succ (i : Nat) : (1 : Nat).testBit (i + 1) = false :=
  Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (Nat.succ_ne_zero i))

/-- The nearest-even quotient is at most the successor of the truncated quotient. -/
theorem roundShiftRightEven_le_succ (x s : Nat) :
    roundShiftRightEven x s ≤ x / 2 ^ s + 1 := by
  have := roundShiftRightEven_le_shiftRight_add1 x s
  rwa [Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow] at this

/-- The nearest-even quotient is at least the truncated quotient. -/
theorem div_two_pow_le_roundShiftRightEven (x s : Nat) :
    x / 2 ^ s ≤ roundShiftRightEven x s := by
  have := shiftRight_le_roundShiftRightEven x s
  rwa [Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow] at this

/-! ## Jamming -/

/-- Setting the low bit adds one to an even number and leaves an odd number unchanged. -/
theorem or_one_eq (q : Nat) : q ||| 1 = if q % 2 = 0 then q + 1 else q := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  cases i with
  | zero =>
      by_cases heven : q % 2 = 0
      · simp [heven, Nat.testBit_zero, Nat.succ_mod_two_eq_one_iff]
      · have hodd : q % 2 = 1 := by omega
        simp [Nat.testBit_zero, hodd]
  | succ i =>
      rw [testBit_one_succ, Bool.or_false]
      by_cases heven : q % 2 = 0
      · rw [ite_eq_left heven, Nat.testBit_add_one, Nat.testBit_add_one]
        congr 1
        omega
      · rw [ite_eq_right heven]

/-- Jamming never decreases the truncated quotient. -/
theorem div_two_pow_le_shiftRightJam (x j : Nat) : x / 2 ^ j ≤ shiftRightJam x j := by
  unfold shiftRightJam
  dsimp only
  split
  · exact Nat.le_refl _
  · rw [or_one_eq]
    split <;> omega

/-- A sticky-bit shift is nonzero exactly when its input is, even if every set bit is discarded. -/
theorem shiftRightJam_ne_zero_iff (value shift : Nat) :
    shiftRightJam value shift ≠ 0 ↔ value ≠ 0 := by
  constructor
  · rintro h rfl
    simp [shiftRightJam] at h
  · intro hvalue hjam
    by_cases hexact : value % 2 ^ shift = 0
    · rw [shiftRightJam_eq_of_mod_eq_zero value shift hexact] at hjam
      exact hvalue <| by simpa [hexact, hjam] using (Nat.mod_add_div value (2 ^ shift)).symm
    · have hodd := shiftRightJam_mod_two_eq_one value shift hexact
      simp [hjam] at hodd

/-- Jamming a value with a set bit at or above the jam position gives a nonzero result. -/
theorem shiftRightJam_ne_zero (x j : Nat) (hx : 2 ^ j ≤ x) : shiftRightJam x j ≠ 0 :=
  (shiftRightJam_ne_zero_iff x j).2 ((Nat.two_pow_pos _).trans_le hx).ne'

/--
A jammed quotient compares with an even number as the value compares with that number scaled
back: `2 * k` against `shiftRightJam x j` is `2 * k * 2 ^ j` against `x`. An inexact jam is odd
and lies strictly between the two even neighbours of the exact quotient.
-/
theorem compare_shiftRightJam (k x j : Nat) :
    compare (2 * k) (shiftRightJam x j) = compare (2 * k * 2 ^ j) x := by
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hdecompose := Nat.div_add_mod x (2 ^ j)
  have := Nat.mod_lt x hpos
  by_cases hexact : x % 2 ^ j = 0
  · rw [shiftRightJam_eq_of_mod_eq_zero x j hexact]
    have hx : x = x / 2 ^ j * 2 ^ j := by rw [Nat.mul_comm]; omega
    conv_rhs => rw [hx]
    rcases lt_trichotomy (2 * k) (x / 2 ^ j) with h | h | h
    · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr (Nat.mul_lt_mul_of_pos_right h hpos)]
    · rw [h, compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr rfl]
    · rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr (Nat.mul_lt_mul_of_pos_right h hpos)]
  · have hodd := shiftRightJam_mod_two_eq_one x j hexact
    have hlow := div_two_pow_le_shiftRightJam x j
    have hhigh : shiftRightJam x j ≤ x / 2 ^ j + 1 := by
      unfold shiftRightJam
      dsimp only
      rw [ite_eq_right (by simpa only [beq_iff_eq] using hexact), or_one_eq]
      split <;> omega
    by_cases hle : 2 * k ≤ x / 2 ^ j
    · have hlt : 2 * k < shiftRightJam x j := by omega
      have hlt' : 2 * k * 2 ^ j < x := by
        have := Nat.mul_le_mul_right (2 ^ j) hle
        rw [Nat.mul_comm (x / 2 ^ j)] at this
        omega
      rw [compare_lt_iff_lt.mpr hlt, compare_lt_iff_lt.mpr hlt']
    · have hgt : shiftRightJam x j < 2 * k := by omega
      have hgt' : x < 2 * k * 2 ^ j := by
        have := Nat.mul_le_mul_right (2 ^ j) (show x / 2 ^ j + 1 ≤ 2 * k by omega)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / 2 ^ j)] at this
        omega
      rw [compare_gt_iff_gt.mpr hgt, compare_gt_iff_gt.mpr hgt']

/-- Suppose `width + gap > 0`, `high ≥ 2 ^ width` and `low ≤ 2 ^ (width + gap - 1)`.
Then `low` is strictly below the aligned operand `high * 2 ^ gap`, and adding or subtracting
`low` leaves a magnitude of at least `2 ^ (width + gap - 1)`. -/
theorem aligned_magnitude_bounds (width high low gap : Nat) (sameSign : Bool)
    (hhighLower : 2 ^ width ≤ high) (hlow : low ≤ 2 ^ (width + gap - 1))
    (hpos : 0 < width + gap) :
    low < high * 2 ^ gap ∧ 2 ^ (width + gap - 1) ≤
      (if sameSign then high * 2 ^ gap + low else high * 2 ^ gap - low) := by
  have hpowGap : 2 ^ (width + gap) = 2 ^ width * 2 ^ gap := Nat.pow_add _ _ _
  have hhighGap : 2 ^ (width + gap) ≤ high * 2 ^ gap := by
    rw [hpowGap]
    exact Nat.mul_le_mul_right _ hhighLower
  have hhalf : 2 ^ (width + gap) = 2 ^ (width + gap - 1) * 2 := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  have hpositive : 0 < 2 ^ (width + gap - 1) := Nat.two_pow_pos _
  refine ⟨by omega, ?_⟩
  split <;> omega

/--
Rounding after a sticky-bit jam agrees with rounding the original value under every rule,
provided the rounding keeps at least the guard bit above the jammed position.

The jam preserves the retained bits, the guard bit, and whether any lower bit is set, which are
the only inputs of `MagnitudeRounding.increment`.
-/
theorem roundShiftRight_shiftRightJam (rule : MagnitudeRounding) (x j s : Nat)
    (hj : j + 2 ≤ s) :
    roundShiftRight rule (shiftRightJam x j) (s - j) = roundShiftRight rule x s := by
  obtain ⟨u, rfl⟩ : ∃ u, s = j + (u + 2) := ⟨s - j - 2, by omega⟩
  rw [show j + (u + 2) - j = u + 2 by omega]
  rw [roundShiftRight_eq_guard_sticky _ _ _ (by omega),
    roundShiftRight_eq_guard_sticky _ _ _ (by omega)]
  rw [shiftRightJam_div_pow x j (u + 2) (by omega), show u + 2 - 1 = u + 1 by omega,
    show j + (u + 2) - 1 = j + (u + 1) by omega, shiftRightJam_testBit x j (u + 1) (by omega),
    shiftRightJam_testBit x j (u + 2) (by omega)]
  have hsticky : decide (shiftRightJam x j % 2 ^ (u + 1) ≠ 0) =
      decide (x % 2 ^ (j + (u + 1)) ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff, decide_eq_true_iff]
    exact shiftRightJam_mod_pow_ne_zero_iff x j (u + 1) (by omega)
  rw [hsticky]

/--
The nearest-even case of `roundShiftRight_shiftRightJam`: if `j + 2 ≤ s`, jamming by `j` and then
rounding by `s - j` agrees with rounding the original value by `s`.
-/
theorem roundShiftRightEven_shiftRightJam (x j s : Nat) (hj : j + 2 ≤ s) :
    roundShiftRightEven (shiftRightJam x j) (s - j) = roundShiftRightEven x s :=
  roundShiftRight_shiftRightJam .nearestEven x j s hj

/--
Jamming keeps ties: if `j + 2 ≤ s`, the jammed value discards one half of a unit under a shift by
`s - j` exactly when the original value does under a shift by `s`, because the jam keeps the guard
bit and whether any lower bit is set.
-/
theorem shiftRightIsTie_shiftRightJam (x j s : Nat) (hj : j + 2 ≤ s) :
    shiftRightIsTie (shiftRightJam x j) (s - j) = shiftRightIsTie x s := by
  rw [shiftRightIsTie_eq_guard_and_not_sticky _ _ (by omega),
    shiftRightIsTie_eq_guard_and_not_sticky _ _ (by omega),
    shiftRightJam_testBit x j (s - j - 1) (by omega), show j + (s - j - 1) = s - 1 by omega]
  have hsticky := shiftRightJam_mod_pow_ne_zero_iff x j (s - j - 1) (by omega)
  rw [show j + (s - j - 1) = s - 1 by omega] at hsticky
  simp only [hsticky]

/-- The jammed quotient of an aligned sum `A * 2^j + B`, in terms of `A` and `B`. -/
theorem shiftRightJam_add_mul_two_pow (A B j : Nat) :
    shiftRightJam (A * 2 ^ j + B) j =
      if B % 2 ^ j = 0 then A + B / 2 ^ j else (A + B / 2 ^ j) ||| 1 := by
  unfold shiftRightJam
  dsimp only
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hdiv : (A * 2 ^ j + B) / 2 ^ j = A + B / 2 ^ j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.add_comm]
  have hmod : (A * 2 ^ j + B) % 2 ^ j = B % 2 ^ j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  rw [hdiv, hmod]
  simp only [beq_iff_eq]

/-- The jammed quotient of an aligned difference `A * 2^j - B` with `B ≤ A * 2^j`. -/
theorem shiftRightJam_mul_two_pow_sub (A B j : Nat) (hB : B ≤ A * 2 ^ j) :
    shiftRightJam (A * 2 ^ j - B) j =
      if B % 2 ^ j = 0 then A - B / 2 ^ j else (A - B / 2 ^ j - 1) ||| 1 := by
  unfold shiftRightJam
  dsimp only
  simp only [beq_iff_eq]
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hBdecomp := Nat.div_add_mod' B (2 ^ j)
  by_cases hexact : B % 2 ^ j = 0
  · have hB' : B = B / 2 ^ j * 2 ^ j := by omega
    have hdiff : A * 2 ^ j - B = (A - B / 2 ^ j) * 2 ^ j := by
      rw [Nat.sub_mul, ← hB']
    rw [hdiff, Nat.mul_div_cancel _ hpos, Nat.mul_mod_left]
    simp [hexact]
  · have hlt : B / 2 ^ j < A := by
      by_contra hcontra
      have hge : A ≤ B / 2 ^ j := Nat.le_of_not_lt hcontra
      have hmul : A * 2 ^ j ≤ B / 2 ^ j * 2 ^ j := Nat.mul_le_mul_right _ hge
      have hzero : B % 2 ^ j = 0 := by omega
      exact hexact hzero
    have hsucc : (B / 2 ^ j + 1) * 2 ^ j ≤ A * 2 ^ j := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at hsucc
    have hdiff : A * 2 ^ j - B = (A - B / 2 ^ j - 1) * 2 ^ j + (2 ^ j - B % 2 ^ j) := by
      have h1 : (A - B / 2 ^ j - 1) * 2 ^ j = A * 2 ^ j - B / 2 ^ j * 2 ^ j - 2 ^ j := by
        rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul]
      omega
    have hremainderLt : 2 ^ j - B % 2 ^ j < 2 ^ j := by omega
    rw [hdiff, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hremainderLt,
      Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hremainderLt]
    have hne : 2 ^ j - B % 2 ^ j ≠ 0 := by omega
    simp [hexact, hne]

/--
Jamming preserves the shifted leading-bit position.

When the truncated quotient is below two, the jammed result is at most one and the shifted
leading-bit position is zero on both sides.
-/
theorem log2_shiftRightJam (x j : Nat) :
    (shiftRightJam x j).log2 = x.log2 - j := by
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  by_cases hx : 2 ^ (j + 1) ≤ x
  swap
  · have hsmall : x / 2 ^ j ≤ 1 := by
      rw [Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul hpos]
      rw [pow_succ] at hx
      omega
    have hjam : shiftRightJam x j ≤ 1 := by
      unfold shiftRightJam
      dsimp only
      split
      · exact hsmall
      · rw [or_one_eq]
        split <;> omega
    have hleft : (shiftRightJam x j).log2 = 0 := by
      rcases Nat.lt_or_ge (shiftRightJam x j) 1 with hzero | hone
      · rw [show shiftRightJam x j = 0 by omega, Nat.log2_zero]
      · rw [show shiftRightJam x j = 1 by omega]
        rfl
    have hright : x.log2 ≤ j := by
      rcases Nat.eq_zero_or_pos x with hzero | hxpos
      · simp [hzero]
      · have := (Nat.log2_lt hxpos.ne').2 (Nat.lt_of_not_le hx)
        omega
    rw [hleft]
    omega
  have hquotient : 2 ≤ x / 2 ^ j := by
    rw [Nat.le_div_iff_mul_le hpos]
    rw [pow_succ] at hx
    omega
  have hxne : x ≠ 0 := by
    intro h
    rw [h] at hx
    have := Nat.two_pow_pos (j + 1)
    omega
  have hlog : (x / 2 ^ j).log2 = x.log2 - j := by
    have hj : j ≤ x.log2 := by
      rw [Nat.le_log2 hxne]
      exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)) hx
    have hqne : x / 2 ^ j ≠ 0 := by omega
    rw [Nat.log2_eq_iff hqne]
    constructor
    · rw [Nat.le_div_iff_mul_le hpos, ← pow_add, Nat.sub_add_cancel hj]
      exact Nat.log2_self_le hxne
    · rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add, show x.log2 - j + 1 + j = x.log2 + 1 by omega]
      exact Nat.lt_log2_self
  rw [← hlog]
  unfold shiftRightJam
  dsimp only
  by_cases hexact : x % 2 ^ j = 0
  · rw [ite_eq_left (by rw [beq_iff_eq]; exact hexact)]
  · rw [ite_eq_right (by rw [beq_iff_eq]; exact hexact)]
    have hqne : x / 2 ^ j ≠ 0 := by omega
    rw [or_one_eq]
    split
    · rename_i heven
      symm
      rw [Nat.log2_eq_iff hqne]
      have hlog2 := Nat.log2_self_le (n := x / 2 ^ j + 1) (by omega)
      have hlog2' := Nat.lt_log2_self (n := x / 2 ^ j + 1)
      have hpowEven : ∀ m, 1 ≤ m → 2 ^ m % 2 = 0 := by
        intro m hm
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [pow_succ]
        simp
      have hne : x / 2 ^ j + 1 ≠ 2 ^ (x / 2 ^ j + 1).log2 := by
        intro heq
        have hm : 1 ≤ (x / 2 ^ j + 1).log2 := by
          rw [Nat.le_log2 (by omega)]
          omega
        have := hpowEven _ hm
        omega
      constructor
      · rcases Nat.lt_or_ge (x / 2 ^ j) (2 ^ (x / 2 ^ j + 1).log2) with hlt | hge
        · exfalso
          apply hne
          omega
        · exact hge
      · omega
    · rfl

/-! ## Scaling -/

/-- Rounding a value scaled by `2^k` by `k` more bits is rounding the value. -/
theorem roundShiftRightEven_mul_two_pow (x k s : Nat) :
    roundShiftRightEven (x * 2 ^ k) (s + k) = roundShiftRightEven x s := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  cases s with
  | zero =>
      rw [roundShiftRightEven_zero, Nat.zero_add]
      cases k with
      | zero => simp
      | succ k =>
          rw [roundShiftRightEven_eq_guard_sticky _ _ (by omega)]
          have hbit : (x * 2 ^ (k + 1)).testBit k = false := by
            rw [Nat.testBit_mul_two_pow]
            simp
          rw [Nat.add_sub_cancel, hbit]
          simp [Nat.mul_div_cancel _ (Nat.two_pow_pos (k + 1))]
  | succ t =>
      rw [roundShiftRightEven_eq_guard_sticky _ _ (by omega),
        roundShiftRightEven_eq_guard_sticky _ _ (by omega)]
      rw [show t + 1 + k - 1 = t + k by omega, Nat.add_sub_cancel]
      have hdiv : x * 2 ^ k / 2 ^ (t + 1 + k) = x / 2 ^ (t + 1) := by
        rw [pow_add, Nat.mul_comm (2 ^ (t + 1)), ← Nat.div_div_eq_div_mul,
          Nat.mul_div_cancel _ hpos]
      have hguard : (x * 2 ^ k).testBit (t + k) = x.testBit t := by
        rw [Nat.testBit_mul_two_pow]
        simp
      have hround : (x * 2 ^ k).testBit (t + 1 + k) = x.testBit (t + 1) := by
        rw [Nat.testBit_mul_two_pow]
        simp
      have hsticky : x * 2 ^ k % 2 ^ (t + k) = x % 2 ^ t * 2 ^ k := by
        rw [pow_add, Nat.mul_mod_mul_right]
      have hstickyIff : x * 2 ^ k % 2 ^ (t + k) ≠ 0 ↔ x % 2 ^ t ≠ 0 := by
        rw [hsticky]
        constructor
        · intro h hzero
          apply h
          rw [hzero, Nat.zero_mul]
        · intro h hzero
          apply h
          have := Nat.mul_eq_zero.mp hzero
          omega
      have hstickyDecide : decide (x * 2 ^ k % 2 ^ (t + k) ≠ 0) = decide (x % 2 ^ t ≠ 0) := by
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_iff, decide_eq_true_iff]
        exact hstickyIff
      rw [hdiv, hguard, hround, hstickyDecide]

/-- Rounding a value scaled by `2^k` by at most `k` bits is exact. -/
theorem roundShiftRightEven_mul_two_pow_of_le (x k s : Nat) (hs : s ≤ k) :
    roundShiftRightEven (x * 2 ^ k) s = x * 2 ^ (k - s) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = s + d := ⟨k - s, by omega⟩
  rw [Nat.add_sub_cancel_left, pow_add, ← Nat.mul_assoc, Nat.mul_comm x, Nat.mul_assoc,
    Nat.mul_comm (2 ^ s)]
  have := roundShiftRightEven_mul_two_pow (x * 2 ^ d) s 0
  rw [Nat.zero_add, roundShiftRightEven_zero] at this
  exact this

end FloatLib.Numerics
