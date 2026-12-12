/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.P3109.Projection.Rational.Semantics

/-!
# Deterministic rational precision-rounding guarantees

From the proved rational formula we derive the direction of each mode, its error bound, and its
tie selection. All of it holds before saturation, which handles overflow on its own, and the
quantum-level results apply to P3109 descriptors and external binary formats alike.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§3.1 and 4.7.2–4.7.6.
-/

@[expose] public section

open FloatLib.Numerics

namespace FloatLib.Floats.Formats.P3109.RationalRounding

/-- The report fractional part of a nonnegative scaled magnitude lies in `[0, 1)`. -/
theorem fraction_bounds (scaled : Rat) (hnonneg : 0 ≤ scaled) :
    0 ≤ scaled - ⌊scaled⌋₊ ∧ scaled - ⌊scaled⌋₊ < 1 := by
  exact ⟨sub_nonneg.mpr (Nat.floor_le hnonneg),
    (sub_lt_iff_lt_add').mpr (Nat.lt_floor_add_one scaled)⟩

/-- Every mode selects one of the adjacent integer candidates. -/
theorem roundedInteger_bounds (mode : RoundingMode) (negative : Bool) (parity : Nat → Bool)
    (scaled : Rat) :
    ⌊scaled⌋₊ ≤ roundedInteger mode negative parity scaled ∧
      roundedInteger mode negative parity scaled ≤ ⌊scaled⌋₊ + 1 := by
  dsimp only [roundedInteger]
  split <;> omega

/-- Exact integers are preserved for every mode, including every stochastic word. -/
theorem roundedInteger_natCast (mode : RoundingMode) (negative : Bool) (parity : Nat → Bool)
    (value : Nat) :
    roundedInteger mode negative parity value = value := by
  simp [roundedInteger]

/-- Every selected integer is less than one unit from the input, even for stochastic modes. -/
theorem roundedInteger_error_lt_one (mode : RoundingMode) (negative : Bool)
    (parity : Nat → Bool) (scaled : Rat) (hnonneg : 0 ≤ scaled) :
    |(roundedInteger mode negative parity scaled : Rat) - scaled| < 1 := by
  have hlo := Nat.floor_le hnonneg
  have hhi := Nat.lt_floor_add_one scaled
  by_cases hz : scaled - (⌊scaled⌋₊ : Rat) = 0
  · simp only [roundedInteger, hz, roundAway_zero, Bool.false_eq_true, ite_false]
    rw [abs_lt]
    constructor <;> linarith
  · have hpos : (⌊scaled⌋₊ : Rat) < scaled := by
      apply lt_of_le_of_ne hlo
      intro heq
      apply hz
      exact sub_eq_zero.mpr heq.symm
    dsimp only [roundedInteger]
    split_ifs <;> push_cast <;> rw [abs_lt] <;> constructor <;> linarith

/-- Truncation is the lower integer candidate. -/
theorem roundedInteger_towardZero (negative : Bool) (parity : Nat → Bool) (scaled : Rat) :
    roundedInteger .towardZero negative parity scaled = ⌊scaled⌋₊ := by
  simp [roundedInteger, RoundingFormula.roundAway]

/-- Rounding up in magnitude brackets a nonnegative input within one integer unit. -/
theorem roundedInteger_up (parity : Nat → Bool) (scaled : Rat) (hnonneg : 0 ≤ scaled) :
    scaled ≤ (roundedInteger .up false parity scaled : Rat) ∧
      (roundedInteger .up false parity scaled : Rat) < scaled + 1 := by
  have hlo := Nat.floor_le hnonneg
  have hhi := Nat.lt_floor_add_one scaled
  simp only [roundedInteger, RoundingFormula.roundAway, Bool.not_false, Bool.and_true,
    decide_eq_true_eq]
  split_ifs <;> push_cast <;> constructor <;> linarith

/-- The nearest-away candidate is at most one half-unit from the exact scaled value. -/
theorem roundedInteger_nearestAway_error (negative : Bool) (parity : Nat → Bool)
    (scaled : Rat) (hnonneg : 0 ≤ scaled) :
    |(roundedInteger .nearestAway negative parity scaled : Rat) - scaled| ≤ 1 / 2 := by
  have hlo := Nat.floor_le hnonneg
  have hhi := Nat.lt_floor_add_one scaled
  simp only [roundedInteger, RoundingFormula.roundAway, decide_eq_true_eq]
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

/-- The nearest-even candidate is at most one half-unit away, for either lower-code parity. -/
theorem roundedInteger_nearest_error (negative : Bool) (parity : Nat → Bool)
    (scaled : Rat) (hnonneg : 0 ≤ scaled) :
    |(roundedInteger .nearest negative parity scaled : Rat) - scaled| ≤ 1 / 2 := by
  have hlo := Nat.floor_le hnonneg
  have hhi := Nat.lt_floor_add_one scaled
  cases hp : parity ⌊scaled⌋₊
  · simp only [roundedInteger, RoundingFormula.roundAway, hp, Bool.not_false, Bool.and_true,
      Bool.or_eq_true, decide_eq_true_eq]
    simp only [eq_comm (a := scaled - (⌊scaled⌋₊ : Rat)) (b := 1 / 2), ← le_iff_lt_or_eq]
    split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
  · simp only [roundedInteger, RoundingFormula.roundAway, hp, Bool.not_true, Bool.and_false,
      Bool.or_false, decide_eq_true_eq]
    split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

/-- On a halfway input, nearest-away selects the greater magnitude. -/
theorem roundedInteger_nearestAway_tie (negative : Bool) (parity : Nat → Bool)
    (scaled : Rat) (htie : scaled - ⌊scaled⌋₊ = 1 / 2) :
    roundedInteger .nearestAway negative parity scaled = ⌊scaled⌋₊ + 1 := by
  simp [roundedInteger, RoundingFormula.roundAway, htie]

/--
On a halfway input, nearest-even selects the lower candidate when `parity ⌊scaled⌋₊` is true,
and the upper candidate otherwise.
-/
theorem roundedInteger_nearest_tie (negative : Bool) (parity : Nat → Bool)
    (scaled : Rat) (htie : scaled - ⌊scaled⌋₊ = 1 / 2) :
    roundedInteger .nearest negative parity scaled =
      if parity ⌊scaled⌋₊ then ⌊scaled⌋₊ else ⌊scaled⌋₊ + 1 := by
  cases hp : parity ⌊scaled⌋₊ <;> simp [roundedInteger, RoundingFormula.roundAway, htie, hp]

/-- With significand parity, the selected halfway candidate is an even integer. -/
theorem roundedInteger_nearest_tie_even (negative : Bool) (scaled : Rat)
    (htie : scaled - ⌊scaled⌋₊ = 1 / 2) :
    roundedInteger .nearest negative (fun lower => decide (lower % 2 = 0))
        scaled % 2 = 0 := by
  rw [roundedInteger_nearest_tie _ _ _ htie]
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

/-- With significand parity, inexact round-to-odd selects an odd integer. -/
theorem roundedInteger_toOdd_odd (negative : Bool) (scaled : Rat)
    (hinexact : 0 < scaled - ⌊scaled⌋₊) :
    roundedInteger .toOdd negative (fun lower => decide (lower % 2 = 0)) scaled % 2 = 1 := by
  simp only [roundedInteger, RoundingFormula.roundAway, hinexact, decide_true, Bool.true_and,
    decide_eq_true_eq]
  split_ifs <;> omega

/-- Scaled magnitudes are nonnegative at every quantum. -/
theorem scaledMagnitude_nonneg (value : Rat) (quantum : Int) :
    0 ≤ scaledMagnitude value quantum :=
  mul_nonneg (abs_nonneg value) (le_of_lt (zpow_pos (by decide) _))

/-- Restoring the quantum recovers the exact input magnitude. -/
theorem scaledMagnitude_mul_quantum (value : Rat) (quantum : Int) :
    scaledMagnitude value quantum * (2 : Rat) ^ quantum = |value| := by
  rw [scaledMagnitude, zpow_neg, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

/-- Applying a sign does not change absolute magnitude. -/
theorem abs_signed (negative : Bool) (value : Rat) : |signed negative value| = |value| := by
  cases negative <;> simp [signed]

/-- Error in the scaled integer is converted to value error by the positive quantum. -/
theorem roundAt_error (mode : RoundingMode) (quantum : Int) (parity : Nat → Bool) (value : Rat) :
    |roundAt mode quantum parity value - value| =
      |(roundedInteger mode (value.num < 0) parity (scaledMagnitude value quantum) : Rat) -
        scaledMagnitude value quantum| * (2 : Rat) ^ quantum := by
  have hx : value = signed (value.num < 0)
      (scaledMagnitude value quantum * (2 : Rat) ^ quantum) := by
    rw [scaledMagnitude_mul_quantum, signed_abs]
  conv_lhs => arg 1; arg 2; rw [hx]
  unfold roundAt
  cases hn : decide (value.num < 0) <;>
    simp only [signed, Bool.false_eq_true, ite_false, ite_true]
  · rw [← sub_mul, abs_mul,
      abs_of_pos (zpow_pos (by decide : (0 : Rat) < 2) quantum)]
  · rw [neg_sub_neg, ← sub_mul, abs_sub_comm, abs_mul,
      abs_of_pos (zpow_pos (by decide : (0 : Rat) < 2) quantum)]

/-- Every mode stays within one quantum before saturation, for every supplied stochastic word. -/
theorem roundAt_error_lt_quantum (mode : RoundingMode) (quantum : Int) (parity : Nat → Bool)
    (value : Rat) :
    |roundAt mode quantum parity value - value| < (2 : Rat) ^ quantum := by
  rw [roundAt_error]
  simpa using mul_lt_mul_of_pos_right
    (roundedInteger_error_lt_one mode (value.num < 0) parity _
      (scaledMagnitude_nonneg value quantum))
    (zpow_pos (by decide : (0 : Rat) < 2) quantum)

/-- Nearest-away rounding has error at most half the chosen quantum. -/
theorem roundAt_nearestAway_error (quantum : Int) (parity : Nat → Bool) (value : Rat) :
    |roundAt .nearestAway quantum parity value - value| ≤ (2 : Rat) ^ quantum / 2 := by
  rw [roundAt_error]
  have h := mul_le_mul_of_nonneg_right
    (roundedInteger_nearestAway_error (value.num < 0) parity _
      (scaledMagnitude_nonneg value quantum))
    (le_of_lt (zpow_pos (by decide : (0 : Rat) < 2) quantum))
  linarith

/-- Nearest-even rounding has error at most half the chosen quantum, including precision one. -/
theorem roundAt_nearest_error (quantum : Int) (parity : Nat → Bool) (value : Rat) :
    |roundAt .nearest quantum parity value - value| ≤ (2 : Rat) ^ quantum / 2 := by
  rw [roundAt_error]
  have h := mul_le_mul_of_nonneg_right
    (roundedInteger_nearest_error (value.num < 0) parity _
      (scaledMagnitude_nonneg value quantum))
    (le_of_lt (zpow_pos (by decide : (0 : Rat) < 2) quantum))
  linarith

/-- Scaled back by the quantum, the floor and the upward integer candidate bracket the scaled
magnitude from below and from above, each within one quantum. -/
private theorem candidate_brackets (quantum : Int) (parity : Nat → Bool) (value : Rat) :
    (⌊scaledMagnitude value quantum⌋₊ : Rat) * 2 ^ quantum ≤
        scaledMagnitude value quantum * 2 ^ quantum ∧
      scaledMagnitude value quantum * 2 ^ quantum <
        ((⌊scaledMagnitude value quantum⌋₊ : Rat) + 1) * 2 ^ quantum ∧
      scaledMagnitude value quantum * 2 ^ quantum ≤
        (roundedInteger .up false parity (scaledMagnitude value quantum) : Rat) * 2 ^ quantum ∧
      (roundedInteger .up false parity (scaledMagnitude value quantum) : Rat) * 2 ^ quantum <
        (scaledMagnitude value quantum + 1) * 2 ^ quantum := by
  have hs := scaledMagnitude_nonneg value quantum
  have hu : (0 : Rat) < 2 ^ quantum := zpow_pos (by decide) _
  have hup := roundedInteger_up parity (scaledMagnitude value quantum) hs
  exact ⟨mul_le_mul_of_nonneg_right (Nat.floor_le hs) hu.le,
    mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hu,
    mul_le_mul_of_nonneg_right hup.1 hu.le, mul_lt_mul_of_pos_right hup.2 hu⟩

/-- Truncation reduces magnitude by less than one quantum. -/
theorem roundAt_towardZero (quantum : Int) (parity : Nat → Bool) (value : Rat) :
    |roundAt .towardZero quantum parity value| ≤ |value| ∧
      |value| < |roundAt .towardZero quantum parity value| + (2 : Rat) ^ quantum := by
  have hu : (0 : Rat) < 2 ^ quantum := zpow_pos (by decide) _
  obtain ⟨hlo, hhi, -, -⟩ := candidate_brackets quantum parity value
  rw [scaledMagnitude_mul_quantum] at hlo hhi
  simp only [roundAt, roundedInteger_towardZero, abs_signed,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hu.le)]
  exact ⟨hlo, by simpa only [add_mul, one_mul] using hhi⟩

/-- Directed rounding toward positive infinity brackets the input from above. -/
theorem roundAt_up (quantum : Int) (parity : Nat → Bool) (value : Rat) :
    value ≤ roundAt .up quantum parity value ∧
      roundAt .up quantum parity value < value + (2 : Rat) ^ quantum := by
  obtain ⟨hlo, hhi, hupLo, hupHi⟩ := candidate_brackets quantum parity value
  have hx := signed_abs value
  rw [← scaledMagnitude_mul_quantum value quantum] at hx
  cases hn : decide (value.num < 0)
  · simp only [hn, signed, Bool.false_eq_true, ite_false] at hx
    simp only [roundAt, hn, signed, Bool.false_eq_true, ite_false]
    constructor <;> linarith
  · have hdown :
        roundedInteger .up true parity (scaledMagnitude value quantum) =
          ⌊scaledMagnitude value quantum⌋₊ := by
      simp [roundedInteger, RoundingFormula.roundAway]
    simp only [hn, signed, ite_true] at hx
    simp only [roundAt, hn, hdown, signed, ite_true]
    constructor <;> linarith

/-- Rounding toward negative infinity is rounding toward positive infinity reflected through zero,
at the same quantum and parity, for every rational including zero. This is the value before
saturation, and range handling comes after. -/
theorem roundAt_down_eq_neg_roundAt_up_neg (quantum : Int) (parity : Nat → Bool) (value : Rat) :
    roundAt .down quantum parity value = -roundAt .up quantum parity (-value) := by
  have hs : scaledMagnitude (-value) quantum = scaledMagnitude value quantum := by
    simp [scaledMagnitude]
  have hn : decide ((-value).num < 0) = decide (0 < value) := by simp [Rat.num_pos]
  simp only [roundAt, hs, hn, roundedInteger, RoundingFormula.roundAway]
  rcases lt_trichotomy value 0 with h | rfl | h
  · simp [signed, Rat.num_neg.mpr h, not_lt.mpr h.le]
  · simp [signed, scaledMagnitude]
  · simp [signed, h, not_lt.mpr h.le]

/-- Directed rounding toward negative infinity brackets the input from below. It is the upward
bracket of the negated input, reflected. -/
theorem roundAt_down (quantum : Int) (parity : Nat → Bool) (value : Rat) :
    roundAt .down quantum parity value ≤ value ∧
      value < roundAt .down quantum parity value + (2 : Rat) ^ quantum := by
  have h := roundAt_up quantum parity (-value)
  rw [roundAt_down_eq_neg_roundAt_up_neg]
  constructor <;> linarith [h.1, h.2]

/-- The halfway value is resolved by code parity, with the original sign restored. -/
theorem roundAt_nearest_tie (quantum : Int) (parity : Nat → Bool) (value : Rat)
    (htie : scaledMagnitude value quantum - ⌊scaledMagnitude value quantum⌋₊ = 1 / 2) :
    roundAt .nearest quantum parity value =
      signed (value.num < 0)
        (((if parity ⌊scaledMagnitude value quantum⌋₊
            then ⌊scaledMagnitude value quantum⌋₊
            else ⌊scaledMagnitude value quantum⌋₊ + 1 : Nat) : Rat) * (2 : Rat) ^ quantum) := by
  unfold roundAt
  rw [roundedInteger_nearest_tie _ _ _ htie]

/-- The report's precision-one parity uses the zero code or the biased exponent. -/
theorem codeEven_one (bias : Nat) (quantum : Int) (lower : Nat) :
    codeEven 1 bias quantum lower = decide (lower = 0 ∨ (quantum + (bias : Int)) % 2 = 0) := by
  simp [codeEven]

/-- At greater precision, report parity is ordinary integer significand parity. -/
theorem codeEven_of_one_lt (precision bias : Nat) (quantum : Int) (lower : Nat)
    (hprecision : 1 < precision) :
    codeEven precision bias quantum lower = decide (lower % 2 = 0) := by
  simp [codeEven, hprecision]

/-- Rounding changes the magnitude to the chosen integer times the quantum. -/
theorem abs_roundAt (mode : RoundingMode) (quantum : Int) (parity : Nat → Bool) (value : Rat) :
    |roundAt mode quantum parity value| =
      (roundedInteger mode (value.num < 0) parity (scaledMagnitude value quantum) : Rat) *
        (2 : Rat) ^ quantum := by
  rw [roundAt, abs_signed, abs_of_nonneg (by positivity)]

/-- For any mode, an error of exactly half a quantum characterizes a halfway input. -/
theorem roundAt_error_eq_half_iff (mode : RoundingMode) (quantum : Int) (parity : Nat → Bool)
    (value : Rat) : |roundAt mode quantum parity value - value| = (2 : Rat) ^ quantum / 2 ↔
      scaledMagnitude value quantum - ⌊scaledMagnitude value quantum⌋₊ = 1 / 2 := by
  let scaled := scaledMagnitude value quantum
  let lower := ⌊scaled⌋₊
  let rounded := roundedInteger mode (value.num < 0) parity scaled
  have hq := zpow_pos (by decide : (0 : Rat) < 2) quantum
  obtain ⟨hlo, hhi⟩ := fraction_bounds scaled (scaledMagnitude_nonneg value quantum)
  obtain ⟨hleft, hright⟩ := roundedInteger_bounds mode (value.num < 0) parity scaled
  have hc : rounded = lower ∨ rounded = lower + 1 := by dsimp only [lower, rounded]; omega
  rw [roundAt_error, ← one_div_mul_eq_div, mul_left_inj' hq.ne']
  change |(rounded : Rat) - scaled| = 1 / 2 ↔ scaled - lower = 1 / 2
  change 0 ≤ scaled - lower at hlo
  change scaled - lower < 1 at hhi
  rcases hc with hc | hc <;> rw [hc]
  · rw [abs_of_nonpos (by linarith)]
    constructor <;> intro h <;> linarith
  · push_cast
    rw [abs_of_nonneg (by linarith)]
    constructor <;> intro h <;> linarith

/-- An inexact result must have discarded a positive fractional part, for any mode. -/
theorem fraction_pos_of_roundAt_ne (mode : RoundingMode) (quantum : Int) (parity : Nat → Bool)
    (value : Rat) (hinexact : roundAt mode quantum parity value ≠ value) :
    0 < scaledMagnitude value quantum - ⌊scaledMagnitude value quantum⌋₊ := by
  have hnonneg := scaledMagnitude_nonneg value quantum
  apply lt_of_le_of_ne (fraction_bounds _ hnonneg).1
  intro hz
  have heq : scaledMagnitude value quantum = (⌊scaledMagnitude value quantum⌋₊ : Rat) := by linarith
  apply hinexact
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  rw [roundAt_error]
  conv_lhs => arg 1; arg 1; rw [heq, roundedInteger_natCast]
  simp

/-- On a halfway input nearest-away selects the larger magnitude, at any quantum. -/
theorem roundAt_nearestAway_tie (quantum : Int) (parity : Nat → Bool) (value : Rat)
    (htie : scaledMagnitude value quantum - ⌊scaledMagnitude value quantum⌋₊ = 1 / 2) :
    |value| < |roundAt .nearestAway quantum parity value| := by
  rw [abs_roundAt, roundedInteger_nearestAway_tie _ _ _ htie,
    ← scaledMagnitude_mul_quantum value quantum]
  push_cast
  apply mul_lt_mul_of_pos_right _ (zpow_pos (by decide : (0 : Rat) < 2) quantum)
  linarith

/-- A halfway magnitude lies between two consecutive grid points. Nearest rounding chooses the
lower magnitude exactly when the supplied parity test accepts its coefficient. -/
theorem roundAt_nearest_tie_magnitude (quantum : Int) (parity : Nat → Bool) (value : Rat)
    (htie : scaledMagnitude value quantum - ⌊scaledMagnitude value quantum⌋₊ = 1 / 2) :
    ∃ lower : Nat, |value| = ((lower : Rat) + 1 / 2) * (2 : Rat) ^ quantum ∧
      (|roundAt .nearest quantum parity value| = (lower : Rat) * (2 : Rat) ^ quantum ↔
        parity lower = true) := by
  refine ⟨⌊scaledMagnitude value quantum⌋₊, ?_, ?_⟩
  · rw [← scaledMagnitude_mul_quantum value quantum]
    exact congrArg (· * (2 : Rat) ^ quantum) (by linarith)
  · rw [abs_roundAt, roundedInteger_nearest_tie _ _ _ htie,
      mul_left_inj' (zpow_ne_zero quantum (by decide : (2 : Rat) ≠ 0))]
    cases hparity : parity ⌊scaledMagnitude value quantum⌋₊ <;> simp

/-- At any quantum the rounded value is an integral multiple of its spacing. -/
theorem roundAt_eq_int_mul (mode : RoundingMode) (quantum : Int) (parity : Nat → Bool)
    (value : Rat) : ∃ coeff : Int, roundAt mode quantum parity value =
      (coeff : Rat) * (2 : Rat) ^ quantum := by
  let magnitude := roundedInteger mode (value.num < 0) parity (scaledMagnitude value quantum)
  refine ⟨if value.num < 0 then -(magnitude : Int) else (magnitude : Int), ?_⟩
  by_cases hneg : value.num < 0 <;> simp [roundAt, signed, magnitude, hneg]

private theorem int_grid_le {left right : Int} {unit : Rat} (hpos : 0 < unit)
    (h : (left : Rat) * unit < ((right : Rat) + 1) * unit) :
    (left : Rat) * unit ≤ (right : Rat) * unit := by
  have hlt : left < right + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h hpos.le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Int.lt_add_one_iff.mp hlt) hpos.le

/-- Every grid point of magnitude no greater than the input is bounded in magnitude by
truncation, for any rational input and integer quantum. -/
theorem roundAt_towardZero_maximal (quantum : Int) (parity : Nat → Bool) (value : Rat)
    (coeff : Int) (hle : |(coeff : Rat)| * 2 ^ quantum ≤ |value|) :
    |(coeff : Rat)| * 2 ^ quantum ≤ |roundAt .towardZero quantum parity value| := by
  have hpos := zpow_pos (by decide : (0 : Rat) < 2) quantum
  obtain ⟨chosen, heq⟩ := roundAt_eq_int_mul .towardZero quantum parity value
  have hbracket := (roundAt_towardZero quantum parity value).2
  rw [heq, abs_mul, abs_of_pos hpos] at hbracket ⊢
  have h := int_grid_le (left := |coeff|) (right := |chosen|) hpos
    (by rw [Int.cast_abs, Int.cast_abs]; linarith)
  rwa [Int.cast_abs, Int.cast_abs] at h

/-- Every grid point at or above the input bounds its upward rounding from above. -/
theorem roundAt_up_minimal (quantum : Int) (parity : Nat → Bool) (value : Rat) (coeff : Int)
    (hle : value ≤ (coeff : Rat) * 2 ^ quantum) :
    roundAt .up quantum parity value ≤ (coeff : Rat) * 2 ^ quantum := by
  obtain ⟨chosen, heq⟩ := roundAt_eq_int_mul .up quantum parity value
  have hbracket := (roundAt_up quantum parity value).2
  rw [heq] at hbracket ⊢
  exact int_grid_le (by positivity) (by linarith)

/-- Every grid point at or below the input bounds its downward rounding from below. -/
theorem roundAt_down_maximal (quantum : Int) (parity : Nat → Bool) (value : Rat) (coeff : Int)
    (hle : (coeff : Rat) * 2 ^ quantum ≤ value) :
    (coeff : Rat) * 2 ^ quantum ≤ roundAt .down quantum parity value := by
  obtain ⟨chosen, heq⟩ := roundAt_eq_int_mul .down quantum parity value
  have hbracket := (roundAt_down quantum parity value).2
  rw [heq] at hbracket ⊢
  exact int_grid_le (by positivity) (by linarith)

end RationalRounding

namespace Format

/-- All rational modes, including each stochastic word, stay within one precision quantum. -/
theorem roundFiniteRatToPrecision_error_lt_quantum (format : Format) (mode : RoundingMode)
    (value : Rat) :
    |(format.roundFiniteRatToPrecision mode value).toRat - value| <
      (2 : Rat) ^ RationalRounding.quantum format.precision format.exponentBias value := by
  rw [roundFiniteRatToPrecision_toRat]
  exact RationalRounding.roundAt_error_lt_quantum _ _ _ _

/-- Rational rounding toward positive infinity is at or above the input, within one quantum. -/
theorem roundFiniteRatToPrecision_up (format : Format) (value : Rat) :
    value ≤ (format.roundFiniteRatToPrecision .up value).toRat ∧
      (format.roundFiniteRatToPrecision .up value).toRat <
        value +
          (2 : Rat) ^ RationalRounding.quantum format.precision format.exponentBias value := by
  rw [roundFiniteRatToPrecision_toRat]
  exact RationalRounding.roundAt_up _ _ _

/-- Rational rounding toward negative infinity is at or below the input, within one quantum. -/
theorem roundFiniteRatToPrecision_down (format : Format) (value : Rat) :
    (format.roundFiniteRatToPrecision .down value).toRat ≤ value ∧
      value < (format.roundFiniteRatToPrecision .down value).toRat +
        (2 : Rat) ^ RationalRounding.quantum format.precision format.exponentBias value := by
  rw [roundFiniteRatToPrecision_toRat]
  exact RationalRounding.roundAt_down _ _ _

/-- Rational nearest-away precision rounding satisfies the half-quantum bound. -/
theorem roundFiniteRatToPrecision_nearestAway_error (format : Format) (value : Rat) :
    |(format.roundFiniteRatToPrecision .nearestAway value).toRat - value| ≤
      (2 : Rat) ^ RationalRounding.quantum format.precision format.exponentBias value / 2 := by
  rw [roundFiniteRatToPrecision_toRat]
  exact RationalRounding.roundAt_nearestAway_error _ _ _

/-- Rational nearest-even precision rounding satisfies the half-quantum bound. -/
theorem roundFiniteRatToPrecision_nearest_error (format : Format) (value : Rat) :
    |(format.roundFiniteRatToPrecision .nearest value).toRat - value| ≤
      (2 : Rat) ^ RationalRounding.quantum format.precision format.exponentBias value / 2 := by
  rw [roundFiniteRatToPrecision_toRat]
  exact RationalRounding.roundAt_nearest_error _ _ _

/-- Rational halfway selection uses the report's code parity, including precision one. -/
theorem roundFiniteRatToPrecision_nearest_tie (format : Format) (value : Rat)
    (htie :
      let q := RationalRounding.quantum format.precision format.exponentBias value
      RationalRounding.scaledMagnitude value q -
        ⌊RationalRounding.scaledMagnitude value q⌋₊ = 1 / 2) :
    let q := RationalRounding.quantum format.precision format.exponentBias value
    let lower := ⌊RationalRounding.scaledMagnitude value q⌋₊
    (format.roundFiniteRatToPrecision .nearest value).toRat =
      RationalRounding.signed (value.num < 0)
        (((if RationalRounding.codeEven format.precision format.exponentBias q lower
            then lower else lower + 1 : Nat) : Rat) * (2 : Rat) ^ q) := by
  rw [roundFiniteRatToPrecision_toRat]
  exact RationalRounding.roundAt_nearest_tie _ _ _ htie

end Format
end FloatLib.Floats.Formats.P3109
