/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Flocq.Theory.Rounding.Core

/-!
# Nearest Rounding with a Tie Choice

`nearestChoice chooseUp` rounds to a nearest integer, and only a tie needs a decision. At the
midpoint between `f` and `f + 1`, `chooseUp f` says which one to take. Nearest-even chooses up
when `f` is odd, so `3.5` goes to `4`. This is the native Lean counterpart of Flocq's
`Znearest choice`, and `nearestAwayChoice` is the tie rule of IEEE 754-2019 roundTiesToAway.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Flocq

/-- Round to a nearest integer, resolving a midpoint according to its lower integer. -/
noncomputable def nearestChoice (chooseUp : ℤ → Bool) (x : ℝ) : ℤ :=
  let f := ⌊x⌋
  if Int.fract x < 1 / 2 then f
  else if Int.fract x > 1 / 2 then f + 1
  else if chooseUp f then f + 1 else f

/-- Choice-based nearest rounding always selects floor or ceiling. -/
theorem nearestChoice_eq_floor_or_ceil (chooseUp : ℤ → Bool) (x : ℝ) :
    nearestChoice chooseUp x = ⌊x⌋ ∨ nearestChoice chooseUp x = ⌈x⌉ := by
  by_cases hxInt : x ∈ Set.range ((↑·) : ℤ → ℝ)
  · obtain ⟨n, rfl⟩ := hxInt
    simp [nearestChoice]
  · have hceil : ⌈x⌉ = ⌊x⌋ + 1 := (Int.ceil_eq_floor_add_one_iff_notMem x).2 hxInt
    rw [hceil]
    simp only [nearestChoice]
    split_ifs <;> simp

/-- Choice-based nearest rounding lies between floor and floor plus one. -/
theorem nearestChoice_bounds (chooseUp : ℤ → Bool) (x : ℝ) :
    ⌊x⌋ ≤ nearestChoice chooseUp x ∧ nearestChoice chooseUp x ≤ ⌊x⌋ + 1 := by
  simp only [nearestChoice]
  split_ifs <;> constructor <;> omega

/-- Choice-based nearest rounding fixes integers. -/
@[simp] theorem nearestChoice_intCast (chooseUp : ℤ → Bool) (n : ℤ) :
    nearestChoice chooseUp (n : ℝ) = n := by
  simp [nearestChoice]

/-- Every tie choice has absolute error at most one half. -/
theorem nearestChoice_abs_sub_le_half (chooseUp : ℤ → Bool) (x : ℝ) :
    abs ((nearestChoice chooseUp x : ℝ) - x) ≤ (1 / 2 : ℝ) := by
  unfold nearestChoice
  dsimp only
  split_ifs with hlt hgt hchoice
  · have hdiff : (⌊x⌋ : ℝ) - x = -Int.fract x := by
      rw [Int.fract]
      ring
    rw [hdiff, abs_neg, abs_of_nonneg (Int.fract_nonneg x)]
    exact hlt.le
  · have hdiff : (⌊x⌋ : ℝ) + 1 - x = 1 - Int.fract x := by
      rw [Int.fract]
      ring
    norm_num only [Int.cast_add, Int.cast_one]
    rw [hdiff, abs_of_nonneg (by linarith [Int.fract_lt_one x])]
    linarith
  · have heq : Int.fract x = 1 / 2 := by linarith
    have hdiff : (⌊x⌋ : ℝ) + 1 - x = 1 - Int.fract x := by
      rw [Int.fract]
      ring
    norm_num only [Int.cast_add, Int.cast_one]
    rw [hdiff, heq]
    norm_num
  · have heq : Int.fract x = 1 / 2 := by linarith
    have hdiff : (⌊x⌋ : ℝ) - x = -Int.fract x := by
      rw [Int.fract]
      ring
    rw [hdiff, heq]
    norm_num

/-- Choice-based nearest rounding is monotone. -/
theorem nearestChoice_mono (chooseUp : ℤ → Bool) {x y : ℝ} (hxy : x ≤ y) :
    nearestChoice chooseUp x ≤ nearestChoice chooseUp y := by
  let rx := nearestChoice chooseUp x
  let ry := nearestChoice chooseUp y
  by_contra hnot
  have hryx : ry < rx := lt_of_not_ge hnot
  have hstep : ry + 1 ≤ rx := Int.add_one_le_iff.mpr hryx
  have hstepR : (ry : ℝ) + 1 ≤ (rx : ℝ) := by exact_mod_cast hstep
  have hxerr := abs_le.mp (nearestChoice_abs_sub_le_half chooseUp x)
  have hyerr := abs_le.mp (nearestChoice_abs_sub_le_half chooseUp y)
  have hxeq : x = y := by linarith
  subst y
  exact (lt_irrefl rx) hryx

/-- Every tie-choice nearest mode is a valid nearest rounding mode. -/
instance nearestChoiceValid (chooseUp : ℤ → Bool) :
    ValidRndToNearest (nearestChoice chooseUp) where
  monotone := fun _ _ h => nearestChoice_mono chooseUp h
  id := nearestChoice_intCast chooseUp
  abs_sub_le_half := by
    intro x
    have hhalf : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
    rw [← hhalf]
    exact nearestChoice_abs_sub_le_half chooseUp x

/--
Tie choice of rounding to nearest with ties away from zero.

A midpoint `f + 1/2` above a nonnegative integer `f` is positive and goes up to `f + 1`. A
midpoint above a negative integer is negative and stays at `f`. Either way the tie goes to the
neighbor of larger magnitude.
-/
def nearestAwayChoice (f : ℤ) : Bool :=
  decide (0 ≤ f)

/-- Tie decision for nearest-even rounding: increment if and only if the lower integer is odd. -/
def nearestEvenChoice (m : ℤ) : Bool := decide (¬Even m)

/-- Choice-based nearest rounding with the parity decision is FloatLib's nearest-even mode. -/
theorem nearestChoice_even_eq (x : ℝ) :
    nearestChoice nearestEvenChoice x = nearestEven x := by
  simp only [nearestChoice, nearestEven, nearestEvenChoice]
  rw [Int.fract]
  split
  · rfl
  · split
    · rfl
    · by_cases heven : Even ⌊x⌋
      · simp [heven]
      · simp [heven]

/-- Conjugating nearest rounding by negation mirrors its tie choice. -/
theorem negRound_nearestChoice (chooseUp : ℤ → Bool) :
    negRound (nearestChoice chooseUp) = nearestChoice (fun f => !chooseUp (-f - 1)) := by
  funext x
  by_cases hint : x ∈ Set.range ((↑·) : ℤ → ℝ)
  · obtain ⟨n, rfl⟩ := hint
    have hneg : nearestChoice chooseUp (-(n : ℝ)) = -n := by
      simpa using nearestChoice_intCast chooseUp (-n)
    simp [negRound, hneg]
  · have hceil : ⌈x⌉ = ⌊x⌋ + 1 := (Int.ceil_eq_floor_add_one_iff_notMem x).2 hint
    have hfloorNeg : ⌊-x⌋ = -⌊x⌋ - 1 := by
      rw [Int.floor_neg, hceil]
      omega
    have hfract : Int.fract x ≠ 0 := by
      intro hzero
      apply hint
      refine ⟨⌊x⌋, ?_⟩
      change ((⌊x⌋ : ℤ) : ℝ) = x
      linarith [Int.floor_add_fract x]
    have hfractNeg : Int.fract (-x) = 1 - Int.fract x := Int.fract_neg hfract
    simp only [negRound, nearestChoice, hfloorNeg, hfractNeg]
    split_ifs <;> first
      | omega
      | (exfalso; linarith)
      | simp_all

/-- Nearest rounding with ties away from zero commutes with negation. -/
theorem negRound_nearestChoice_tieAway :
    negRound (nearestChoice nearestAwayChoice) = nearestChoice nearestAwayChoice := by
  rw [negRound_nearestChoice]
  congr 1
  funext f
  simp only [nearestAwayChoice]
  by_cases hf : 0 ≤ f <;>
    simp only [Int.sub_nonneg, hf, decide_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, not_le, decide_false, Bool.not_false, decide_eq_true_eq] <;> omega

/-- Nearest-even integer rounding commutes with negation. -/
theorem negRound_nearestEven : negRound nearestEven = nearestEven := by
  have heven : nearestEven = nearestChoice nearestEvenChoice :=
    funext fun x => (nearestChoice_even_eq x).symm
  rw [heven, negRound_nearestChoice]
  congr 1
  funext f
  by_cases hf : Even f <;> simp [nearestEvenChoice, hf]

end FloatLib.Floats.Formats.Flocq
