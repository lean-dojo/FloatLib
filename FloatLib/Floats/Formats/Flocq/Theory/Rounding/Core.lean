/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Flocq.Theory.Core

/-!
# Rounding modes and a half-ULP error bound

To round a real, scale it so the last digit you keep is the units digit, round that to an
integer, and scale back. With three binary digits, `1.3` scales by `4` to `5.2`, nearest-even
gives `5`, and the result is `5/4`. This module sets up that reduction with these operators and
validity contracts:

- rounding modes `rnd : ℝ → ℤ` (floor/ceil/trunc/nearest-even),
- the validity typeclasses `ValidRnd` and `ValidRndToNearest`,
- the core rounding operator `round`,
- the standard bound `abs(round … x - x) ≤ ulp(x)/2` for round-to-nearest.

`NF` (the rounded scalar type) uses these definitions, and so does
`BinaryInterchange.Model.roundAt`, which connects generic proofs to the finite semantics of a
concrete binary descriptor.

## References

- IEEE Std 754-2019, "IEEE Standard for Floating-Point Arithmetic".
- D. Goldberg, "What Every Computer Scientist Should Know About Floating-Point Arithmetic",
  ACM Computing Surveys, 1991.
- N. J. Higham, "Accuracy and Stability of Numerical Algorithms", SIAM, 2nd ed., 2002.
- The Flocq Coq library, whose radix-parametric rounding model guides this formalization.
-/

@[expose] public section


namespace FloatLib.Floats.Formats.Flocq

variable {β : Numerics.Radix} {fexp : ℤ → ℤ} [ValidExp fexp]

/-- Round toward negative infinity (floor). -/
noncomputable def floorRound : ℝ → ℤ := fun x => ⌊x⌋

/-- Round toward positive infinity (ceiling). -/
noncomputable def ceilRound : ℝ → ℤ := fun x => ⌈x⌉

/-- Round toward zero (truncation). -/
noncomputable def truncRound : ℝ → ℤ := fun x =>
  if x < 0 then ⌈x⌉ else ⌊x⌋

/-- Toward-zero integer rounding agrees with floor on nonnegative inputs. -/
theorem truncRound_eq_floor {x : ℝ} (hx : 0 ≤ x) :
    truncRound x = floorRound x := by
  simp [truncRound, floorRound, not_lt.mpr hx]

/-- Toward-zero integer rounding agrees with ceiling on nonpositive inputs. -/
theorem truncRound_eq_ceil {x : ℝ} (hx : x ≤ 0) :
    truncRound x = ceilRound x := by
  by_cases hzero : x = 0
  · subst x
    simp [truncRound, ceilRound]
  · simp [truncRound, ceilRound, lt_of_le_of_ne hx hzero]

/-- Round to nearest, ties to even. -/
noncomputable def nearestEven : ℝ → ℤ := fun x =>
  let f := ⌊x⌋
  if x - f < 1/2 then f
  else if x - f > 1/2 then f + 1
  else if Even f then f else f + 1

/--
A monotone integer-rounding function that fixes every integer.
-/
class ValidRnd (rnd : ℝ → ℤ) : Prop where
  /-- The rounding rule preserves the order of its real inputs. -/
  monotone : ∀ x y, x ≤ y → rnd x ≤ rnd y
  /-- Every integer is fixed by the rounding rule. -/
  id : ∀ n : ℤ, rnd n = n

/-- A valid integer rounding fixes zero. -/
theorem ValidRnd.map_zero (rnd : ℝ → ℤ) [ValidRnd rnd] : rnd 0 = 0 := by
  simpa using ValidRnd.id (rnd := rnd) (0 : ℤ)

/-- A valid integer rounding sends nonnegative inputs to nonnegative integers. -/
theorem ValidRnd.nonneg (rnd : ℝ → ℤ) [ValidRnd rnd] {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rnd x := by
  simpa [ValidRnd.map_zero rnd] using ValidRnd.monotone (rnd := rnd) 0 x hx

/-- A valid integer rounding sends nonpositive inputs to nonpositive integers. -/
theorem ValidRnd.nonpos (rnd : ℝ → ℤ) [ValidRnd rnd] {x : ℝ} (hx : x ≤ 0) : rnd x ≤ 0 := by
  simpa [ValidRnd.map_zero rnd] using ValidRnd.monotone (rnd := rnd) x 0 hx

/-- A valid integer rounding never goes below an integer lower bound of its input. -/
theorem ValidRnd.le_of_intCast_le (rnd : ℝ → ℤ) [ValidRnd rnd] {n : ℤ} {x : ℝ}
    (h : (n : ℝ) ≤ x) : n ≤ rnd x := by
  simpa [ValidRnd.id (rnd := rnd) n] using ValidRnd.monotone (rnd := rnd) (n : ℝ) x h

/-- A valid integer rounding never goes above an integer upper bound of its input. -/
theorem ValidRnd.le_of_le_intCast (rnd : ℝ → ℤ) [ValidRnd rnd] {n : ℤ} {x : ℝ}
    (h : x ≤ (n : ℝ)) : rnd x ≤ n := by
  simpa [ValidRnd.id (rnd := rnd) n] using ValidRnd.monotone (rnd := rnd) x (n : ℝ) h

/--
Valid integer roundings with the half-unit error bound `|rnd x - x| ≤ 1/2` for all `x`.

Every round-to-nearest rule satisfies it, whatever its tie choice.
-/
class ValidRndToNearest (rnd : ℝ → ℤ) : Prop extends ValidRnd rnd where
  /-- Rounding changes a real input by at most one half on the integer grid. -/
  abs_sub_le_half : ∀ x : ℝ, abs ((rnd x : ℝ) - x) ≤ (2⁻¹ : ℝ)

/-- Every nearest rounding rule is a valid rounding rule. -/
add_decl_doc ValidRndToNearest.toValidRnd

/--
Round `x` to the integer grid with spacing `step`: the result is `rnd (x / step) * step`.

This fixed-scale operation is the common core of fixed-point arithmetic and affine quantization.
The caller supplies the scale here, where `round` chooses it from the magnitude of `x` through an
exponent format. The proof argument `0 < step` never enters the value. It only keeps callers to a
positive spacing, since real division is total and the same formula at zero spacing would be the
constant-zero map.
-/
noncomputable def roundAtScale (rnd : ℝ → ℤ) (step : ℝ) (_hstep : 0 < step) (x : ℝ) : ℝ :=
  (rnd (x / step) : ℝ) * step

/-- `floorRound` is a valid rounding mode: it is monotone and fixes integers. -/
instance : ValidRnd floorRound where
  monotone := fun _ _ h => Int.floor_mono h
  id := fun n => Int.floor_intCast n

/-- `ceilRound` is a valid rounding mode: it is monotone and fixes integers. -/
instance : ValidRnd ceilRound where
  monotone := fun _ _ h => Int.ceil_mono h
  id := fun n => Int.ceil_intCast n

/-- Toward-zero integer rounding is monotone and fixes integers. -/
instance : ValidRnd truncRound where
  monotone := by
    intro x y hxy
    by_cases hx : x < 0
    · by_cases hy : y < 0
      · rw [truncRound_eq_ceil hx.le, truncRound_eq_ceil hy.le]
        exact Int.ceil_mono hxy
      · rw [truncRound_eq_ceil hx.le,
            truncRound_eq_floor (le_of_not_gt hy)]
        have hleft : ceilRound x ≤ 0 := by
          unfold ceilRound
          exact Int.ceil_le.mpr (by simpa using hx.le)
        have hright : 0 ≤ floorRound y := by
          unfold floorRound
          exact Int.le_floor.mpr (by simpa using le_of_not_gt hy)
        exact hleft.trans hright
    · have hx0 : 0 ≤ x := le_of_not_gt hx
      have hy0 : 0 ≤ y := hx0.trans hxy
      rw [truncRound_eq_floor hx0, truncRound_eq_floor hy0]
      exact Int.floor_mono hxy
  id := by
    intro n
    by_cases hn : n < 0
    · simp [truncRound, hn]
    · simp [truncRound, hn]

/--
Nearest-even rounding lies between `⌊x⌋` and its successor.

This localizes the monotonicity proof to the case where two inputs have the same floor.
-/
lemma nearestEven_bounds (x : ℝ) :
    ⌊x⌋ ≤ nearestEven x ∧ nearestEven x ≤ ⌊x⌋ + 1 := by
  simp only [nearestEven]
  split_ifs <;> simp

/--
Nearest-even rounding depends only on the floor and on how the fractional part compares with
`1/2`. Two inputs with the same floor whose fractional parts fall on the same side of `1/2` round
to the same integer.
-/
theorem nearestEven_congr {x y : ℝ} (hfloor : ⌊x⌋ = ⌊y⌋)
    (hlt : x - ⌊x⌋ < 1 / 2 ↔ y - ⌊y⌋ < 1 / 2)
    (hgt : x - ⌊x⌋ > 1 / 2 ↔ y - ⌊y⌋ > 1 / 2) :
    nearestEven x = nearestEven y := by
  simp only [nearestEven]
  rw [hfloor] at hlt hgt ⊢
  grind

/--
Nearest-even rounds down when the fractional part is strictly less than `1/2`.
-/
lemma nearestEven_eq_floor_of_frac_lt_half (x : ℝ) (h : x - ⌊x⌋ < 1 / 2) :
    nearestEven x = ⌊x⌋ := by
  simp only [nearestEven, h, ite_true]

/--
Nearest-even rounds up when the fractional part is strictly greater than `1/2`.
-/
lemma nearestEven_eq_ceil_of_frac_gt_half (x : ℝ) (h : x - ⌊x⌋ > 1 / 2) :
    nearestEven x = ⌊x⌋ + 1 := by
  simp only [nearestEven]
  have h1 : ¬(x - ⌊x⌋ < 1/2) := not_lt.mpr (le_of_lt h)
  simp only [h1, ite_false, h, ite_true]

/--
Nearest-even tie-breaking: when the fractional part is `1/2` and the floor is even,
round down to the even integer.
-/
lemma nearestEven_eq_floor_of_frac_half_even (x : ℝ) (h1 : x - ⌊x⌋ = 1 / 2) (h2 : Even ⌊x⌋) :
    nearestEven x = ⌊x⌋ := by
  simp only [nearestEven]
  have h3 : ¬(x - ⌊x⌋ < 1/2) := by rw [h1]; exact lt_irrefl _
  have h4 : ¬(x - ⌊x⌋ > 1/2) := by rw [h1]; exact lt_irrefl _
  simp only [h3, h4, ite_false, h2, ite_true]

/--
Nearest-even tie-breaking: when the fractional part is `1/2` and the floor is odd,
round up to the even integer.
-/
lemma nearestEven_eq_ceil_of_frac_half_odd (x : ℝ) (h1 : x - ⌊x⌋ = 1 / 2) (h2 : ¬Even ⌊x⌋) :
    nearestEven x = ⌊x⌋ + 1 := by
  simp only [nearestEven]
  have h3 : ¬(x - ⌊x⌋ < 1/2) := by rw [h1]; exact lt_irrefl _
  have h4 : ¬(x - ⌊x⌋ > 1/2) := by rw [h1]; exact lt_irrefl _
  simp only [h3, h4, ite_false, h2, ite_false]

/-- `nearestEven` is a valid rounding mode: it is monotone and fixes integers. -/
instance : ValidRnd nearestEven where
  monotone := by
    intro x y hxy
    by_cases hfloor : ⌊x⌋ = ⌊y⌋
    · have hfrac : x - ⌊x⌋ ≤ y - ⌊y⌋ := by
        rw [hfloor]
        gcongr
      by_cases hxlt : x - ⌊x⌋ < 1 / 2
      · rw [nearestEven_eq_floor_of_frac_lt_half x hxlt, hfloor]
        exact (nearestEven_bounds y).1
      · have hxge : (1 / 2 : ℝ) ≤ x - ⌊x⌋ := le_of_not_gt hxlt
        by_cases hxgt : x - ⌊x⌋ > 1 / 2
        · have hygt : y - ⌊y⌋ > (1 / 2 : ℝ) :=
            lt_of_lt_of_le hxgt hfrac
          rw [nearestEven_eq_ceil_of_frac_gt_half x hxgt,
            nearestEven_eq_ceil_of_frac_gt_half y hygt, hfloor]
        · have hxeq : x - ⌊x⌋ = (1 / 2 : ℝ) :=
            le_antisymm (le_of_not_gt hxgt) hxge
          by_cases heven : Even ⌊x⌋
          · rw [nearestEven_eq_floor_of_frac_half_even x hxeq heven, hfloor]
            exact (nearestEven_bounds y).1
          · by_cases hygt : y - ⌊y⌋ > 1 / 2
            · rw [nearestEven_eq_ceil_of_frac_half_odd x hxeq heven,
                nearestEven_eq_ceil_of_frac_gt_half y hygt, hfloor]
            · have hyge : (1 / 2 : ℝ) ≤ y - ⌊y⌋ := by
                exact hxge.trans hfrac
              have hyeq : y - ⌊y⌋ = (1 / 2 : ℝ) :=
                le_antisymm (le_of_not_gt hygt) hyge
              have hyodd : ¬Even ⌊y⌋ := by
                rwa [← hfloor]
              rw [nearestEven_eq_ceil_of_frac_half_odd x hxeq heven,
                nearestEven_eq_ceil_of_frac_half_odd y hyeq hyodd, hfloor]
    · have hfloorlt : ⌊x⌋ < ⌊y⌋ :=
        Int.lt_iff_le_and_ne.mpr ⟨Int.floor_mono hxy, hfloor⟩
      calc
        nearestEven x ≤ ⌊x⌋ + 1 := (nearestEven_bounds x).2
        _ ≤ ⌊y⌋ := Int.add_one_le_iff.mpr hfloorlt
        _ ≤ nearestEven y := (nearestEven_bounds y).1
  id := by
    intro n
    simp [nearestEven]

/-- Mathlib's ties-up rounding goes to the integer above once the fractional part reaches 1/2. -/
private theorem round_eq_floor_add_one_of_half_le {x : ℝ} (h : 1 / 2 ≤ x - (⌊x⌋ : ℝ)) :
    round x = ⌊x⌋ + 1 := by
  have hcond : ¬2 * Int.fract x < 1 := by
    simp only [Int.fract]
    linarith
  have hxnotint : x ∉ Set.range ((↑·) : ℤ → ℝ) := by
    rintro ⟨n, rfl⟩
    norm_num at h
  rw [← (Int.ceil_eq_floor_add_one_iff_notMem x).2 hxnotint]
  simp [round, hcond]

/-- Nearest-even has the same distance from the input as Mathlib's ties-up nearest integer. -/
theorem nearestEven_abs_eq_round (x : ℝ) :
    abs ((nearestEven x : ℝ) - x) = abs ((round x : ℝ) - x) := by
  by_cases hlt : x - (⌊x⌋ : ℝ) < 1 / 2
  · have hcond : 2 * Int.fract x < 1 := by
      simp only [Int.fract]
      linarith
    rw [nearestEven_eq_floor_of_frac_lt_half x hlt]
    simp [round, hcond]
  · by_cases hgt : x - (⌊x⌋ : ℝ) > 1 / 2
    · rw [nearestEven_eq_ceil_of_frac_gt_half x hgt, round_eq_floor_add_one_of_half_le hgt.le]
    · have heq : x - (⌊x⌋ : ℝ) = 1 / 2 := by
        exact le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      by_cases heven : Even ⌊x⌋
      · rw [nearestEven_eq_floor_of_frac_half_even x heq heven,
          round_eq_floor_add_one_of_half_le heq.ge]
        have hleft : (⌊x⌋ : ℝ) - x = -(1 / 2 : ℝ) := by linarith
        have hright : ((⌊x⌋ + 1 : ℤ) : ℝ) - x = 1 / 2 := by
          push_cast
          linarith
        rw [hleft, hright]
        exact abs_neg (1 / 2)
      · rw [nearestEven_eq_ceil_of_frac_half_odd x heq heven,
          round_eq_floor_add_one_of_half_le heq.ge]

/-- Nearest-even integer rounding changes a real number by at most one half. -/
lemma nearestEven_abs_sub_le_half (x : ℝ) :
    abs ((nearestEven x : ℝ) - x) ≤ (2⁻¹ : ℝ) := by
  rw [nearestEven_abs_eq_round, abs_sub_comm]
  simpa using abs_sub_round x

/-- Nearest-even minimizes distance to the input among all integers. -/
theorem nearestEven_is_nearest_integer (x : ℝ) (n : ℤ) :
    abs ((nearestEven x : ℝ) - x) ≤ abs ((n : ℝ) - x) := by
  rw [nearestEven_abs_eq_round x, abs_sub_comm, abs_sub_comm (n : ℝ) x]
  exact round_le x n

/-- `nearestEven` satisfies the half-unit error bound `|rnd x - x| ≤ 1/2`. -/
instance : ValidRndToNearest nearestEven where
  monotone := ValidRnd.monotone (rnd := nearestEven)
  id := ValidRnd.id (rnd := nearestEven)
  abs_sub_le_half := nearestEven_abs_sub_le_half

/--
Round the scaled mantissa to an integer, then reconstruct the value at the canonical exponent
of the input.
-/
noncomputable def round (rnd : ℝ → ℤ) (x : ℝ) : ℝ :=
  toReal (β := β) { mantissa := rnd (scaledMantissa β fexp x),
                            exponent := cexp β fexp x }

/-- Rounding at `x` depends on the integer rule only through its value at the scaled mantissa. -/
theorem round_congr {rnd rnd' : ℝ → ℤ} {x : ℝ}
    (h : rnd (scaledMantissa β fexp x) = rnd' (scaledMantissa β fexp x)) :
    round (β := β) (fexp := fexp) rnd x = round (β := β) (fexp := fexp) rnd' x := by
  unfold round
  rw [h]

/-- Rounding is monotone in the integer rule, compared at the scaled mantissa. -/
theorem round_le_round_of_le {rnd rnd' : ℝ → ℤ} {x : ℝ}
    (h : rnd (scaledMantissa β fexp x) ≤ rnd' (scaledMantissa β fexp x)) :
    round (β := β) (fexp := fexp) rnd x ≤ round (β := β) (fexp := fexp) rnd' x := by
  unfold round toReal
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (bpow.nonneg β _)

/-- Every valid rounding sends zero to zero. -/
theorem round_zero (rnd : ℝ → ℤ) [ValidRnd rnd] : round (β := β) (fexp := fexp) rnd 0 = 0 := by
  simp [round, scaledMantissa, toReal, ValidRnd.map_zero rnd]

/-- The scaled mantissa is the input divided by its canonical radix power. -/
theorem scaledMantissa_eq_div (x : ℝ) :
    scaledMantissa β fexp x = x / bpow β (cexp β fexp x) := by
  simp [scaledMantissa, bpow.neg_exp, div_eq_mul_inv]

/-- The scaled mantissa of a nonnegative value is nonnegative. -/
theorem scaledMantissa_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ scaledMantissa β fexp x := by
  rw [scaledMantissa_eq_div]
  exact div_nonneg hx (bpow.nonneg β _)

/-- The scaled mantissa of a nonpositive value is nonpositive. -/
theorem scaledMantissa_nonpos {x : ℝ} (hx : x ≤ 0) : scaledMantissa β fexp x ≤ 0 := by
  rw [scaledMantissa_eq_div]
  exact div_nonpos_of_nonpos_of_nonneg hx (bpow.nonneg β _)

/--
A value in the generic format has an integral mantissa at its canonical exponent.
-/
theorem scaledMantissa_int_of_generic (x : ℝ) (hx : GenericRepresentable β fexp x) :
    ∃ n : ℤ, scaledMantissa β fexp x = n := by
  let m := ⌊scaledMantissa β fexp x⌋
  let e := cexp β fexp x
  use m
  have h_repr : x = m * bpow β e := by
    simp only [GenericRepresentable, toReal] at hx
    exact hx
  calc scaledMantissa β fexp x
    = x * bpow β (-cexp β fexp x)             := by rfl
    _ = x * bpow β (-e)                              := by rfl
    _ = (m * bpow β e) * bpow β (-e)          := by rw [h_repr]
    _ = m * (bpow β e * bpow β (-e))          := by rw [mul_assoc]
    _ = m * bpow β (e + (-e))                        := by rw [← bpow.add_exp]
    _ = m * bpow β 0                                 := by simp [add_neg_cancel]
    _ = m * 1                                               := by simp [bpow,
      Numerics.Radix.toReal]
    _ = m                                                   := by rw [mul_one]
    _ = ↑m                                                  := by simp

/--
Rounding fixes every value of the generic format.

This is the Flocq-style `round_generic` law: every valid integer rounder fixes the integral
canonical mantissa, so reconstructing the value returns the original grid point.
-/
@[simp] theorem round_preserves_generic (rnd : ℝ → ℤ) [ValidRnd rnd] (x : ℝ)
    (hx : GenericRepresentable β fexp x) :
    round (β := β) (fexp := fexp) rnd x = x := by
  simp only [round]
  obtain ⟨n, hn⟩ := scaledMantissa_int_of_generic x hx
  have h_rnd : rnd (scaledMantissa β fexp x) = n := by
    rw [hn]
    exact ValidRnd.id n
  have h_floor : n = ⌊scaledMantissa β fexp x⌋ := by
    rw [hn]
    simp only [Int.floor_intCast]
  rw [h_rnd, h_floor]
  simp only [GenericRepresentable] at hx
  exact hx.symm

/--
Multiplying the canonical scaled mantissa by its radix power reconstructs the original value.
-/
lemma scaledMantissa_mul_bpow (x : ℝ) :
    scaledMantissa β fexp x * bpow β (cexp β fexp x) = x := by
  simp only [scaledMantissa]
  rw [mul_assoc, ← bpow.add_exp]
  simp only [bpow]
  simp [Numerics.Radix.toReal, mul_one]

/-- An integral canonical scaled mantissa puts a value in the generic format. -/
theorem genericRepresentable_of_scaledMantissa_int (x : ℝ) (n : ℤ)
    (h : scaledMantissa β fexp x = n) : GenericRepresentable β fexp x := by
  unfold GenericRepresentable toReal
  calc
    x = scaledMantissa β fexp x * bpow β (cexp β fexp x) :=
      (scaledMantissa_mul_bpow (β := β) (fexp := fexp) x).symm
    _ = (n : ℝ) * bpow β (cexp β fexp x) := by rw [h]
    _ = (⌊scaledMantissa β fexp x⌋ : ℝ) *
          bpow β (cexp β fexp x) := by rw [h]; simp

/-- A value is in the generic format if and only if its canonical scaled mantissa is an integer. -/
theorem genericRepresentable_iff_scaledMantissa_int (x : ℝ) :
    GenericRepresentable β fexp x ↔ ∃ n : ℤ, scaledMantissa β fexp x = n := by
  constructor
  · exact scaledMantissa_int_of_generic (β := β) (fexp := fexp) x
  · rintro ⟨n, hn⟩
    exact genericRepresentable_of_scaledMantissa_int (β := β) (fexp := fexp) x n hn

/--
Half-ULP error bound for `round` under round-to-nearest.

This is the basic “one-step” bound used by most error propagation arguments:
`round` deviates from `x` by at most half an ulp at the chosen exponent scale.
-/
theorem error_bound_ulp (rnd : ℝ → ℤ) [ValidRndToNearest rnd] (x : ℝ) :
    abs (round (β := β) (fexp := fexp) rnd x - x) ≤ ulp β fexp x / 2 := by
  by_cases hx : x = 0
  · subst hx
    rw [round_zero, sub_self, abs_zero]
    exact div_nonneg (ulp.nonneg (β := β) (fexp := fexp) 0) (zero_le_two)
  · simp only [ulp, hx, ↓reduceIte]
    simp only [round, toReal]
    set s : ℝ := scaledMantissa β fexp x
    set e : ℤ := cexp β fexp x
    have hxrepr : s * bpow β e = x := by
      subst s e
      simpa using (scaledMantissa_mul_bpow (β := β) (fexp := fexp) x)
    rw [← hxrepr]
    rw [← sub_mul]
    rw [abs_mul]
    have hbpos : 0 < bpow β e := bpow.pos β e
    simp only [abs_of_pos hbpos, ge_iff_le]
    have h := ValidRndToNearest.abs_sub_le_half (rnd := rnd) s
    have hbnonneg : 0 ≤ bpow β e := le_of_lt hbpos
    have hmul := mul_le_mul_of_nonneg_right h hbnonneg
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, mul_right_comm] using hmul

/-- Conjugate a rounding rule by negation. -/
def negRound (rnd : ℝ → ℤ) : ℝ → ℤ := fun x => -rnd (-x)

end FloatLib.Floats.Formats.Flocq
