/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import FloatLib.Floats.Formats.DecimalInterchange.Algebraic.Root.Runtime
public import FloatLib.Floats.Formats.DecimalInterchange.Projection.ScaleProof
public import FloatLib.Numerics.Exact.RationalLogarithm

/-!
# Decimal coefficient range for arbitrary integer-degree roots

Before a root can be rounded, the rounder has to pick the grid its coefficient lives on. Dividing
the integer decimal logarithm of the scaled radicand by the degree gives that grid. We prove it is
large enough for the root to fit the precision, keeps a full leading digit above the subnormal
range, and is the smallest grid that works. The argument uses exact powers and holds in any format.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange

/-- `rootLeading` is the decimal exponent of the leading digit of the radicand on the scale of
the least quantum, `Nat.log 10 ⌊x / 10 ^ (degree × minQuantum)⌋₊`. -/
theorem rootLeading_eq (f : Format) (degree : Nat) (x : ℚ) :
    rootLeading f degree x = Nat.log 10 ⌊x / (10 : ℚ) ^ ((degree : Int) * f.minQuantum)⌋₊ := by
  have hpow : (0 : ℚ) < (10 : ℚ) ^ ((degree : Int) * f.minQuantum) := zpow_pos (by norm_num) _
  unfold rootLeading
  split_ifs with hx
  · have hy : 0 < x / (10 : ℚ) ^ ((degree : Int) * f.minQuantum) := div_pos hx hpow
    have hlog := Numerics.RationalBinary.log_div_zpow (K := ℚ) (by norm_num : 1 < 10) hx
      ((degree : Int) * f.minQuantum)
    rw [Nat.cast_ofNat] at hlog
    rw [← hlog]
    rcases le_or_gt 1 (x / (10 : ℚ) ^ ((degree : Int) * f.minQuantum)) with h1 | h1
    · rw [Int.log_of_one_le_right 10 h1]
      simp
    · rw [Nat.floor_eq_zero.mpr h1, Nat.log_zero_right]
      have hneg := (Int.lt_zpow_iff_log_lt (b := 10) (x := 0) (by norm_num) hy).mp
        (by simpa using h1)
      omega
  · have hle : x / (10 : ℚ) ^ ((degree : Int) * f.minQuantum) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_lt.mp hx) hpow.le
    rw [Nat.floor_eq_zero.mpr (hle.trans_lt one_pos), Nat.log_zero_right]

/-- The root grid is the least quantum plus the grid shift of the radicand on the scale of the
least quantum. -/
theorem rootQuantum_eq (f : Format) (degree : Nat) (x : ℚ) :
    rootQuantum f degree x = f.minQuantum +
      (rootScaleShift f.precision degree (x / (10 : ℚ) ^ ((degree : Int) * f.minQuantum)) :
        Int) := by
  rw [rootQuantum, rootLeading_eq, rootScaleShift]

/-- `rootTiny` decides whether the radicand lies below the `degree`-th power of the least normal
magnitude. -/
theorem rootTiny_eq (f : Format) (degree : Nat) (x : ℚ) :
    rootTiny f degree x = decide (x < f.minNormal ^ degree) := by
  obtain ⟨k, hk⟩ : ∃ k, f.precision = k + 1 :=
    ⟨f.precision - 1, by have := f.precision_pos; omega⟩
  have hnormal : f.minNormal ^ degree =
      (10 : ℚ) ^ ((degree : Int) * ((f.precision : Int) - 1 + f.minQuantum)) := by
    rw [Format.minNormal, hk, Nat.add_sub_cancel, mul_pow, ← pow_mul,
      ← zpow_natCast (10 : ℚ) (k * degree), ← zpow_natCast ((10 : ℚ) ^ f.minQuantum) degree,
      ← zpow_mul, ← zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0)]
    congr 1
    push_cast
    ring
  unfold rootTiny
  rw [hnormal]
  by_cases hx : 0 < x
  · have h := Int.lt_zpow_iff_log_lt (b := 10) (R := ℚ) (by norm_num)
      (x := (degree : Int) * ((f.precision : Int) - 1 + f.minQuantum)) hx
    rw [Nat.cast_ofNat] at h
    simp only [hx, decide_true, Bool.not_true, Bool.false_or, h]
  · have hlt : x < (10 : ℚ) ^ ((degree : Int) * ((f.precision : Int) - 1 + f.minQuantum)) :=
      (not_lt.mp hx).trans_lt (zpow_pos (by norm_num) _)
    simp [hx, hlt]

/-- The root grid shift is large enough: a scaled radicand is below `10 ^ (degree * (p + shift))`,
so its root has at most `p` digits after the shift. -/
theorem rootScaleShift_upper (p : Nat) {degree : Nat} (hn : 0 < degree) (x : ℚ) :
    x < (10 : ℚ) ^ (degree * (p + rootScaleShift p degree x)) := by
  rcases lt_or_ge x 0 with hx | hx
  · exact hx.trans (pow_pos (by norm_num) _)
  apply (lt_ten_pow_log_floor_succ hx).trans_le
  apply pow_le_pow_right₀ (by norm_num)
  have hd := Nat.lt_mul_div_succ (Nat.log 10 ⌊x⌋₊) hn
  have hp : Nat.log 10 ⌊x⌋₊ / degree + 1 ≤ p + rootScaleShift p degree x := by
    unfold rootScaleShift
    omega
  exact (Nat.succ_le_of_lt hd).trans (Nat.mul_le_mul_left degree hp)

/-- A nonzero root grid shift keeps a full leading digit: the scaled radicand is at least
`10 ^ (degree * (p + shift - 1))`. -/
theorem rootScaleShift_lower {p degree : Nat} (hp : 0 < p) {x : ℚ}
    (hk : 0 < rootScaleShift p degree x) :
    (10 : ℚ) ^ (degree * (p + rootScaleShift p degree x - 1)) ≤ x := by
  have hm : p + rootScaleShift p degree x - 1 = Nat.log 10 ⌊x⌋₊ / degree := by
    unfold rootScaleShift at hk ⊢
    generalize Nat.log 10 ⌊x⌋₊ / degree = m at hk ⊢
    omega
  have hz : ⌊x⌋₊ ≠ 0 := by
    intro hz
    simp only [rootScaleShift, hz, Nat.log_zero_right, Nat.zero_div] at hk
    omega
  have hx : 0 ≤ x := zero_le_one.trans (Nat.floor_pos.mp (Nat.pos_of_ne_zero hz))
  have hlog : degree * (p + rootScaleShift p degree x - 1) ≤ Nat.log 10 ⌊x⌋₊ := by
    rw [hm]
    exact Nat.mul_div_le _ _
  have hpow : (10 : ℚ) ^ (Nat.log 10 ⌊x⌋₊) ≤ (⌊x⌋₊ : ℚ) := by
    exact_mod_cast Nat.pow_log_le_self 10 hz
  exact ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 10) hlog).trans hpow).trans
    (Nat.floor_le hx)

/-- A radicand that fits `degree * (p + k)` digits bounds the root grid shift by `k`. -/
theorem rootScaleShift_le_of_lt {p degree k : Nat} (hp : 0 < p) (hn : 0 < degree) {x : ℚ}
    (hx : 0 ≤ x) (h : x < (10 : ℚ) ^ (degree * (p + k))) : rootScaleShift p degree x ≤ k := by
  have hl := log_floor_lt_of_lt (Nat.mul_pos hn (by omega)) hx h
  have hd : Nat.log 10 ⌊x⌋₊ / degree < p + k :=
    (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [Nat.mul_comm] at hl)
  unfold rootScaleShift
  omega

/-- The root grid is never finer than the format's least quantum. -/
theorem rootQuantum_ge_min (f : Format) (degree : Nat) (x : ℚ) :
    f.minQuantum ≤ rootQuantum f degree x := by
  unfold rootQuantum
  omega

/-- Scaling by the root grid divides by the least-quantum scale and then by `10 ^ (degree * k)`,
where `k` is the grid shift. -/
private theorem div_rootQuantum_eq (f : Format) (degree : Nat) (x : ℚ) :
    x / (10 : ℚ) ^ ((degree : Int) * rootQuantum f degree x) =
      x / (10 : ℚ) ^ ((degree : Int) * f.minQuantum) /
        (10 : ℚ) ^ (degree * rootScaleShift f.precision degree
          (x / (10 : ℚ) ^ ((degree : Int) * f.minQuantum))) := by
  rw [rootQuantum_eq, mul_add, ← Nat.cast_mul, zpow_add₀ (by norm_num), zpow_natCast, div_div]

/-- The scaled radicand is strictly below the power of the coefficient bound. -/
theorem div_rootQuantum_lt (f : Format) {degree : Nat} (hn : 0 < degree) (x : ℚ) :
    x / (10 : ℚ) ^ ((degree : Int) * rootQuantum f degree x) <
      (f.coefficientBound : ℚ) ^ degree := by
  rw [div_rootQuantum_eq, div_lt_iff₀ (pow_pos (by norm_num) _), Format.coefficientBound_eq,
    Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add, Nat.mul_comm f.precision, ← Nat.mul_add]
  exact rootScaleShift_upper f.precision hn _

/-- The selected root grid is the smallest grid on which the root fits the precision: any quantum
`q` at least the least quantum with `x < coefficientBound ^ degree * 10 ^ (degree * q)` is at least
the selected one. -/
theorem rootQuantum_le (f : Format) {degree : Nat} (hn : 0 < degree) {x : ℚ} (hx : 0 ≤ x)
    {q : Int} (hq : f.minQuantum ≤ q)
    (hfit : x < (f.coefficientBound : ℚ) ^ degree * (10 : ℚ) ^ ((degree : Int) * q)) :
    rootQuantum f degree x ≤ q := by
  let k := (q - f.minQuantum).toNat
  have hk : f.minQuantum + (k : Int) = q := by omega
  have hu : 0 < (10 : ℚ) ^ ((degree : Int) * f.minQuantum) := zpow_pos (by norm_num) _
  have hscaled : x / (10 : ℚ) ^ ((degree : Int) * f.minQuantum) <
      (10 : ℚ) ^ (degree * (f.precision + k)) := by
    rw [← hk, mul_add, ← Nat.cast_mul, zpow_add₀ (by norm_num), zpow_natCast,
      Format.coefficientBound_eq, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] at hfit
    rw [div_lt_iff₀ hu, Nat.mul_add, pow_add, Nat.mul_comm degree f.precision]
    linarith
  have h := rootScaleShift_le_of_lt f.precision_pos hn (div_nonneg hx hu.le) hscaled
  rw [rootQuantum_eq]
  omega

/-- The grid for an exact positive-degree root is no coarser than any valid representation
of its magnitude. -/
theorem rootQuantum_le_of_valid (f : Format) {degree : Nat} (hn : degree ≠ 0)
    {s : Bool} {c : Nat} {q : Int} (hvalid : (Datum.finite s c q).Valid f) :
    rootQuantum f degree (((c : ℚ) * (10 : ℚ) ^ q) ^ degree) ≤ q := by
  obtain ⟨hc, hmin, _⟩ := (Datum.valid_quantum_iff ..).mp hvalid
  have hpos : 0 < (10 : ℚ) ^ q := zpow_pos (by norm_num) _
  have hmag := mul_nonneg (Nat.cast_nonneg (α := ℚ) c) hpos.le
  refine rootQuantum_le f (Nat.pos_of_ne_zero hn) (pow_nonneg hmag _) hmin ?_
  rw [mul_comm (degree : Int) q, zpow_mul, zpow_natCast, ← mul_pow]
  exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_right (by exact_mod_cast hc) hpos) hmag hn

/-- Above the subnormal grid, the scaled radicand is at least the `degree`-th power of a full
leading digit. -/
theorem payloadBound_pow_le_div_rootQuantum (f : Format) {degree : Nat} {x : ℚ}
    (hq : f.minQuantum < rootQuantum f degree x) :
    (f.payloadBound : ℚ) ^ degree ≤
      x / (10 : ℚ) ^ ((degree : Int) * rootQuantum f degree x) := by
  let k := rootScaleShift f.precision degree
    (x / (10 : ℚ) ^ ((degree : Int) * f.minQuantum))
  have hk : 0 < k := by rw [rootQuantum_eq] at hq; omega
  have hp := f.precision_pos
  have he : degree * (f.precision + k - 1) = (f.precision - 1) * degree + degree * k := by
    rw [show f.precision + k - 1 = (f.precision - 1) + k by omega, Nat.mul_add,
      Nat.mul_comm degree]
  have h := rootScaleShift_lower hp hk
  rw [he, pow_add, pow_mul] at h
  rw [div_rootQuantum_eq, f.payloadBound_eq, Nat.cast_pow, Nat.cast_ofNat,
    le_div_iff₀ (pow_pos (by norm_num) _)]
  exact h

end FloatLib.Floats.Formats.DecimalInterchange
