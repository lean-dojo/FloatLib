/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.MixedError.Attribute
public import FloatLib.Numerics.Quantization.Saturating

/-!
# Block dot products with a shared alignment window

Many dot-product units do not round after every addition. They form the exact products, align
them all to the largest exponent among them, keep a window of `w` bits below that exponent in
each product (truncating toward zero), add the truncated products exactly, and round the sum once
to the output format. Matrix-multiply units of GPUs and other accelerators, block floating-point
and microscaling dot products, and fixed-point accumulators of DSPs all work this way, with
different window widths.

`BlockDot.truncate q x` truncates `x` toward zero to a multiple of `2 ^ q`. It misses by at most
`2 ^ q` (`BlockDot.abs_truncate_sub_le`) and fixes the multiples of `2 ^ q`.
`BlockDot.windowExp lo ps` is the largest binary exponent `Int.log 2 |p|` of a nonzero product, or
the floor `lo` when that is larger.
`BlockDot.sum w lo ps` truncates every product to the grid `2 ^ (windowExp lo ps + 1 - w)`, so the
largest product keeps `w` bits, and adds the results exactly. With every product of magnitude at
most `B` it is within `n * max (2 ^ lo) B * 2 ^ (1 - w)` of the exact sum of `n` products
(`BlockDot.abs_sum_sub_le`), and it is exact when every product is a multiple of the window's
least significant bit (`BlockDot.sum_eq_sum_of_forall`).

`blockDot fmt xs ys w lo mode` rounds that sum once in the attribute `mode`, and
`abs_blockDot_sub_le` bounds its distance to the exact dot product: the window error plus one
rounding of the attribute (`abs_roundAt_sub_le_mode`). The option `saturate` clamps the rounded
result to `[0, 1]`, as accelerators do for normalized outputs, with the library's one clamp
`Numerics.Quantization.Saturating.clamp 0 1`; it never
moves the result further from an exact dot product inside `[0, 1]`
(`abs_blockDot_saturate_sub_le`).
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

open FloatLib.Numerics

namespace BlockDot

/-- Truncation of `x` toward zero to a multiple of `2 ^ q`: the value that a fixed-point
accumulator with least significant bit `2 ^ q` keeps of `x` when it drops the lower bits of the
magnitude. -/
noncomputable def truncate (q : ℤ) (x : ℝ) : ℝ :=
  (if 0 ≤ x then (⌊x / 2 ^ q⌋ : ℝ) else ⌈x / 2 ^ q⌉) * 2 ^ q

/-- Truncation toward zero to a multiple of `2 ^ q` misses by at most `2 ^ q`. -/
theorem abs_truncate_sub_le (q : ℤ) (x : ℝ) : |truncate q x - x| ≤ 2 ^ q := by
  have hq : (0 : ℝ) < 2 ^ q := zpow_pos two_pos q
  have hint : |(if 0 ≤ x then (⌊x / 2 ^ q⌋ : ℝ) else ⌈x / 2 ^ q⌉) - x / 2 ^ q| ≤ 1 := by
    split_ifs
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      linarith [Int.lt_floor_add_one (x / 2 ^ q)]
    · rw [abs_of_nonneg (sub_nonneg.mpr (Int.le_ceil _))]
      linarith [Int.ceil_lt_add_one (x / 2 ^ q)]
  have he : truncate q x - x =
      ((if 0 ≤ x then (⌊x / 2 ^ q⌋ : ℝ) else ⌈x / 2 ^ q⌉) - x / 2 ^ q) * 2 ^ q := by
    rw [truncate, sub_mul, div_mul_cancel₀ x hq.ne']
  rw [he, abs_mul, abs_of_pos hq]
  exact (mul_le_mul_of_nonneg_right hint hq.le).trans_eq (one_mul _)

/-- Truncation to a multiple of `2 ^ q` fixes the multiples of `2 ^ q`. -/
theorem truncate_intCast_mul (q m : ℤ) : truncate q (m * 2 ^ q) = m * 2 ^ q := by
  have hm : (m * 2 ^ q : ℝ) / 2 ^ q = m := mul_div_cancel_right₀ _ (zpow_pos two_pos q).ne'
  simp only [truncate, hm, Int.floor_intCast, Int.ceil_intCast, ite_self]

/-- The window exponent of a block of products: the largest binary exponent `Int.log 2 |p|` of a
nonzero product `p`, or the floor `lo` when that is larger. The floor models units whose window
never goes below a fixed exponent, and it is the exponent of a block whose products are all
zero. -/
noncomputable def windowExp (lo : ℤ) (ps : List ℝ) : ℤ :=
  ps.foldr (fun p e => if p = 0 then e else max (Int.log 2 |p|) e) lo

/-- The window exponent of a block whose products have magnitude at most `B` is at most the
larger of `B` and `2 ^ lo`. -/
theorem zpow_windowExp_le {lo : ℤ} {ps : List ℝ} {B : ℝ} (hB : ∀ p ∈ ps, |p| ≤ B) :
    (2 : ℝ) ^ windowExp lo ps ≤ max (2 ^ lo) B := by
  induction ps with
  | nil => exact le_max_left _ _
  | cons p ps ih =>
    have ih' := ih fun r hr => hB r (List.mem_cons_of_mem _ hr)
    simp only [windowExp, List.foldr_cons] at ih' ⊢
    split_ifs with hp
    · exact ih'
    · rcases le_total (Int.log 2 |p|) (ps.foldr (fun p e => if p = 0 then e else
        max (Int.log 2 |p|) e) lo) with h | h
      · rwa [max_eq_right h]
      · rw [max_eq_left h]
        have hlog : (2 : ℝ) ^ Int.log 2 |p| ≤ |p| := by
          exact_mod_cast Int.zpow_log_le_self (b := 2) one_lt_two (abs_pos.mpr hp)
        exact (hlog.trans (hB p List.mem_cons_self)).trans (le_max_right _ _)

/-- Truncating each of `n` reals to a multiple of `2 ^ q` changes their sum by at most
`n * 2 ^ q`. -/
theorem abs_sum_truncate_sub_le (q : ℤ) (ps : List ℝ) :
    |(ps.map (truncate q)).sum - ps.sum| ≤ ps.length * 2 ^ q := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc |truncate q p + (ps.map (truncate q)).sum - (p + ps.sum)|
        = |(truncate q p - p) + ((ps.map (truncate q)).sum - ps.sum)| := by ring_nf
      _ ≤ |truncate q p - p| + |(ps.map (truncate q)).sum - ps.sum| := abs_add_le _ _
      _ ≤ 2 ^ q + ps.length * 2 ^ q := add_le_add (abs_truncate_sub_le q p) ih
      _ = (ps.length + 1) * 2 ^ q := by ring

/-- The sum of a block of products with a `w`-bit window: every product is truncated toward zero
to a multiple of `2 ^ (windowExp lo ps + 1 - w)`, so that the largest product keeps `w` bits, and
the truncated products are added exactly. -/
noncomputable def sum (w : ℕ) (lo : ℤ) (ps : List ℝ) : ℝ :=
  (ps.map (truncate (windowExp lo ps + 1 - w))).sum

/-- A block sum with a `w`-bit window of `n` products of magnitude at most `B` is within
`n * max (2 ^ lo) B * 2 ^ (1 - w)` of the exact sum. -/
theorem abs_sum_sub_le (w : ℕ) (lo : ℤ) {ps : List ℝ} {B : ℝ} (hB : ∀ p ∈ ps, |p| ≤ B) :
    |sum w lo ps - ps.sum| ≤ ps.length * (max (2 ^ lo) B * 2 ^ (1 - (w : ℤ))) := by
  refine (abs_sum_truncate_sub_le _ ps).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [show windowExp lo ps + 1 - (w : ℤ) = windowExp lo ps + (1 - w) by ring,
    zpow_add₀ two_ne_zero]
  exact mul_le_mul_of_nonneg_right (zpow_windowExp_le hB) (zpow_pos two_pos _).le

/-- A block sum is exact when every product is a multiple of the window's least significant bit,
for example when the window is wide enough to hold every product. -/
theorem sum_eq_sum_of_forall {w : ℕ} {lo : ℤ} {ps : List ℝ}
    (h : ∀ p ∈ ps, ∃ m : ℤ, p = m * 2 ^ (windowExp lo ps + 1 - w)) : sum w lo ps = ps.sum := by
  rw [sum]
  conv_rhs => rw [← List.map_id ps]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨m, rfl⟩ := h p hp
  exact truncate_intCast_mul _ _

end BlockDot

/-- The block dot product of `xs` and `ys` in the format `fmt`: the exact products are aligned to
the largest exponent among them (or the floor `lo`), truncated toward zero to a window of `w`
bits, added exactly, and the sum is rounded once in the attribute `mode`. With `saturate` the
rounded result is clamped to `[0, 1]`. It is the arithmetic of matrix-multiply units, block
floating-point and microscaling dot products, and fixed-point accumulators, for any window width
and output format. -/
noncomputable def blockDot (fmt : FloatFormat) (xs ys : List ℝ) (w : ℕ) (lo : ℤ)
    (mode : IEEERoundingMode := .nearest) (saturate : Bool := false) : ℝ :=
  let r := roundAt fmt (BlockDot.sum w lo (List.zipWith (· * ·) xs ys)) mode
  if saturate then Quantization.Saturating.clamp 0 1 r else r

/-- A block dot product of `n` products of magnitude at most `B` with a `w`-bit window is within
the window error `δ = n * max (2 ^ lo) B * 2 ^ (1 - w)` and one rounding of the attribute `mode`
of the exact dot product. -/
theorem abs_blockDot_sub_le (fmt : FloatFormat) {xs ys : List ℝ} (w : ℕ) (lo : ℤ)
    (mode : IEEERoundingMode) {B : ℝ} (hB : ∀ p ∈ List.zipWith (· * ·) xs ys, |p| ≤ B) :
    let δ := (List.zipWith (· * ·) xs ys).length * (max (2 ^ lo) B * 2 ^ (1 - (w : ℤ)))
    |blockDot fmt xs ys w lo mode - (List.zipWith (· * ·) xs ys).sum| ≤
      unitRoundoffIn fmt mode * (|(List.zipWith (· * ·) xs ys).sum| + δ) +
        underflowErrorIn fmt mode + δ := by
  intro δ
  set ps := List.zipWith (· * ·) xs ys
  set t := BlockDot.sum w lo ps
  have hs : |t - ps.sum| ≤ δ := BlockDot.abs_sum_sub_le w lo hB
  have hr := abs_roundAt_sub_le_mode fmt t mode
  have ht : |t| ≤ |ps.sum| + δ := by
    have := abs_sub_abs_le_abs_sub t ps.sum
    linarith
  have hu : unitRoundoffIn fmt mode * |t| ≤ unitRoundoffIn fmt mode * (|ps.sum| + δ) :=
    mul_le_mul_of_nonneg_left ht (unitRoundoffIn_pos fmt mode).le
  have htri : |roundAt fmt t mode - ps.sum| ≤ |roundAt fmt t mode - t| + |t - ps.sum| := by
    simpa using abs_add_le (roundAt fmt t mode - t) (t - ps.sum)
  change |roundAt fmt t mode - ps.sum| ≤ _
  linarith

/-- Saturating a block dot product to `[0, 1]` keeps the bound of `abs_blockDot_sub_le` when the
exact dot product lies in `[0, 1]`. -/
theorem abs_blockDot_saturate_sub_le (fmt : FloatFormat) {xs ys : List ℝ} (w : ℕ) (lo : ℤ)
    (mode : IEEERoundingMode) {B : ℝ} (hB : ∀ p ∈ List.zipWith (· * ·) xs ys, |p| ≤ B)
    (hexact : (List.zipWith (· * ·) xs ys).sum ∈ Set.Icc 0 1) :
    let δ := (List.zipWith (· * ·) xs ys).length * (max (2 ^ lo) B * 2 ^ (1 - (w : ℤ)))
    |blockDot fmt xs ys w lo mode (saturate := true) - (List.zipWith (· * ·) xs ys).sum| ≤
      unitRoundoffIn fmt mode * (|(List.zipWith (· * ·) xs ys).sum| + δ) +
        underflowErrorIn fmt mode + δ := by
  intro δ
  refine le_trans ?_ (abs_blockDot_sub_le fmt w lo mode hB)
  conv_lhs => rw [← Quantization.Saturating.clamp_eq_self hexact.1 hexact.2]
  exact Quantization.Saturating.abs_clamp_sub_clamp_le _ _ _ _

end FloatLib.Floats.Formats.BinaryInterchange.Model
