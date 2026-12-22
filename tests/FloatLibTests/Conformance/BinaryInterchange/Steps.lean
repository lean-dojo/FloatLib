/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.BlockDot
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Steps
public import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
public import FloatLib.Numerics.ApproxError

/-!
# Step distance, approximate results and block dot products

The examples check `Model.WithinSteps` on binary32 words next to `1` and next to the zeros, which
count as one word from one step on, instantiate the format-generic `Numerics.ApproxError` relation
with `Model.WithinSteps` as its step relation, and apply the bounds of `blockDot` with and without
saturation to `[0, 1]`.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.Steps

open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics

/-- `1` in binary32. -/
private abbrev one : Model .binary32 := Model.ofNatBits 0x3f800000

/-! ## Steps -/

example : (Model.nextUp^[2] one).toNatBits = 0x3f800002 := by decide +kernel

example : Model.WithinSteps 2 one (Model.nextUp^[2] one) :=
  Model.withinSteps_iterate_nextUp 2 one

example : Model.WithinSteps 3 (Model.nextUp^[2] one) one :=
  ((Model.withinSteps_iterate_nextUp 2 one).symm).mono (by norm_num)

/-- From one step on the two zeros count as one word: `+0` is within one step of the negative least
subnormal, whose `nextUp` is `-0`. -/
example : Model.WithinSteps 1 (Model.posZero .binary32) (Model.negMinSubnormal _) :=
  Or.inr ⟨one_pos, 1, le_rfl, Or.inr (Or.inr ⟨by decide +kernel, by decide +kernel⟩)⟩

/-- Two finite words two steps apart are at most two ulps apart, in every IEEE format. -/
example {fmt : FloatFormat} (hfmt : fmt.isIEEE = true) {x y : Model fmt}
    (h : Model.WithinSteps 2 x y) (hx : Model.isFinite x = true) (hy : Model.isFinite y = true) :
    |Model.toReal y - Model.toReal x| ≤
      2 * max (Model.ulpAt fmt (Model.toReal x)) (Model.ulpAt fmt (Model.toReal y)) := by
  exact_mod_cast Model.WithinSteps.abs_toReal_sub_le hfmt h hx hy

/-! ## Approximate results over the words of a format -/

/-- The exact bound `⟨0, 0, 0⟩` is a correct rounding up to no steps, which is the word itself: a
correct rounding of the exact result, also in the sign of a zero. -/
example (rounds : ℝ → Model .binary32 → Prop) (y : ℝ) (r : Model .binary32) :
    (⟨0, 0, 0⟩ : ApproxError).Holds rounds Model.WithinSteps y r ↔ rounds y r := by
  rw [ApproxError.holds_zero_iff]
  refine ⟨fun ⟨c, hc, h⟩ => ?_, fun h => ⟨r, h, Model.WithinSteps.refl 0 r⟩⟩
  obtain rfl | ⟨h₀, -⟩ := h
  exacts [hc, absurd h₀ (Nat.lt_irrefl 0)]

/-- A correctly rounded result meets the faithful bound `⟨1, 0, 0⟩` with `Model.WithinSteps`. -/
example (rounds : ℝ → Model .binary32 → Prop) (y : ℝ) (c : Model .binary32)
    (h : rounds y c) :
    (⟨1, 0, 0⟩ : ApproxError).Holds rounds Model.WithinSteps y c :=
  ApproxError.Holds.of_rounds (fun a => Model.WithinSteps.refl 1 a) le_rfl le_rfl h

/-- A bound with one step weakens to two steps and nonzero absolute and relative parts. -/
example (rounds : ℝ → Model .binary32 → Prop) (y : ℝ) (r : Model .binary32)
    (h : (⟨1, 0, 0⟩ : ApproxError).Holds rounds Model.WithinSteps y r) :
    (⟨2, 1 / 2, 1 / 4⟩ : ApproxError).Holds rounds Model.WithinSteps y r :=
  h.mono Model.WithinSteps.mono (by norm_num) (by norm_num) (by norm_num)

/-! ## Block dot products -/

/-- The bound of `abs_blockDot_sub_le` at a 24-bit window into binary16. -/
example (xs ys : List ℝ) {B : ℝ} (hB : ∀ p ∈ List.zipWith (· * ·) xs ys, |p| ≤ B) :=
  Model.abs_blockDot_sub_le .binary16 (xs := xs) (ys := ys) 24 (-24) .nearest hB

/-- With saturation the bound still holds when the exact dot product lies in `[0, 1]`. -/
example (xs ys : List ℝ) {B : ℝ} (hB : ∀ p ∈ List.zipWith (· * ·) xs ys, |p| ≤ B)
    (hexact : (List.zipWith (· * ·) xs ys).sum ∈ Set.Icc 0 1) :=
  Model.abs_blockDot_saturate_sub_le .binary16 (xs := xs) (ys := ys) 24 (-24) .nearest hB hexact

/-- Products on the window grid add exactly. -/
example (w : ℕ) (lo : ℤ) (ps : List ℝ)
    (h : ∀ p ∈ ps, ∃ m : ℤ, p = m * 2 ^ (Model.BlockDot.windowExp lo ps + 1 - w)) :
    Model.BlockDot.sum w lo ps = ps.sum :=
  Model.BlockDot.sum_eq_sum_of_forall h

/-- Saturating to `[0, 1]` returns a value in `[0, 1]`. -/
example (fmt : FloatFormat) (xs ys : List ℝ) (w : ℕ) (lo : ℤ) :
    0 ≤ Model.blockDot fmt xs ys w lo (saturate := true) ∧
      Model.blockDot fmt xs ys w lo (saturate := true) ≤ 1 := by
  simp only [Model.blockDot, ite_true]
  exact ⟨Quantization.Saturating.lower_le_clamp _ _ _,
    Quantization.Saturating.clamp_le_upper zero_le_one⟩

end FloatLibTests.Conformance.BinaryInterchange.Steps
