/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rounded
public import FloatLib.Numerics.Reduction.Tree
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Exact
import Mathlib.Combinatorics.Colex

/-!
# Exact sums of distinct powers of two

Take distinct powers of two whose exponents lie in a window as wide as the precision:
`2 ^ (lo + i)` for `i` in a set of offsets `i ≤ fracWidth`. Their sum has at most
`fracWidth + 1` significant bits, so it is a grid point of the format, whichever subset you take.
Three things follow.

* Rounding does nothing to such a sum, in any direction (`roundAt_sum_bpow`).
* The sum tells you the subset: two sets of offsets with the same sum are equal
  (`sum_bpow_injective`).
* Adding the words in any order and with any parentheses is exact
  (`toReal_eval_sum_bpow`): every partial sum is again such a subset sum.

The window has to start at or above the least subnormal exponent, and the third statement, which
is about an IEEE format, also needs its top inside the normal range:
`lo + fracWidth ≤ maxNormalExponent`.

The width of the window is the precision of the format the sum is rounded in, and one bit more is
too many. Nine powers `1, 2, …, 256` sum to `511` in binary32, but in bfloat16, with eight bits
of precision, `511` rounds to `512`, and `508` and `509` round to the same value.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics (binaryRadix)

variable (fmt : FloatFormat)

/-- A sum of powers of two above `2 ^ lo` is a natural number of units `2 ^ lo`. -/
private theorem sum_bpow_eq (lo : ℤ) (s : Finset ℕ) :
    ∑ i ∈ s, bpow (lo + i) = ((∑ i ∈ s, 2 ^ i : ℕ) : ℝ) * bpow lo := by
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bpow_add, mul_comm]
  congr 1
  simp [bpow, Flocq.bpow, binaryRadix, Numerics.Radix.toReal]

/-- Distinct powers of two below `2 ^ (fracWidth + 1)` sum to less than that power. -/
private theorem sum_two_pow_lt {s : Finset ℕ} (hs : ∀ i ∈ s, i ≤ fmt.fracWidth) :
    ∑ i ∈ s, 2 ^ i < 2 ^ (fmt.fracWidth + 1) :=
  Nat.geomSum_lt le_rfl fun i hi => Nat.lt_succ_of_le (hs i hi)

/--
**A subset sum of powers of two in a window of the precision is a grid point.** For offsets
`i ≤ fracWidth` above an exponent `lo` at or above the least subnormal exponent, the sum of the
`2 ^ (lo + i)` belongs to the grid of `fmt`.
-/
theorem genericFormat_sum_bpow {lo : ℤ} (hlo : fmt.minSubnormalExponent ≤ lo) {s : Finset ℕ}
    (hs : ∀ i ∈ s, i ≤ fmt.fracWidth) :
    GenericRepresentable binaryRadix (fexpOf fmt) (∑ i ∈ s, bpow (lo + i)) := by
  have h := Dyadic.genericFormat_of_significand_lt fmt ⟨false, ∑ i ∈ s, 2 ^ i, lo⟩
    (sum_two_pow_lt fmt hs) hlo
  rwa [sum_bpow_eq, show ((∑ i ∈ s, 2 ^ i : ℕ) : ℝ) * bpow lo =
    (Numerics.Dyadic.mk false (∑ i ∈ s, 2 ^ i) lo).toReal by
      simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand, bpow, Flocq.bpow,
        binaryRadix, Numerics.Radix.toReal]]

/-- Rounding such a subset sum does not change it, in any direction. -/
theorem roundAt_sum_bpow {lo : ℤ} (hlo : fmt.minSubnormalExponent ≤ lo) {s : Finset ℕ}
    (hs : ∀ i ∈ s, i ≤ fmt.fracWidth) (mode : IEEERoundingMode := .nearest) :
    roundAt fmt (∑ i ∈ s, bpow (lo + i)) mode = ∑ i ∈ s, bpow (lo + i) := by
  rw [roundAt_eq_round]
  exact round_preserves_generic _ _ (genericFormat_sum_bpow fmt hlo hs)

/--
**The sum decodes uniquely.** Two sets of offsets whose powers of two above `2 ^ lo` have the
same sum are the same set.
-/
theorem sum_bpow_injective (lo : ℤ) :
    Function.Injective fun s : Finset ℕ => ∑ i ∈ s, bpow (lo + i) := by
  intro s t hst
  simp only [sum_bpow_eq] at hst
  exact Finset.geomSum_injective le_rfl
    (Nat.cast_injective (mul_right_cancel₀ (bpow_pos lo).ne' hst))

/--
In an IEEE format, a subset sum whose window ends inside the normal range is at most the largest
finite value.
-/
theorem sum_bpow_le_posMaxFinite (hfmt : fmt.isIEEE = true) {lo : ℤ}
    (hhi : lo + fmt.fracWidth ≤ fmt.maxNormalExponent) {s : Finset ℕ}
    (hs : ∀ i ∈ s, i ≤ fmt.fracWidth) :
    ∑ i ∈ s, bpow (lo + i) ≤ toReal (posMaxFinite fmt) := by
  have hencoding := FloatFormat.encoding_eq_ieee_of_isIEEE fmt hfmt
  have hsum := sum_two_pow_lt fmt hs
  have hmask : pow2 fmt.fracWidth + fmt.maxFiniteFracField = 2 ^ (fmt.fracWidth + 1) - 1 := by
    have hpos := Nat.two_pow_pos fmt.fracWidth
    simp only [pow2_eq_two_pow, FloatFormat.maxFiniteFracField, hencoding,
      FloatFormat.fracMaskNat, pow_succ]
    omega
  rw [sum_bpow_eq, toReal_posMaxFinite, hmask]
  refine mul_le_mul (Nat.cast_le.mpr (by omega)) ?_ (bpow_nonneg lo) (Nat.cast_nonneg _)
  rw [bpow, bpow, Flocq.bpow_le_bpow_iff]
  simp only [Int.ofNat_eq_natCast]
  omega

/--
**Adding distinct powers of two of one window is exact in every order.** In an IEEE format, take
finite words `value i` whose real values are powers `2 ^ (lo + offset i)` with distinct offsets
`offset i ≤ fracWidth`, in a window from the least subnormal exponent up into the normal range.
Whatever schedule `t` adds them in, and whatever the rounding direction, the result is finite and
its real value is the exact sum: no addition rounds.
-/
theorem toReal_eval_sum_bpow {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)
    (mode : IEEERoundingMode) {lo : ℤ} (hlo : fmt.minSubnormalExponent ≤ lo)
    (hhi : lo + fmt.fracWidth ≤ fmt.maxNormalExponent) {ι : Type*} (value : ι → Model fmt)
    (offset : ι → ℕ) (t : Numerics.ReductionTree ι)
    (hvalue : ∀ i ∈ t.leaves, isFinite (value i) = true ∧
      toReal (value i) = bpow (lo + offset i) ∧ offset i ≤ fmt.fracWidth)
    (hdistinct : (t.leaves.map offset).Nodup) :
    isFinite (t.eval (fun x y => add x y (mode := mode)) value) = true ∧
      toReal (t.eval (fun x y => add x y (mode := mode)) value) =
        ∑ i ∈ (t.leaves.map offset).toFinset, bpow (lo + i) := by
  induction t with
  | leaf i =>
      obtain ⟨hfinite, hreal, -⟩ := hvalue i (by simp [Numerics.ReductionTree.leaves])
      exact ⟨hfinite, by simpa [Numerics.ReductionTree.eval, Numerics.ReductionTree.leaves]
        using hreal⟩
  | node a b iha ihb =>
      simp only [Numerics.ReductionTree.leaves, List.map_append] at hvalue hdistinct ⊢
      obtain ⟨hda, hdb, hdisjoint⟩ := List.nodup_append.mp hdistinct
      obtain ⟨hfa, hra⟩ := iha (fun i hi => hvalue i (List.mem_append_left _ hi)) hda
      obtain ⟨hfb, hrb⟩ := ihb (fun i hi => hvalue i (List.mem_append_right _ hi)) hdb
      have hwindow : ∀ i ∈ (a.leaves.map offset).toFinset ∪ (b.leaves.map offset).toFinset,
          i ≤ fmt.fracWidth := by
        intro i hi
        rcases Finset.mem_union.mp hi with h | h
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
          exact (hvalue j (List.mem_append_left _ hj)).2.2
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
          exact (hvalue j (List.mem_append_right _ hj)).2.2
      have hunion : toReal (a.eval (fun x y => add x y (mode := mode)) value) +
          toReal (b.eval (fun x y => add x y (mode := mode)) value) =
            ∑ i ∈ (a.leaves.map offset).toFinset ∪ (b.leaves.map offset).toFinset,
              bpow (lo + i) := by
        rw [hra, hrb, Finset.sum_union]
        exact Finset.disjoint_left.mpr fun i hia hib =>
          hdisjoint i (List.mem_toFinset.mp hia) i (List.mem_toFinset.mp hib) rfl
      have hbound : |toReal (a.eval (fun x y => add x y (mode := mode)) value) +
          toReal (b.eval (fun x y => add x y (mode := mode)) value)| ≤
            toReal (posMaxFinite fmt) := by
        rw [hunion, abs_of_nonneg (Finset.sum_nonneg fun i _ => bpow_nonneg _)]
        exact sum_bpow_le_posMaxFinite fmt hfmt hhi hwindow
      obtain ⟨hfinite, hreal⟩ := add_finite_roundAt (mode := mode) hfmt hfa hfb hbound
      refine ⟨hfinite, ?_⟩
      simp only [Numerics.ReductionTree.eval]
      rw [hreal, hunion, roundAt_sum_bpow fmt hlo hwindow mode, List.toFinset_append]

end Model
end FloatLib.Floats.Formats.BinaryInterchange
