/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.PowerSum
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Runtime
public import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.Payload.Proof

/-!
# Sums of distinct powers of two

Nine markers `1, 2, …, 256` fit in nine bits. In binary32, with twenty-four bits of precision,
every sum of a subset of them is exact in every order, and the sum tells the subset. In bfloat16,
with eight bits, the nine markers do not fit: `511` rounds to `512`, and `508` and `509` round to
the same word. The first section checks those words in the kernel, and the second applies the
theorems of `Analysis.PowerSum` to the markers.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.PowerSum

open FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

/-- The marker `2 ^ i` as a binary32 word. -/
private abbrev marker (i : ℕ) : Model .binary32 := ((2 ^ i : ℕ) : Model .binary32)

/-- The nine markers added from the left, `((1 + 2) + 4) + … + 256`. -/
private abbrev chain : ReductionTree ℕ := ReductionTree.leftChain 0 [1, 2, 3, 4, 5, 6, 7, 8]

/-- The nine markers added in pairs. -/
private abbrev pairs : ReductionTree ℕ :=
  .node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3)))
    (.node (.node (.leaf 4) (.leaf 5)) (.node (.node (.leaf 6) (.leaf 7)) (.leaf 8)))

/-! ## Words -/

-- Both schedules give the word of `511` in binary32.
example : (chain.eval (fun x y => Model.add x y) marker).toNatBits = 0x43ff8000 := by
  decide +kernel
example : (pairs.eval (fun x y => Model.add x y) marker).toNatBits = 0x43ff8000 := by
  decide +kernel

-- Narrowed to bfloat16, `511` becomes `512`: nine bits do not fit in eight.
example : (Model.cast .binary32 .bfloat16
    (chain.eval (fun x y => Model.add x y) marker)).toNatBits = 0x4400 := by decide +kernel

-- And two different subset sums collide there: `508` and `509` are both the word of `508`.
example : Model.cast .binary32 .bfloat16 (Model.ofNatBits 0x43fe0000) =
    Model.cast .binary32 .bfloat16 (Model.ofNatBits 0x43fe8000) := by decide +kernel
example : (Model.cast .binary32 .bfloat16 (Model.ofNatBits 0x43fe8000)).toNatBits = 0x43fe := by
  decide +kernel

/-! ## The theorems -/

/-- A marker up to `2 ^ 23` is a finite word whose real value is that power of two. -/
private theorem marker_spec {i : ℕ} (hi : i ≤ 23) :
    Model.isFinite (marker i) = true ∧ Model.toReal (marker i) = Model.bpow (0 + (i : ℤ)) := by
  obtain ⟨hfinite, hreal⟩ := Model.toReal_natCast_of_le (fmt := .binary32) (by decide)
    (by decide) (n := 2 ^ i) (Nat.pow_le_pow_right (by decide) hi)
  refine ⟨hfinite, hreal.trans ?_⟩
  simp [Model.bpow, FloatLib.Floats.Formats.Flocq.bpow, binaryRadix, Radix.toReal]

/--
Whatever the schedule and the rounding direction, distinct markers up to `2 ^ 23` add exactly in
binary32.
-/
example (mode : Model.IEEERoundingMode) (t : ReductionTree ℕ) (hwindow : ∀ i ∈ t.leaves, i ≤ 23)
    (hdistinct : t.leaves.Nodup) :
    Model.toReal (t.eval (fun x y => Model.add x y (mode := mode)) marker) =
      ∑ i ∈ t.leaves.toFinset, Model.bpow (0 + (i : ℤ)) := by
  have h := Model.toReal_eval_sum_bpow (fmt := .binary32) (by decide) mode (lo := 0)
    (by decide) (by decide) marker id t
    (fun i hi => ⟨(marker_spec (hwindow i hi)).1, (marker_spec (hwindow i hi)).2, hwindow i hi⟩)
    (by simpa using hdistinct)
  simpa using h.2

/-- The nine markers in the two schedules above have the same exact sum. -/
example : Model.toReal (chain.eval (fun x y => Model.add x y) marker) =
    Model.toReal (pairs.eval (fun x y => Model.add x y) marker) := by
  have hspec (t : ReductionTree ℕ) (hwindow : ∀ i ∈ t.leaves, i ≤ 23)
      (hdistinct : (t.leaves.map id).Nodup) :=
    (Model.toReal_eval_sum_bpow (fmt := .binary32) (by decide) .nearest (lo := 0) (by decide)
      (by decide) marker id t
      (fun i hi => ⟨(marker_spec (hwindow i hi)).1, (marker_spec (hwindow i hi)).2,
        hwindow i hi⟩) hdistinct).2
  rw [hspec chain (by decide) (by decide), hspec pairs (by decide) (by decide)]
  rfl

/-- The sum tells the subset: two sets of markers with one sum are one set. -/
example (s t : Finset ℕ)
    (h : ∑ i ∈ s, Model.bpow (0 + (i : ℤ)) = ∑ i ∈ t, Model.bpow (0 + (i : ℤ))) : s = t :=
  Model.sum_bpow_injective 0 h

end FloatLibTests.Conformance.BinaryInterchange.PowerSum
