/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.MixedError.Attribute
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
public import FloatLib.Numerics.ErrorBound.Algebra
public import FloatLib.Numerics.Reduction.Error

/-!
# Finite, repeatedly rounded binary sums

Here a sum is a tree of additions. Each internal node calls `Model.add` and rounds once, to
nearest-even. A finite execution certificate excludes exceptional inputs and overflow at every
intermediate result, and then the error budget follows from FloatLib's half-ULP theorem,
subnormal values included. `Model.sum` is untouched by this API. It accumulates without error
and rounds only once.

Each finite addition also has relative error at most `unitRoundoffAt fmt` with no underflow
term, because adding two grid points below the normal range is exact. That fact discharges the
local premise of the mixed and geometric reduction bounds for `Model.add` trees, in the number of
additions (`abs_toReal_eval_sub_sum_le_geometric`), in the depth of the tree
(`abs_toReal_eval_sub_sum_le_depth`) and in the depth of each input
(`abs_toReal_eval_sub_sum_le_weight`).

The last section states the bounds for every rounding attribute. A directed rounding can return
the largest finite magnitude on overflow, so a finite result alone does not say that the exact
sum was within the range. The certificate there, `InRange mode`, asks that the exact sum at
every node be within the largest finite magnitude, and the relative error is
`unitRoundoffIn fmt mode`, twice the unit roundoff for a directed attribute. A schedule over
finite inputs whose weight is within the largest finite magnitude is within range
(`inRange_of_weight_le`), so the bounds apply from a bound on the inputs alone, and in the
default attribute it is a finite execution (`InRange.finiteEval`).
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

open FloatLib.Numerics

namespace ReductionTree

variable {fmt : FloatFormat}

/-- All leaves and intermediate additions have real denotations. -/
def FiniteEval : Numerics.ReductionTree (Model fmt) → Prop
  | .leaf x => isFinite x = true
  | .node a b => FiniteEval a ∧ FiniteEval b ∧
      isFinite (Numerics.ReductionTree.eval add id (.node a b)) = true

/-- Finiteness of the root is part of a finite execution certificate. -/
theorem FiniteEval.isFinite_eval {t : Numerics.ReductionTree (Model fmt)}
    (h : FiniteEval t) : isFinite (t.eval add id) = true := by
  cases t with
  | leaf x => exact h
  | node a b => exact h.2.2

/-- A node property that holds for every finite addition of finite operands holds at every node
of a finite execution certificate. -/
private theorem FiniteEval.allNodes {t : Numerics.ReductionTree (Model fmt)}
    {P : Model fmt → Model fmt → Prop}
    (hP : ∀ x y, isFinite x = true → isFinite y = true → isFinite (add x y) = true → P x y)
    (h : FiniteEval t) : t.AllNodes add id P := by
  induction t with
  | leaf x => trivial
  | node a b ha hb =>
    exact ⟨ha h.1, hb h.2.1, hP _ _ h.1.isFinite_eval h.2.1.isFinite_eval h.2.2⟩

/-- The rounded real interpretation agrees with encoded execution at each finite node. -/
theorem toReal_eval (t : Numerics.ReductionTree (Model fmt))
    (hfmt : fmt.isIEEE = true) (hfinite : FiniteEval t) :
    toReal (t.eval add id) = t.eval (fun x y => roundAt fmt (x + y)) toReal :=
  t.map_eval add id toReal (fun x y => roundAt fmt (x + y))
    (FiniteEval.allNodes (fun x y _ _ => toReal_add_eq_roundAt x y hfmt) hfinite)

/-- The sum of half-ULPs at the actual intermediate additions. -/
noncomputable def errorBudget (t : Numerics.ReductionTree (Model fmt)) : ℝ :=
  t.errorBudget add id (fun x y => halfUlpAt fmt (toReal x + toReal y))

/-- No normal-range hypothesis is needed: each finite addition has an absolute half-ULP bound. -/
theorem abs_toReal_eval_sub_sum_le (t : Numerics.ReductionTree (Model fmt))
    (hfmt : fmt.isIEEE = true) (hfinite : FiniteEval t) :
    |toReal (t.eval add id) - (t.leaves.map toReal).sum| ≤ errorBudget t := by
  rw [← Numerics.ReductionTree.eval_add_eq_sum]
  exact t.abs_eval_sub_exact_le_errorBudget add id toReal
    (fun x y => halfUlpAt fmt (toReal x + toReal y))
    (FiniteEval.allNodes (fun x y _ _ => abs_toReal_add_sub_le x y hfmt) hfinite)

/-- Two finite schedules over the same inputs can differ by at most their combined budgets. -/
theorem abs_toReal_eval_sub_eval_le {a b : Numerics.ReductionTree (Model fmt)}
    (hfmt : fmt.isIEEE = true) (ha : FiniteEval a) (hb : FiniteEval b)
    (hperm : a.leaves.Perm b.leaves) :
    |toReal (a.eval add id) - toReal (b.eval add id)| ≤ errorBudget a + errorBudget b := by
  have ea := abs_toReal_eval_sub_sum_le a hfmt ha
  have eb := abs_toReal_eval_sub_sum_le b hfmt hb
  have hs := (hperm.map toReal).sum_eq
  simpa only [hs, sub_self, sub_zero] using Numerics.Backward.sub ea eb

/--
Every finite addition in the tree has relative error at most `unitRoundoffAt fmt`, measured
against the magnitudes of its two operands, with no underflow allowance.
-/
theorem allNodes_abs_toReal_add_sub_le (t : Numerics.ReductionTree (Model fmt))
    (hfmt : fmt.isIEEE = true) (hfinite : FiniteEval t) :
    t.AllNodes add id (fun x y =>
      |toReal (add x y) - (toReal x + toReal y)| ≤
        unitRoundoffAt fmt * (|toReal x| + |toReal y|)) := by
  exact FiniteEval.allNodes (fun x y _ _ hxy =>
    (abs_toReal_add_sub_le_unitRoundoffAt x y hfmt hxy).trans
      (mul_le_mul_of_nonneg_left (abs_add_le _ _) (unitRoundoffAt_pos fmt).le)) hfinite

/--
A finite IEEE reduction tree satisfies the mixed-budget bound with relative allowance
`unitRoundoffAt fmt` and zero absolute allowance, including subnormal intermediate results.
-/
theorem abs_toReal_eval_sub_sum_le_mixedBudget (t : Numerics.ReductionTree (Model fmt))
    (hfmt : fmt.isIEEE = true) (hfinite : FiniteEval t) :
    |toReal (t.eval add id) - (t.leaves.map toReal).sum| ≤
      t.mixedBudget toReal (unitRoundoffAt fmt) 0 := by
  rw [← Numerics.ReductionTree.eval_add_eq_sum]
  exact t.abs_eval_sub_exact_le_relativeBudget add id toReal (unitRoundoffAt fmt)
    (unitRoundoffAt_pos fmt).le
    (allNodes_abs_toReal_add_sub_le t hfmt hfinite)

/--
A finite IEEE reduction tree of depth `d` has error at most `((1 + u)^d - 1) * Σ|xᵢ|` for
`u = unitRoundoffAt fmt`, with no normal-range hypothesis. A schedule that pairs its `n` inputs
has depth about `log₂ n`, where the loop has depth `n - 1`.
-/
theorem abs_toReal_eval_sub_sum_le_depth (t : Numerics.ReductionTree (Model fmt))
    (hfmt : fmt.isIEEE = true) (hfinite : FiniteEval t) :
    |toReal (t.eval add id) - (t.leaves.map toReal).sum| ≤
      ((1 + unitRoundoffAt fmt) ^ t.depth - 1) * t.sumAbs toReal := by
  rw [← Numerics.ReductionTree.eval_add_eq_sum]
  exact t.abs_eval_sub_exact_le_depth add id toReal (unitRoundoffAt fmt)
    (unitRoundoffAt_pos fmt).le
    (allNodes_abs_toReal_add_sub_le t hfmt hfinite)

/--
A finite IEEE reduction tree with `n` additions has error at most
`((1 + u)^n - 1) * Σ|xᵢ|` for `u = unitRoundoffAt fmt`, with no normal-range hypothesis.
-/
theorem abs_toReal_eval_sub_sum_le_geometric (t : Numerics.ReductionTree (Model fmt))
    (hfmt : fmt.isIEEE = true) (hfinite : FiniteEval t) :
    |toReal (t.eval add id) - (t.leaves.map toReal).sum| ≤
      ((1 + unitRoundoffAt fmt) ^ t.nodeCount - 1) * t.sumAbs toReal :=
  (abs_toReal_eval_sub_sum_le_depth t hfmt hfinite).trans
    (t.depth_factor_le toReal (unitRoundoffAt fmt) (unitRoundoffAt_pos fmt).le)

/--
The result of a finite IEEE reduction tree is at most its weight in magnitude, for
`u = unitRoundoffAt fmt`: each input counts `(1 + u) ^ d` times, `d` the number of additions
between it and the result.
-/
theorem abs_toReal_eval_le_weight (t : Numerics.ReductionTree (Model fmt))
    (hfmt : fmt.isIEEE = true) (hfinite : FiniteEval t) :
    |toReal (t.eval add id)| ≤ t.weight toReal (unitRoundoffAt fmt) :=
  t.abs_eval_le_weight add id toReal (unitRoundoffAt fmt) (unitRoundoffAt_pos fmt).le
    (allNodes_abs_toReal_add_sub_le t hfmt hfinite)

/--
The error of a finite IEEE reduction tree, input by input: an input below `d` additions
contributes at most `((1 + u) ^ d - 1)` times its magnitude, for `u = unitRoundoffAt fmt`, with no
normal-range hypothesis. `Numerics.ReductionTree.weight_sub_sumAbs` writes the right-hand side as
that sum over the inputs.
-/
theorem abs_toReal_eval_sub_sum_le_weight (t : Numerics.ReductionTree (Model fmt))
    (hfmt : fmt.isIEEE = true) (hfinite : FiniteEval t) :
    |toReal (t.eval add id) - (t.leaves.map toReal).sum| ≤
      t.weight toReal (unitRoundoffAt fmt) - t.sumAbs toReal := by
  rw [← Numerics.ReductionTree.eval_add_eq_sum]
  exact t.abs_eval_sub_exact_le_weight add id toReal (unitRoundoffAt fmt)
    (unitRoundoffAt_pos fmt).le (allNodes_abs_toReal_add_sub_le t hfmt hfinite)

/-! ## Every rounding attribute -/

/--
No addition of the schedule leaves the finite range when each is rounded in the attribute `mode`:
every input is finite, and at every node the exact sum of the two computed operands is within the
largest finite magnitude.
-/
def InRange (mode : IEEERoundingMode) : Numerics.ReductionTree (Model fmt) → Prop
  | .leaf x => isFinite x = true
  | .node a b => InRange mode a ∧ InRange mode b ∧
      |toReal (a.eval (fun x y => add x y (mode := mode)) id) +
        toReal (b.eval (fun x y => add x y (mode := mode)) id)| ≤ toReal (posMaxFinite fmt)

variable {mode : IEEERoundingMode} {t : Numerics.ReductionTree (Model fmt)}

/-- The result of a schedule within range is finite. -/
theorem InRange.isFinite_eval (hfmt : fmt.isIEEE = true) (h : InRange mode t) :
    isFinite (t.eval (fun x y => add x y (mode := mode)) id) = true := by
  induction t with
  | leaf x => exact h
  | node a b ha hb => exact (add_finite_roundAt hfmt (ha h.1) (hb h.2.1) h.2.2).1

/--
Within range, every addition in the attribute `mode` has relative error at most
`unitRoundoffIn fmt mode`, measured against the magnitudes of its two operands, with no underflow
allowance. This is the local premise of the bounds of `Numerics.ReductionTree`.
-/
theorem InRange.allNodes (hfmt : fmt.isIEEE = true) (h : InRange mode t) :
    t.AllNodes (fun x y => add x y (mode := mode)) id (fun x y =>
      |toReal (add x y (mode := mode)) - (toReal x + toReal y)| ≤
        unitRoundoffIn fmt mode * (|toReal x| + |toReal y|)) := by
  induction t with
  | leaf x => trivial
  | node a b ha hb =>
    exact ⟨ha h.1, hb h.2.1,
      (abs_toReal_add_sub_le_mode hfmt (h.1.isFinite_eval hfmt) (h.2.1.isFinite_eval hfmt)
        h.2.2).trans
        (mul_le_mul_of_nonneg_left (abs_add_le _ _) (unitRoundoffIn_pos fmt mode).le)⟩

/-- Within range in the default attribute, every intermediate sum is finite. -/
theorem InRange.finiteEval (hfmt : fmt.isIEEE = true) (h : InRange .nearest t) :
    FiniteEval t := by
  induction t with
  | leaf x => exact h
  | node a b ha hb => exact ⟨ha h.1, hb h.2.1, h.isFinite_eval hfmt⟩

/--
In every rounding attribute, the result of a schedule within range is at most its weight in
magnitude, for `u = unitRoundoffIn fmt mode`.
-/
theorem abs_toReal_eval_le_weight_mode (hfmt : fmt.isIEEE = true) (h : InRange mode t) :
    |toReal (t.eval (fun x y => add x y (mode := mode)) id)| ≤
      t.weight toReal (unitRoundoffIn fmt mode) :=
  t.abs_eval_le_weight _ id toReal (unitRoundoffIn fmt mode) (unitRoundoffIn_pos fmt mode).le
    (h.allNodes hfmt)

/--
The error of a schedule within range, input by input and in every rounding attribute: an input
below `d` additions contributes at most `((1 + u) ^ d - 1)` times its magnitude, for
`u = unitRoundoffIn fmt mode`, the unit roundoff for the two attributes that round to a nearest
value and twice that for a directed one.
-/
theorem abs_toReal_eval_sub_sum_le_weight_mode (hfmt : fmt.isIEEE = true)
    (h : InRange mode t) :
    |toReal (t.eval (fun x y => add x y (mode := mode)) id) - (t.leaves.map toReal).sum| ≤
      t.weight toReal (unitRoundoffIn fmt mode) - t.sumAbs toReal := by
  rw [← Numerics.ReductionTree.eval_add_eq_sum]
  exact t.abs_eval_sub_exact_le_weight _ id toReal (unitRoundoffIn fmt mode)
    (unitRoundoffIn_pos fmt mode).le (h.allNodes hfmt)

/--
In every rounding attribute, a schedule of depth `d` within range has error at most
`((1 + u) ^ d - 1) * Σ|xᵢ|` for `u = unitRoundoffIn fmt mode`.
-/
theorem abs_toReal_eval_sub_sum_le_depth_mode (hfmt : fmt.isIEEE = true)
    (h : InRange mode t) :
    |toReal (t.eval (fun x y => add x y (mode := mode)) id) - (t.leaves.map toReal).sum| ≤
      ((1 + unitRoundoffIn fmt mode) ^ t.depth - 1) * t.sumAbs toReal := by
  rw [← Numerics.ReductionTree.eval_add_eq_sum]
  exact t.abs_eval_sub_exact_le_depth _ id toReal (unitRoundoffIn fmt mode)
    (unitRoundoffIn_pos fmt mode).le (h.allNodes hfmt)

/--
A schedule over finite inputs whose weight is within the largest finite magnitude is within
range: no addition overflows, whatever the rounding attribute. The weight is at most
`(1 + u) ^ depth * Σ|xᵢ|` (`Numerics.ReductionTree.weight_le_pow_depth`), so a bound on the
inputs is enough.
-/
theorem inRange_of_weight_le (hfmt : fmt.isIEEE = true)
    (hleaves : ∀ x ∈ t.leaves, isFinite x = true)
    (hweight : t.weight toReal (unitRoundoffIn fmt mode) ≤ toReal (posMaxFinite fmt)) :
    InRange mode t := by
  induction t with
  | leaf x => exact hleaves x (by simp [Numerics.ReductionTree.leaves])
  | node a b ha hb =>
    have hu := (unitRoundoffIn_pos fmt mode).le
    have hwa := (a.sumAbs_nonneg toReal).trans (a.sumAbs_le_weight toReal _ hu)
    have hwb := (b.sumAbs_nonneg toReal).trans (b.sumAbs_le_weight toReal _ hu)
    rw [Numerics.ReductionTree.weight_node] at hweight
    have hsum : a.weight toReal (unitRoundoffIn fmt mode) +
        b.weight toReal (unitRoundoffIn fmt mode) ≤ toReal (posMaxFinite fmt) := by
      nlinarith
    have hA := ha (fun x hx => hleaves x (by simp [Numerics.ReductionTree.leaves, hx]))
      (by linarith)
    have hB := hb (fun x hx => hleaves x (by simp [Numerics.ReductionTree.leaves, hx]))
      (by linarith)
    refine ⟨hA, hB, (abs_add_le _ _).trans ?_⟩
    linarith [abs_toReal_eval_le_weight_mode hfmt hA, abs_toReal_eval_le_weight_mode hfmt hB]

end ReductionTree
end FloatLib.Floats.Formats.BinaryInterchange.Model
