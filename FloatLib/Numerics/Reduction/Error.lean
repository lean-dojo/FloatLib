/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Reduction.Tree
public import Mathlib.Basic.Real.Basic

import FloatLib.Numerics.ErrorBound.Algebra
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

/-!
# Error of repeatedly rounded reductions

Our main bound adds the local absolute errors at the nodes a reduction visits. It applies to any
carrier with a real interpretation, so an executable floating-point tree doesn't first have to be
replaced by a globally defined real rounding function.

`mixedBudget` propagates relative and absolute local errors through the schedule. The absolute term
can cover gradual underflow, and setting it to zero gives a relative-error specialization. These are
round-per-node bounds, and they say nothing about an exact accumulator rounded only at the end.

An input is rounded once at each node above it, so its share of the error grows with its own
depth. `weight` is the absolute-input scale with each input counted `(1 + u) ^ dᵢ` times, `dᵢ`
its depth, and under local relative bounds the error is at most
`weight - sumAbs = Σ ((1 + u) ^ dᵢ - 1) * |xᵢ|` (`abs_eval_sub_exact_le_weight`,
`weight_sub_sumAbs`), while the computed value is at most the weight in magnitude
(`abs_eval_le_weight`). The bound can't be improved from the local bounds alone: the operation
that returns `(1 + u)` times the exact sum attains it on nonnegative inputs (`weight_attained`).
That operation is a model of the local bound and not a rounding, so this says nothing about how
close a floating-point reduction comes to the bound.

No input is deeper than the schedule, so the error is at most `((1 + u) ^ depth - 1) * Σ |xᵢ|`
(`weight_le_pow_depth`, `mixedBudget_zero_le_depth`, `abs_eval_sub_exact_le_depth`). The bounds in
the number of additions (`mixedBudget_zero_le`, `abs_eval_sub_exact_le_geometric`) follow, since
no schedule is deeper than its size.
-/

@[expose] public section

namespace FloatLib.Numerics.ReductionTree

variable {α β : Type*}

/-- Sum of local error allowances, evaluated at the actual operands of each internal node. -/
noncomputable def errorBudget (combine : β → β → β) (value : α → β)
    (allowance : β → β → ℝ) : ReductionTree α → ℝ
  | .leaf _ => 0
  | .node a b => a.errorBudget combine value allowance + b.errorBudget combine value allowance +
      allowance (a.eval combine value) (b.eval combine value)

/-- Local bounds are required only for pairs of operands encountered in this schedule. -/
theorem abs_eval_sub_exact_le_errorBudget (t : ReductionTree α)
    (combine : β → β → β) (value : α → β) (interpret : β → ℝ)
    (allowance : β → β → ℝ)
    (h : t.AllNodes combine value (fun x y =>
      |interpret (combine x y) - (interpret x + interpret y)| ≤ allowance x y)) :
    |interpret (t.eval combine value) - t.eval (· + ·) (interpret ∘ value)| ≤
      t.errorBudget combine value allowance := by
  induction t with
  | leaf x => simp [eval, errorBudget]
  | node a b ha hb =>
    exact add_error (ha h.1) (hb h.2.1) h.2.2

/-- A uniform absolute allowance is paid once per addition, independently of tree shape. -/
theorem errorBudget_const (t : ReductionTree α) (combine : β → β → β)
    (value : α → β) (δ : ℝ) :
    t.errorBudget combine value (fun _ _ => δ) = t.nodeCount * δ := by
  induction t with
  | leaf x => simp [errorBudget, nodeCount]
  | node a b ha hb => simp only [errorBudget, ha, hb, nodeCount, Nat.cast_add, Nat.cast_one]; ring

/-- Absolute local error alone suffices, including near zero. -/
theorem abs_eval_sub_exact_le_nodeCount (t : ReductionTree α)
    (combine : β → β → β) (value : α → β) (interpret : β → ℝ) (δ : ℝ)
    (h : t.AllNodes combine value (fun x y =>
      |interpret (combine x y) - (interpret x + interpret y)| ≤ δ)) :
    |interpret (t.eval combine value) - t.eval (· + ·) (interpret ∘ value)| ≤
      t.nodeCount * δ := by
  simpa only [errorBudget_const] using
    t.abs_eval_sub_exact_le_errorBudget combine value interpret (fun _ _ => δ) h

/--
A priori mixed error bound built from exact subtree sums, with no rounded intermediate values.
-/
noncomputable def mixedBudget (value : α → ℝ) (u δ : ℝ) : ReductionTree α → ℝ
  | .leaf _ => 0
  | .node a b => (1 + u) * (a.mixedBudget value u δ + b.mixedBudget value u δ) +
      u * (|a.eval (· + ·) value| + |b.eval (· + ·) value|) + δ

/-- Propagate a mixed relative/absolute bound through the actual reduction schedule. -/
theorem abs_eval_sub_exact_le_mixedBudget (t : ReductionTree α)
    (combine : β → β → β) (value : α → β) (interpret : β → ℝ)
    (u δ : ℝ) (hu : 0 ≤ u)
    (h : t.AllNodes combine value (fun x y =>
      |interpret (combine x y) - (interpret x + interpret y)| ≤
        u * (|interpret x| + |interpret y|) + δ)) :
    |interpret (t.eval combine value) - t.eval (· + ·) (interpret ∘ value)| ≤
      t.mixedBudget (interpret ∘ value) u δ := by
  induction t with
  | leaf x => simp [eval, mixedBudget]
  | node a b ha hb =>
    have ea := ha h.1
    have eb := hb h.2.1
    have magnitude (r x e : ℝ) (he : |r - x| ≤ e) : |r| ≤ e + |x| := by
      simpa only [sub_zero, add_comm] using compose_error he (le_refl |x - 0|)
    have ma := magnitude _ _ _ ea
    have mb := magnitude _ _ _ eb
    have localError := h.2.2
    have triangle := add_error ea eb localError
    dsimp only [eval, mixedBudget]
    linarith [mul_nonneg hu (sub_nonneg.mpr ma), mul_nonneg hu (sub_nonneg.mpr mb)]

/-- Relative-only analysis is the mixed bound with zero absolute allowance. -/
theorem abs_eval_sub_exact_le_relativeBudget (t : ReductionTree α)
    (combine : β → β → β) (value : α → β) (interpret : β → ℝ)
    (u : ℝ) (hu : 0 ≤ u)
    (h : t.AllNodes combine value (fun x y =>
      |interpret (combine x y) - (interpret x + interpret y)| ≤
        u * (|interpret x| + |interpret y|))) :
    |interpret (t.eval combine value) - t.eval (· + ·) (interpret ∘ value)| ≤
      t.mixedBudget (interpret ∘ value) u 0 := by
  apply t.abs_eval_sub_exact_le_mixedBudget combine value interpret u 0 hu
  simpa only [add_zero] using h

/-- The absolute-input scale of a reduction, invariant under reordering. -/
noncomputable def sumAbs (value : α → ℝ) (t : ReductionTree α) : ℝ :=
  t.eval (· + ·) (fun x => |value x|)

/-- The absolute-input scale is nonnegative, even for a sum that cancels exactly. -/
theorem sumAbs_nonneg (value : α → ℝ) (t : ReductionTree α) : 0 ≤ t.sumAbs value := by
  induction t with
  | leaf x => exact abs_nonneg _
  | node a b ha hb => exact add_nonneg ha hb

/-- Reordering does not change the absolute-input scale of the common enclosure. -/
theorem sumAbs_eq_of_perm {a b : ReductionTree α} (h : a.leaves.Perm b.leaves)
    (value : α → ℝ) : a.sumAbs value = b.sumAbs value :=
  eval_add_eq_of_perm h (fun x => |value x|)

/-- Cancellation can reduce the exact sum but not its absolute-input scale. -/
theorem abs_eval_add_le_sumAbs (value : α → ℝ) (t : ReductionTree α) :
    |t.eval (· + ·) value| ≤ t.sumAbs value := by
  induction t with
  | leaf x => exact le_rfl
  | node a b ha hb => exact Backward.abs_add_le_add ha hb

/-! ## Bounds by the depth of each input -/

/-- The absolute-input scale with each input weighted by its depth: an input below `d` combining
operations counts `(1 + u) ^ d` times its magnitude (`weight_eq_sum`). It is what the schedule
computes on the magnitudes when every combination returns `(1 + u)` times the exact sum, the
largest result that a relative error `u` allows. -/
noncomputable def weight (value : α → ℝ) (u : ℝ) (t : ReductionTree α) : ℝ :=
  t.eval (fun x y => (1 + u) * (x + y)) (fun x => |value x|)

/-- The weight of one input is its magnitude. -/
@[simp] theorem weight_leaf (value : α → ℝ) (u : ℝ) (x : α) :
    (leaf x).weight value u = |value x| := rfl

/-- The weight of a node is `(1 + u)` times the weights of its two sides. -/
theorem weight_node (value : α → ℝ) (u : ℝ) (a b : ReductionTree α) :
    (node a b).weight value u = (1 + u) * (a.weight value u + b.weight value u) := rfl

/-- The sum over the inputs of `((1 + u) ^ (d + k) - c) * |x|`, with `d` the depth of the input:
the two closed forms below are `k = 0` with `c = 0` and with `c = 1`. -/
private theorem sum_zipWith_pow_sub (value : α → ℝ) (u c : ℝ) (t : ReductionTree α) (k : ℕ) :
    (List.zipWith (fun x d => ((1 + u) ^ (d + k) - c) * |value x|) t.leaves t.depths).sum =
      (1 + u) ^ k * t.weight value u - c * t.sumAbs value := by
  induction t generalizing k with
  | leaf x => simp [leaves, depths, sumAbs, eval, sub_mul]
  | node a b ha hb =>
    have hlength : a.leaves.length = a.depths.length := (length_depths a).symm
    simp only [leaves, depths, List.zipWith_map_right, List.zipWith_append hlength,
      List.sum_append, Nat.add_assoc, Nat.add_comm 1 k]
    rw [ha (k + 1), hb (k + 1), weight_node,
      show (node a b).sumAbs value = a.sumAbs value + b.sumAbs value from rfl]
    ring

/-- The weight is the sum of the magnitudes of the inputs, each multiplied by `1 + u` once for
every combining operation between it and the result. -/
theorem weight_eq_sum (value : α → ℝ) (u : ℝ) (t : ReductionTree α) :
    t.weight value u =
      (List.zipWith (fun x d => (1 + u) ^ d * |value x|) t.leaves t.depths).sum := by
  simpa using (sum_zipWith_pow_sub value u 0 t 0).symm

/-- The weight less the absolute-input scale is `Σ ((1 + u) ^ dᵢ - 1) * |xᵢ|`, with `dᵢ` the
depth of input `i`: the bound of `abs_eval_sub_exact_le_weight`, input by input. -/
theorem weight_sub_sumAbs (value : α → ℝ) (u : ℝ) (t : ReductionTree α) :
    t.weight value u - t.sumAbs value =
      (List.zipWith (fun x d => ((1 + u) ^ d - 1) * |value x|) t.leaves t.depths).sum := by
  simpa using (sum_zipWith_pow_sub value u 1 t 0).symm

/-- For `0 ≤ u` the weight is at least the absolute-input scale, which it equals at `u = 0`. -/
theorem sumAbs_le_weight (value : α → ℝ) (u : ℝ) (hu : 0 ≤ u) (t : ReductionTree α) :
    t.sumAbs value ≤ t.weight value u := by
  induction t with
  | leaf x => exact le_rfl
  | node a b ha hb =>
    have hA := a.sumAbs_nonneg value
    have hB := b.sumAbs_nonneg value
    change a.sumAbs value + b.sumAbs value ≤ (1 + u) * (a.weight value u + b.weight value u)
    nlinarith

/-- No input is deeper than the schedule, so for `0 ≤ u` the weight is at most `(1 + u) ^ depth`
times the absolute-input scale. -/
theorem weight_le_pow_depth (value : α → ℝ) (u : ℝ) (hu : 0 ≤ u) (t : ReductionTree α) :
    t.weight value u ≤ (1 + u) ^ t.depth * t.sumAbs value := by
  induction t with
  | leaf x => simp [sumAbs, eval, depth]
  | node a b ha hb =>
    let g := (1 + u) ^ max a.depth b.depth
    have hbase : 1 ≤ 1 + u := le_add_of_nonneg_right hu
    have hga : (1 + u) ^ a.depth ≤ g := pow_le_pow_right₀ hbase (le_max_left _ _)
    have hgb : (1 + u) ^ b.depth ≤ g := pow_le_pow_right₀ hbase (le_max_right _ _)
    have ha' : a.weight value u ≤ g * a.sumAbs value :=
      ha.trans (mul_le_mul_of_nonneg_right hga (a.sumAbs_nonneg value))
    have hb' : b.weight value u ≤ g * b.sumAbs value :=
      hb.trans (mul_le_mul_of_nonneg_right hgb (b.sumAbs_nonneg value))
    have hsum := mul_le_mul_of_nonneg_left (add_le_add ha' hb') (by linarith : 0 ≤ 1 + u)
    change (1 + u) * (a.weight value u + b.weight value u) ≤
      (1 + u) ^ (max a.depth b.depth + 1) * (a.sumAbs value + b.sumAbs value)
    rw [pow_succ]
    change _ ≤ g * (1 + u) * _
    linarith

/-- A relative-only budget is at most the weight less the absolute-input scale: the exact sum of
a subtree is at most its absolute-input scale in magnitude. -/
theorem mixedBudget_zero_le_weight (value : α → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (t : ReductionTree α) :
    t.mixedBudget value u 0 ≤ t.weight value u - t.sumAbs value := by
  induction t with
  | leaf x => simp [mixedBudget, sumAbs, eval]
  | node a b ha hb =>
    have hsum := mul_le_mul_of_nonneg_left (add_le_add ha hb) (by linarith : 0 ≤ 1 + u)
    have hexact := mul_le_mul_of_nonneg_left
      (add_le_add (a.abs_eval_add_le_sumAbs value) (b.abs_eval_add_le_sumAbs value)) hu
    change (1 + u) * (a.mixedBudget value u 0 + b.mixedBudget value u 0) +
      u * (|a.eval (· + ·) value| + |b.eval (· + ·) value|) + 0 ≤
      (1 + u) * (a.weight value u + b.weight value u) - (a.sumAbs value + b.sumAbs value)
    linarith

/-- A relative-only budget grows with the depth of the schedule, not with its number of
additions: an input is rounded once at each of the at most `depth` nodes above it. -/
theorem mixedBudget_zero_le_depth (value : α → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (t : ReductionTree α) :
    t.mixedBudget value u 0 ≤ ((1 + u) ^ t.depth - 1) * t.sumAbs value := by
  linarith [t.mixedBudget_zero_le_weight value u hu, t.weight_le_pow_depth value u hu]

/-- The factor of the depth bound is at most the factor of the size bound: no schedule is deeper
than its number of additions. -/
theorem depth_factor_le (value : α → ℝ) (u : ℝ) (hu : 0 ≤ u) (t : ReductionTree α) :
    ((1 + u) ^ t.depth - 1) * t.sumAbs value ≤ ((1 + u) ^ t.nodeCount - 1) * t.sumAbs value :=
  mul_le_mul_of_nonneg_right
    (sub_le_sub_right (pow_le_pow_right₀ (le_add_of_nonneg_right hu) t.depth_le_nodeCount) 1)
    (t.sumAbs_nonneg value)

/-- A relative-only budget is bounded uniformly over all schedules of the same size and scale. -/
theorem mixedBudget_zero_le (value : α → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (t : ReductionTree α) :
    t.mixedBudget value u 0 ≤ ((1 + u) ^ t.nodeCount - 1) * t.sumAbs value :=
  (t.mixedBudget_zero_le_depth value u hu).trans (t.depth_factor_le value u hu)

/-- Under local relative bounds the computed value is at most the weight in magnitude: every
combination grows its operands by at most the factor `1 + u`. -/
theorem abs_eval_le_weight (t : ReductionTree α)
    (combine : β → β → β) (value : α → β) (interpret : β → ℝ)
    (u : ℝ) (hu : 0 ≤ u)
    (h : t.AllNodes combine value (fun x y =>
      |interpret (combine x y) - (interpret x + interpret y)| ≤
        u * (|interpret x| + |interpret y|))) :
    |interpret (t.eval combine value)| ≤ t.weight (interpret ∘ value) u := by
  induction t with
  | leaf x => exact le_rfl
  | node a b ha hb =>
    have hproduct := mul_le_mul_of_nonneg_left (add_le_add (ha h.1) (hb h.2.1)) hu
    have hlocal := h.2.2
    have htriangle := abs_sub_abs_le_abs_sub
      (interpret (combine (a.eval combine value) (b.eval combine value)))
      (interpret (a.eval combine value) + interpret (b.eval combine value))
    have hadd := abs_add_le (interpret (a.eval combine value)) (interpret (b.eval combine value))
    change |interpret (combine (a.eval combine value) (b.eval combine value))| ≤
      (1 + u) * (a.weight (interpret ∘ value) u + b.weight (interpret ∘ value) u)
    linarith [ha h.1, hb h.2.1]

/--
The error of a schedule, input by input: under local relative bounds an input below `d` combining
operations contributes at most `((1 + u) ^ d - 1)` times its magnitude, so the error is at most
`weight - sumAbs = Σ ((1 + u) ^ dᵢ - 1) * |xᵢ|` (`weight_sub_sumAbs`). The depth bound
`abs_eval_sub_exact_le_depth` replaces every `dᵢ` by the largest one.
-/
theorem abs_eval_sub_exact_le_weight (t : ReductionTree α)
    (combine : β → β → β) (value : α → β) (interpret : β → ℝ)
    (u : ℝ) (hu : 0 ≤ u)
    (h : t.AllNodes combine value (fun x y =>
      |interpret (combine x y) - (interpret x + interpret y)| ≤
        u * (|interpret x| + |interpret y|))) :
    |interpret (t.eval combine value) - t.eval (· + ·) (interpret ∘ value)| ≤
      t.weight (interpret ∘ value) u - t.sumAbs (interpret ∘ value) :=
  (t.abs_eval_sub_exact_le_relativeBudget combine value interpret u hu h).trans
    (t.mixedBudget_zero_le_weight (interpret ∘ value) u hu)

/--
The weight bound is attained. The operation that returns `(1 + u)` times the exact sum is within
the relative error `u` of it at every node, and on nonnegative inputs it computes the weight, so
its error is exactly `weight - sumAbs`.
-/
theorem weight_attained (value : α → ℝ) (u : ℝ) (hu : 0 ≤ u) (t : ReductionTree α)
    (hvalue : ∀ x ∈ t.leaves, 0 ≤ value x) :
    t.AllNodes (fun x y => (1 + u) * (x + y)) value (fun x y =>
        |(1 + u) * (x + y) - (x + y)| ≤ u * (|x| + |y|)) ∧
      t.eval (fun x y => (1 + u) * (x + y)) value - t.eval (· + ·) value =
        t.weight value u - t.sumAbs value := by
  refine ⟨AllNodes.of_forall t _ value fun x y => ?_, ?_⟩
  · rw [show (1 + u) * (x + y) - (x + y) = u * (x + y) by ring, abs_mul, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left (abs_add_le x y) hu
  · have hcongr : ∀ (combine : ℝ → ℝ → ℝ) (s : ReductionTree α),
        (∀ x ∈ s.leaves, 0 ≤ value x) →
          s.eval combine value = s.eval combine (fun x => |value x|) := by
      intro combine s
      induction s with
      | leaf x => exact fun hs => (abs_of_nonneg (hs x (by simp [leaves]))).symm
      | node a b ha hb =>
        intro hs
        simp only [eval, ha fun x hx => hs x (by simp [leaves, hx]),
          hb fun x hx => hs x (by simp [leaves, hx])]
    rw [hcongr _ t hvalue, hcongr _ t hvalue]
    rfl

/--
The geometric enclosure in the depth of the schedule: under local relative bounds the error is at
most `((1 + u) ^ depth - 1)` times the absolute-input scale. Over `n` inputs no schedule is
shallower than `⌈log₂ n⌉` (`clog_le_depth`), and the left chain has depth `n - 1`
(`depth_leftChain`), so this is the size bound `abs_eval_sub_exact_le_geometric` for a loop and a
much smaller one for a schedule that pairs its inputs.
-/
theorem abs_eval_sub_exact_le_depth (t : ReductionTree α)
    (combine : β → β → β) (value : α → β) (interpret : β → ℝ)
    (u : ℝ) (hu : 0 ≤ u)
    (h : t.AllNodes combine value (fun x y =>
      |interpret (combine x y) - (interpret x + interpret y)| ≤
        u * (|interpret x| + |interpret y|))) :
    |interpret (t.eval combine value) - t.eval (· + ·) (interpret ∘ value)| ≤
      ((1 + u) ^ t.depth - 1) * t.sumAbs (interpret ∘ value) :=
  (t.abs_eval_sub_exact_le_relativeBudget combine value interpret u hu h).trans
    (t.mixedBudget_zero_le_depth (interpret ∘ value) u hu)

/--
The familiar geometric enclosure depends only on leaf count and absolute-input scale. The relative
premise stays local to this tree, and no global floating-point relative bound is assumed.
`nodeCount = leaves.length - 1` by `length_leaves`.
-/
theorem abs_eval_sub_exact_le_geometric (t : ReductionTree α)
    (combine : β → β → β) (value : α → β) (interpret : β → ℝ)
    (u : ℝ) (hu : 0 ≤ u)
    (h : t.AllNodes combine value (fun x y =>
      |interpret (combine x y) - (interpret x + interpret y)| ≤
        u * (|interpret x| + |interpret y|))) :
    |interpret (t.eval combine value) - t.eval (· + ·) (interpret ∘ value)| ≤
      ((1 + u) ^ t.nodeCount - 1) * t.sumAbs (interpret ∘ value) :=
  (t.abs_eval_sub_exact_le_relativeBudget combine value interpret u hu h).trans
    (t.mixedBudget_zero_le (interpret ∘ value) u hu)

/--
Two schedules over the same multiset of inputs differ by at most the sum of their errors against
the exact sum, whatever bounds those errors have.
-/
theorem abs_eval_sub_eval_le_of_perm {a b : ReductionTree α}
    (combine : β → β → β) (value : α → β) (interpret : β → ℝ)
    (hperm : a.leaves.Perm b.leaves) {errorA errorB : ℝ}
    (ha : |interpret (a.eval combine value) - a.eval (· + ·) (interpret ∘ value)| ≤ errorA)
    (hb : |interpret (b.eval combine value) - b.eval (· + ·) (interpret ∘ value)| ≤ errorB) :
    |interpret (a.eval combine value) - interpret (b.eval combine value)| ≤ errorA + errorB := by
  rw [← eval_add_eq_of_perm hperm (interpret ∘ value), abs_sub_comm] at hb
  simpa only [add_comm] using compose_error ha hb

/-- Two locally bounded schedules over the same multiset share the same geometric enclosure. -/
theorem abs_eval_sub_eval_le_geometric {a b : ReductionTree α}
    (combine : β → β → β) (value : α → β) (interpret : β → ℝ)
    (u : ℝ) (hu : 0 ≤ u) (hperm : a.leaves.Perm b.leaves)
    (ha : a.AllNodes combine value (fun x y =>
      |interpret (combine x y) - (interpret x + interpret y)| ≤
        u * (|interpret x| + |interpret y|)))
    (hb : b.AllNodes combine value (fun x y =>
      |interpret (combine x y) - (interpret x + interpret y)| ≤
        u * (|interpret x| + |interpret y|))) :
    |interpret (a.eval combine value) - interpret (b.eval combine value)| ≤
      2 * (((1 + u) ^ a.nodeCount - 1) * a.sumAbs (interpret ∘ value)) := by
  have eb := b.abs_eval_sub_exact_le_geometric combine value interpret u hu hb
  rw [← nodeCount_eq_of_perm hperm, ← sumAbs_eq_of_perm hperm] at eb
  rw [two_mul]
  exact abs_eval_sub_eval_le_of_perm combine value interpret hperm
    (a.abs_eval_sub_exact_le_geometric combine value interpret u hu ha) eb

end FloatLib.Numerics.ReductionTree
