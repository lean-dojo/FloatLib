/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.Payload.Proof
public import FloatLib.Floats.Formats.BinaryInterchange.Reduction.Tree
public import FloatLib.Floats.Formats.BinaryInterchange.Reduction.Tree.Extrema
public import FloatLibTests.Conformance.Numerics.Reduction
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# What a schedule changes, and what each input costs

The first section applies `ReductionTree.eval_eq_of_perm` and its siblings: integer sums that
wrap, `min`, `gcd` and bitwise operations give one value on every schedule, an associative
operation such as list concatenation needs the inputs in the same order, and a floating-point
`minimumNumber` gives one number although its words can differ in a NaN payload.

The second section reads the depth of each input off a schedule and applies the weight bound: in
a loop over four inputs the first two are rounded three times and the last once, and the bound
gives each input its own factor. The third section applies the bounds to IEEE trees, in the
default attribute and in every attribute from a bound on the inputs alone.

The last section takes the statements a caller proved for its own tree type, a bracketing of an
interval of units, and derives each from one application of the library's theorem.
-/

@[expose] public section

namespace FloatLibTests.Conformance.Numerics.Schedules

open FloatLib.Numerics
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLibTests.Conformance.Numerics.Reduction

/-- Four inputs added one by one, `((x₀ + x₁) + x₂) + x₃`. -/
private abbrev chain : ReductionTree ℕ := ReductionTree.leftChain 0 [1, 2, 3]

/-- The same four inputs added one by one from the right, `x₀ + (x₁ + (x₂ + x₃))`. -/
private abbrev rightChain : ReductionTree ℕ :=
  .node (.leaf 0) (.node (.leaf 1) (.node (.leaf 2) (.leaf 3)))

/-- The four inputs added in pairs, in another order, `(x₃ + x₁) + (x₀ + x₂)`. -/
private abbrev pairs : ReductionTree ℕ :=
  .node (.node (.leaf 3) (.leaf 1)) (.node (.leaf 0) (.leaf 2))

/-! ## Operations that do not see the schedule -/

/-- A sum of 32-bit integers that wraps is the same in every order. -/
example (value : ℕ → BitVec 32) : chain.eval (· + ·) value = pairs.eval (· + ·) value :=
  ReductionTree.eval_eq_of_perm (· + ·) (by decide) value

/-- So are a minimum, a greatest common divisor and a bitwise exclusive or. -/
example (value : ℕ → ℤ) : chain.eval min value = pairs.eval min value :=
  ReductionTree.eval_eq_of_perm min (by decide) value

example (value : ℕ → ℕ) : chain.eval Nat.gcd value = pairs.eval Nat.gcd value :=
  ReductionTree.eval_eq_of_perm Nat.gcd (by decide) value

example (value : ℕ → ℕ) : chain.eval (· ^^^ ·) value = pairs.eval (· ^^^ ·) value :=
  ReductionTree.eval_eq_of_perm (· ^^^ ·) (by decide) value

/-- Concatenation is associative and not commutative: the parentheses do not matter. -/
example (value : ℕ → List ℕ) : chain.eval (· ++ ·) value = rightChain.eval (· ++ ·) value :=
  ReductionTree.eval_eq_of_leaves_eq (· ++ ·) (by decide) value

-- The order of the inputs does.
example : chain.eval (· ++ ·) (fun i => [i]) ≠ pairs.eval (· ++ ·) (fun i => [i]) := by decide

/-- An observation that turns the operation into a commutative and associative one sees no
schedule. Concatenation is not commutative, but its length is a sum: the four lists concatenated
in any order and with any parentheses have one length. -/
example (value : ℕ → List ℕ) :
    (chain.eval (· ++ ·) value).length = (pairs.eval (· ++ ·) value).length :=
  ReductionTree.apply_eval_eq_of_perm (· ++ ·) List.length (· + ·) value
    (.of_forall _ _ _ fun _ _ => List.length_append)
    (.of_forall _ _ _ fun _ _ => List.length_append) (by decide)

/-- The premise is asked only at the nodes of the two schedules: when every addition they
perform is exact, they return the same real value. -/
example {fmt : FloatFormat} (a b : ReductionTree (Model fmt)) (hperm : a.leaves.Perm b.leaves)
    (ha : a.AllNodes Model.add id fun x y =>
      Model.toReal (Model.add x y) = Model.toReal x + Model.toReal y)
    (hb : b.AllNodes Model.add id fun x y =>
      Model.toReal (Model.add x y) = Model.toReal x + Model.toReal y) :
    Model.toReal (a.eval Model.add id) = Model.toReal (b.eval Model.add id) :=
  ReductionTree.apply_eval_eq_of_perm _ Model.toReal (· + ·) id ha hb hperm

/-- Two binary16 NaNs with the payloads `1` and `2`. -/
private abbrev nan (payload : ℕ) : Model .binary16 := Model.ofNatBits (0x7e00 + payload)

-- The word that `minimumNumber` returns on two NaNs depends on their order.
example : (Model.minimumNumber (nan 1) (nan 2)).toNatBits = 0x7e01 ∧
    (Model.minimumNumber (nan 2) (nan 1)).toNatBits = 0x7e02 := by decide +kernel

/-- As a number it does not, on any schedule, and neither does `maximumNumber`. -/
example (value : ℕ → Model .binary16) :
    Model.number? (chain.eval (fun x y => Model.minimumNumber x y) value) =
        Model.number? (pairs.eval (fun x y => Model.minimumNumber x y) value) ∧
      Model.number? (chain.eval (fun x y => Model.maximumNumber x y) value) =
        Model.number? (pairs.eval (fun x y => Model.maximumNumber x y) value) :=
  ⟨Model.ReductionTree.number?_eval_minimumNumber_of_perm (by decide) value,
    Model.ReductionTree.number?_eval_maximumNumber_of_perm (by decide) value⟩

/-! ## The depth of each input -/

/-- In the loop the first two inputs pass through three additions and the last through one. In
pairs every input passes through two. -/
example : chain.depths = [3, 3, 2, 1] ∧ pairs.depths = [2, 2, 2, 2] := by decide

/-- The depths of a loop of any length. -/
example (init : ℝ) (inputs : List ℝ) :
    (ReductionTree.leftChain init inputs).depths =
      inputs.length :: (List.range' 1 inputs.length).reverse :=
  ReductionTree.depths_leftChain init inputs

/-- The depth of a schedule is its largest entry, there is one entry per input, and the entries
do not depend on the values. -/
example (t : ReductionTree ℕ) (f : ℕ → ℝ) :
    t.depth ∈ t.depths ∧ (∀ d ∈ t.depths, d ≤ t.depth) ∧ t.depths.length = t.leaves.length ∧
      (t.map f).depths = t.depths :=
  ⟨t.depth_mem_depths, fun _ h => ReductionTree.le_depth_of_mem_depths h, t.length_depths,
    t.depths_map f⟩

/-- The weight of the loop over four inputs, input by input. -/
example (value : ℕ → ℝ) (u : ℝ) :
    chain.weight value u = (1 + u) ^ 3 * |value 0| + (1 + u) ^ 3 * |value 1| +
      (1 + u) ^ 2 * |value 2| + (1 + u) ^ 1 * |value 3| := by
  rw [ReductionTree.weight_eq_sum, show chain.leaves = [0, 1, 2, 3] by decide,
    show chain.depths = [3, 3, 2, 1] by decide]
  simp [add_assoc]

/-- The error of the loop, input by input: the factors are `(1 + u) ^ 3 - 1` for the first two
inputs, `(1 + u) ^ 2 - 1` for the third and `u` for the last, where the depth bound has
`(1 + u) ^ 3 - 1` for all four. -/
example (combine : ℝ → ℝ → ℝ) (value : ℕ → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (h : chain.AllNodes combine value (fun x y => |combine x y - (x + y)| ≤ u * (|x| + |y|))) :
    |chain.eval combine value - chain.eval (· + ·) value| ≤
      ((1 + u) ^ 3 - 1) * |value 0| + ((1 + u) ^ 3 - 1) * |value 1| +
        ((1 + u) ^ 2 - 1) * |value 2| + u * |value 3| := by
  have hbound := chain.abs_eval_sub_exact_le_weight combine value id u hu h
  rw [ReductionTree.weight_sub_sumAbs, show chain.leaves = [0, 1, 2, 3] by decide,
    show chain.depths = [3, 3, 2, 1] by decide] at hbound
  simpa [add_assoc] using hbound

/-- The weight lies between the absolute-input scale and `(1 + u) ^ depth` times it, it bounds
the computed value, and the relative budget is below `weight - sumAbs`. -/
example (t : ReductionTree ℕ) (combine : ℝ → ℝ → ℝ) (value : ℕ → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (h : t.AllNodes combine value (fun x y => |combine x y - (x + y)| ≤ u * (|x| + |y|))) :
    t.sumAbs value ≤ t.weight value u ∧ t.weight value u ≤ (1 + u) ^ t.depth * t.sumAbs value ∧
      |t.eval combine value| ≤ t.weight value u ∧
      t.mixedBudget value u 0 ≤ t.weight value u - t.sumAbs value :=
  ⟨t.sumAbs_le_weight value u hu, t.weight_le_pow_depth value u hu,
    t.abs_eval_le_weight combine value id u hu h, t.mixedBudget_zero_le_weight value u hu⟩

/-- The weight bound is attained on every schedule with nonnegative inputs, by an operation that
meets the local bound. -/
example (t : ReductionTree ℕ) (value : ℕ → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (hvalue : ∀ x ∈ t.leaves, 0 ≤ value x) :
    ∃ combine : ℝ → ℝ → ℝ,
      t.AllNodes combine value (fun x y => |combine x y - (x + y)| ≤ u * (|x| + |y|)) ∧
        |t.eval combine value - t.eval (· + ·) value| = t.weight value u - t.sumAbs value := by
  obtain ⟨hnodes, herror⟩ := t.weight_attained value u hu hvalue
  exact ⟨_, hnodes, by
    rw [herror, abs_of_nonneg (sub_nonneg.mpr (t.sumAbs_le_weight value u hu))]⟩

/-! ## IEEE trees -/

/-- The binary16 schedule `(2048 + 1) - 2048`: the first two inputs are rounded twice and the
last once, and the result is at most the weight in magnitude. -/
example : |Model.toReal (cancellation.eval Model.add id) -
      (cancellation.leaves.map Model.toReal).sum| ≤
        cancellation.weight Model.toReal (Model.unitRoundoffAt .binary16) -
          cancellation.sumAbs Model.toReal ∧
    |Model.toReal (cancellation.eval Model.add id)| ≤
      cancellation.weight Model.toReal (Model.unitRoundoffAt .binary16) :=
  ⟨Model.ReductionTree.abs_toReal_eval_sub_sum_le_weight cancellation (by decide)
      cancellation_finite,
    Model.ReductionTree.abs_toReal_eval_le_weight cancellation (by decide) cancellation_finite⟩

/-- From a bound on the inputs alone, in every rounding attribute: finite inputs with
`(1 + u) ^ depth * Σ|xᵢ|` within the largest finite value add without overflow, and the result
meets the bound by the depth of each input and the bound by the depth of the schedule. -/
example {fmt : FloatFormat} (hfmt : fmt.isIEEE = true) (mode : Model.IEEERoundingMode)
    (t : ReductionTree (Model fmt)) (hleaves : ∀ x ∈ t.leaves, Model.isFinite x = true)
    (hbound : (1 + Model.unitRoundoffIn fmt mode) ^ t.depth * t.sumAbs Model.toReal ≤
      Model.toReal (Model.posMaxFinite fmt)) :
    Model.isFinite (t.eval (fun x y => Model.add x y (mode := mode)) id) = true ∧
      |Model.toReal (t.eval (fun x y => Model.add x y (mode := mode)) id) -
          (t.leaves.map Model.toReal).sum| ≤
        t.weight Model.toReal (Model.unitRoundoffIn fmt mode) - t.sumAbs Model.toReal ∧
      |Model.toReal (t.eval (fun x y => Model.add x y (mode := mode)) id) -
          (t.leaves.map Model.toReal).sum| ≤
        ((1 + Model.unitRoundoffIn fmt mode) ^ t.depth - 1) * t.sumAbs Model.toReal := by
  have hrange : Model.ReductionTree.InRange mode t :=
    Model.ReductionTree.inRange_of_weight_le hfmt hleaves
      ((t.weight_le_pow_depth _ _ (Model.unitRoundoffIn_pos fmt mode).le).trans hbound)
  exact ⟨hrange.isFinite_eval hfmt,
    Model.ReductionTree.abs_toReal_eval_sub_sum_le_weight_mode hfmt hrange,
    Model.ReductionTree.abs_toReal_eval_sub_sum_le_depth_mode hfmt hrange⟩

/-- In the default attribute a schedule within range is a finite execution. -/
example {fmt : FloatFormat} (hfmt : fmt.isIEEE = true) (t : ReductionTree (Model fmt))
    (h : Model.ReductionTree.InRange .nearest t) : Model.ReductionTree.FiniteEval t :=
  h.finiteEval hfmt

/-- The naturals up to `1024` as binary16 words. -/
private abbrev word (n : ℕ) : Model .binary16 := ((n : ℕ) : Model .binary16)

/-- A natural up to `1024` is a finite binary16 word with that value. -/
private theorem word_spec {n : ℕ} (hn : n ≤ 1024) :
    Model.isFinite (word n) = true ∧ Model.toReal (word n) = n :=
  Model.toReal_natCast_of_le (fmt := .binary16) (by decide) (by decide) hn

/-- The binary16 schedule `(1 + 2) + 3` rounded toward positive infinity is within range: its
weight `(1 + 2 ^ -10) ^ 2 * 3 + (1 + 2 ^ -10) * 3` is far below the largest finite value
`65504`. -/
example : Model.ReductionTree.InRange .up
    (.node (.node (.leaf (word 1)) (.leaf (word 2))) (.leaf (word 3))) := by
  have hmax : Model.toReal (Model.posMaxFinite .binary16) = (2047 : ℝ) * 2 ^ (5 : ℤ) :=
    mod_cast Model.toReal_posMaxFinite_of_eq .binary16 (significand := 2047) (exponent := 5)
      (by decide +kernel) (by decide)
  have hu : Model.unitRoundoffIn .binary16 .up = 2 * (2 : ℝ) ^ (-11 : ℤ) := by
    rw [Model.unitRoundoffIn, Model.unitRoundoffAt_eq]
    norm_num [Model.IEEERoundingMode.halfUlps, FloatFormat.binary16]
  refine Model.ReductionTree.inRange_of_weight_le (by decide) (fun x hx => ?_) ?_
  · simp only [ReductionTree.leaves, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact (word_spec (by decide)).1
  · rw [ReductionTree.weight_node, ReductionTree.weight_node, ReductionTree.weight_leaf,
      ReductionTree.weight_leaf, ReductionTree.weight_leaf, (word_spec (n := 1) (by decide)).2,
      (word_spec (n := 2) (by decide)).2, (word_spec (n := 3) (by decide)).2, hu, hmax]
    norm_num

/-! ## The forms a caller proved for itself -/

/-- A caller's own tree type: a bracketing of the units `i, …, j - 1`, whose leaves are those
units in order. -/
inductive Bracket : ℕ → ℕ → Type
  /-- Unit `i` alone. -/
  | leaf (i : ℕ) : Bracket i (i + 1)
  /-- Combine the partial results of `[i, k)` and `[k, j)`. -/
  | node {i k j : ℕ} (left : Bracket i k) (right : Bracket k j) : Bracket i j

namespace Bracket

variable {β : Type*}

/-- A bracketing covers at least one unit. -/
theorem lt : {i j : ℕ} → Bracket i j → i < j
  | _, _, leaf i => Nat.lt_succ_self i
  | _, _, node l r => Nat.lt_trans l.lt r.lt

/-- The caller's depth. -/
def depth : {i j : ℕ} → Bracket i j → ℕ
  | _, _, leaf _ => 0
  | _, _, node l r => max l.depth r.depth + 1

/-- The bracketing as a reduction tree over its units. -/
def tree : {i j : ℕ} → Bracket i j → ReductionTree ℕ
  | _, _, leaf i => .leaf i
  | _, _, node l r => .node l.tree r.tree

/-- The caller's evaluation. -/
def eval (combine : β → β → β) (v : ℕ → β) : {i j : ℕ} → Bracket i j → β
  | _, _, leaf i => v i
  | _, _, node l r => combine (l.eval combine v) (r.eval combine v)

/-- The caller's weight, by its own recursion. -/
noncomputable def weight (u : ℝ) (x : ℕ → ℝ) : {i j : ℕ} → Bracket i j → ℝ
  | _, _, leaf i => |x i|
  | _, _, node l r => (1 + u) * (weight u x l + weight u x r)

/-- The caller's local premise. -/
def RoundsWithin (combine : β → β → β) (value : β → ℝ) (u : ℝ) (v : ℕ → β) {i j : ℕ}
    (t : Bracket i j) : Prop :=
  t.tree.AllNodes combine v fun a b =>
    |value (combine a b) - (value a + value b)| ≤ u * (|value a| + |value b|)

/-- The caller's finiteness certificate. -/
def Finite {fmt : FloatFormat} (v : ℕ → Model fmt) : {i j : ℕ} → Bracket i j → Prop
  | _, _, leaf i => Model.isFinite (v i) = true
  | _, _, node l r => Finite v l ∧ Finite v r ∧
      Model.isFinite (l.eval (· + ·) v + r.eval (· + ·) v) = true

/-! The bridges between the caller's recursions and the tree. -/

theorem depth_tree : {i j : ℕ} → (t : Bracket i j) → t.tree.depth = t.depth
  | _, _, leaf _ => rfl
  | _, _, node l r => by rw [tree, ReductionTree.depth, depth, depth_tree l, depth_tree r]

theorem leaves_tree : {i j : ℕ} → (t : Bracket i j) → t.tree.leaves = List.range' i (j - i)
  | _, _, leaf i => by simp [tree, ReductionTree.leaves]
  | i, j, @node _ k _ l r => by
    have hl := l.lt
    have hr := r.lt
    have hk : List.range' k (j - k) = List.range' (i + (k - i)) (j - k) := by
      rw [Nat.add_sub_cancel' (Nat.le_of_lt hl)]
    rw [tree, ReductionTree.leaves, leaves_tree l, leaves_tree r, hk, List.range'_append_1]
    congr 1
    omega

theorem eval_tree (combine : β → β → β) (v : ℕ → β) :
    {i j : ℕ} → (t : Bracket i j) → t.tree.eval combine v = t.eval combine v
  | _, _, leaf _ => rfl
  | _, _, node l r => by
    rw [tree, ReductionTree.eval, eval, eval_tree combine v l, eval_tree combine v r]

theorem eval_add_eq_sum {R : Type*} [AddCommMonoid R] (v : ℕ → R) {i j : ℕ} (t : Bracket i j) :
    t.eval (· + ·) v = ∑ u ∈ Finset.Ico i j, v u := by
  rw [← eval_tree, ReductionTree.eval_add_eq_sum, leaves_tree]
  rfl

theorem weight_tree (u : ℝ) (x : ℕ → ℝ) :
    {i j : ℕ} → (t : Bracket i j) → t.tree.weight x u = weight u x t
  | _, _, leaf _ => rfl
  | _, _, node l r => by
    rw [tree, ReductionTree.weight_node, weight_tree u x l, weight_tree u x r, weight]

theorem finiteEval_tree {fmt : FloatFormat} {v : ℕ → Model fmt} :
    {i j : ℕ} → {t : Bracket i j} → Finite v t → Model.ReductionTree.FiniteEval (t.tree.map v)
  | _, _, leaf _, h => h
  | _, _, node l r, h => by
    refine ⟨finiteEval_tree h.1, finiteEval_tree h.2.1, ?_⟩
    change Model.isFinite (Model.add ((l.tree.map v).eval Model.add id)
      ((r.tree.map v).eval Model.add id)) = true
    rw [ReductionTree.eval_map, ReductionTree.eval_map, Function.id_comp, eval_tree, eval_tree]
    exact h.2.2

/-! The caller's statements, each from one application. -/

/-- The error of a bracketing, unit by unit. -/
theorem error_le_weight (combine : β → β → β) (value : β → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (v : ℕ → β) {i j : ℕ} (t : Bracket i j) (h : RoundsWithin combine value u v t) :
    |value (t.eval combine v) - ∑ k ∈ Finset.Ico i j, value (v k)| ≤
      weight u (fun k => value (v k)) t - ∑ k ∈ Finset.Ico i j, |value (v k)| := by
  simpa only [eval_tree, eval_add_eq_sum, weight_tree, ReductionTree.sumAbs, Function.comp_def]
    using t.tree.abs_eval_sub_exact_le_weight combine v value u hu h

/-- The error of a bracketing of depth `d`. -/
theorem error_le_depth (combine : β → β → β) (value : β → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (v : ℕ → β) {i j : ℕ} (t : Bracket i j) (h : RoundsWithin combine value u v t) :
    |value (t.eval combine v) - ∑ k ∈ Finset.Ico i j, value (v k)| ≤
      ((1 + u) ^ t.depth - 1) * ∑ k ∈ Finset.Ico i j, |value (v k)| := by
  simpa only [eval_tree, eval_add_eq_sum, depth_tree, ReductionTree.sumAbs, Function.comp_apply]
    using t.tree.abs_eval_sub_exact_le_depth combine v value u hu h

/-- IEEE sums in any bracketing. -/
theorem ieee_error_le_depth {fmt : FloatFormat} (hfmt : fmt.isIEEE = true) (v : ℕ → Model fmt)
    {i j : ℕ} (t : Bracket i j) (h : Finite v t) :
    |Model.toReal (t.eval (· + ·) v) - ∑ k ∈ Finset.Ico i j, Model.toReal (v k)| ≤
      ((1 + Model.unitRoundoffAt fmt) ^ t.depth - 1) *
        ∑ k ∈ Finset.Ico i j, |Model.toReal (v k)| := by
  have hbound := Model.ReductionTree.abs_toReal_eval_sub_sum_le_depth (t.tree.map v) hfmt
    (finiteEval_tree h)
  simp only [← ReductionTree.eval_add_eq_sum, ReductionTree.eval_map, ReductionTree.depth_map,
    ReductionTree.sumAbs, Function.id_comp, eval_tree, eval_add_eq_sum, depth_tree,
    Function.comp_apply] at hbound
  exact hbound

end Bracket

/-- A caller's schedule over the ranks `0, …, N - 1`: a tree whose leaves are each rank once. -/
structure Schedule (N : ℕ) where
  /-- The order of combination. -/
  tree : ReductionTree (Fin N)
  /-- Every rank is a leaf once. -/
  covers : tree.leaves.Perm (List.finRange N)

variable {N : ℕ} {α β : Type*}

/-- With a commutative and associative operation every two schedules give the same value. -/
theorem Schedule.eval_eq_of_comm (op : α → α → α) [Std.Commutative op] [Std.Associative op]
    (s t : Schedule N) (x : Fin N → α) : s.tree.eval op x = t.tree.eval op x :=
  ReductionTree.eval_eq_of_perm op (s.covers.trans t.covers.symm) x

/-- What an observation sees does not depend on the schedule when it turns the operation into a
commutative and associative one. -/
theorem Schedule.obs_eval_eq (op : α → α → α) (obs : α → β) (g : β → β → β)
    [Std.Commutative g] [Std.Associative g] (h : ∀ a b, obs (op a b) = g (obs a) (obs b))
    (s t : Schedule N) (x : Fin N → α) : obs (s.tree.eval op x) = obs (t.tree.eval op x) :=
  ReductionTree.apply_eval_eq_of_perm op obs g x (.of_forall _ _ _ h) (.of_forall _ _ _ h)
    (s.covers.trans t.covers.symm)

end FloatLibTests.Conformance.Numerics.Schedules
