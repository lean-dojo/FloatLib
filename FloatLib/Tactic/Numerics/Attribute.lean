/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import Aesop
public import Mathlib.Tactic.Attr.Register -- shake: keep (public reexport)
public import Lean.Meta.Tactic.Simp

/-!
# Attributes for representation-independent numerical automation

We declare the attributes on their own, so numerical families can register semantic and concrete
rules without importing the tactic implementation. Semantic rules must be proved equations or
equivalences. Concrete reduction rules are used only in the separate closed-term phase.
-/

declare_aesop_rule_sets [Numerics]

public meta section

/-- Representation-independent semantic rewrites used by `numerics`. -/
register_simp_attr numerics_simps

/-- Routine finiteness, range, and operation-precondition rewrites used by `numerics`. -/
register_simp_attr numerics_side

/-- Concrete carrier and decoder reductions used by `numerics_reduce` and `numerics!`. -/
register_simp_attr numerics_reduction
