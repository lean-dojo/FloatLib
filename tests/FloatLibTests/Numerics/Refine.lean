/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Refine.Certificate
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Real

/-!
# Tests of the refinement core

Small instances of `FloatLib.Numerics.Refine`, each checked by the kernel when this module builds:
an arrow and a claim that is wrong; rounding down within `1` of the identity, composed vertically,
side by side and one after the other, and read through the levels; and a certificate whose check
accepts a factor and so refines the spec "divides".
-/

@[expose] public section

namespace FloatLibTests.Numerics.Refine

open FloatLib.Numerics.Refine

/-! ## An arrow, and a claim that is wrong -/

/-- Doubling refines adding a number to itself, to the bits. -/
example : Refines Eq Level.bits (Spec.fn fun n : ℕ => 2 * n) (Spec.fn fun n => n + n) :=
  Refines.fn_iff.mpr fun n _ h => h ▸ Nat.two_mul n

/-- The successor does not refine the identity: `0` is a counterexample. -/
example : ¬ Refines Eq Level.bits (Spec.fn fun n : ℕ => n + 1) (Spec.fn id) :=
  Refines.not_of_counterexample (a := 0) rfl rfl fun _ h h' => by
    simp [Spec.fn] at h h'
    omega

/-- Under a premise the same claim can hold: on the inputs that are `0`, `n + n` is `n`. -/
example : Refines (Given (· = 0)) Level.bits (Spec.fn fun n : ℕ => n + n) (Spec.fn id) :=
  Refines.given_fn_iff.mpr fun n hn => by subst hn; rfl

/-! ## Within `ε`, and the laws -/

/-- Rounding down refines the identity within `1`. -/
theorem floor_within :
    Refines Eq (Level.within (fun n : ℤ => (n : ℝ)) 1) (Spec.fn Int.floor) (Spec.fn id) :=
  Refines.fn_iff.mpr fun x _ h => by
    subst h
    have h₁ := Int.floor_le x
    have h₂ := Int.lt_floor_add_one x
    change dist ((⌊x⌋ : ℤ) : ℝ) x ≤ 1
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

/-- The identity refines adding a half within a half. -/
theorem half_within :
    Refines Eq (Level.within id (1 / 2)) (Spec.fn (id : ℝ → ℝ)) (Spec.fn fun x => x + 1 / 2) :=
  Refines.fn_iff.mpr fun x _ h => by
    subst h
    change dist x (x + 1 / 2) ≤ 1 / 2
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

/-- Vertical composition: within `1`, then within `1/2`, is within `1 + 1/2`, and so within `2`. -/
example : Refines Eq (Level.within (fun n : ℤ => (n : ℝ)) 2) (Spec.fn Int.floor)
    (Spec.fn fun x => x + 1 / 2) :=
  (floor_within.within_trans half_within).mono (fun a _ h => ⟨a, rfl, h⟩)
    (Level.within_mono (by norm_num))

/-- Products: two numbers rounded down are within `1` of the pair. -/
example : Refines Eq (Level.within (Prod.map (fun n : ℤ => (n : ℝ)) fun n : ℤ => (n : ℝ)) 1)
    ((Spec.fn Int.floor).prod (Spec.fn Int.floor)) ((Spec.fn id).prod (Spec.fn id)) :=
  (Level.within_prod (fun n : ℤ => (n : ℝ)) (fun n : ℤ => (n : ℝ)) 1 ▸
    floor_within.prod floor_within).mono (fun _ _ h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
    fun _ _ h => h

/-- Sequencing: any number below the input, then doubled, refines any number below the input, then
added to itself. -/
example : Refines Eq Level.bits
    (Relation.Comp (fun n m : ℕ => m < n) (Spec.fn fun m => 2 * m))
    (Relation.Comp (fun n m : ℕ => m < n) (Spec.fn fun m => m + m)) :=
  (Refines.refl fun n m : ℕ => m < n).seq
    (Refines.fn_iff.mpr fun m _ h => h ▸ Nat.two_mul m)

/-- Levels: a refinement to the bits is one over the reals, and the same value is within any
`ε ≥ 0`; pairs of bits are bits, and reading twice is one reading. -/
example : Refines Eq (Level.reals fun n : ℕ => (n : ℤ)) (Spec.fn fun n : ℕ => 2 * n)
      (Relation.Comp (Spec.fn fun n : ℕ => n + n) (Spec.fn fun n : ℕ => (n : ℤ))) ∧
    Level.within (fun n : ℕ => (n : ℝ)) 1 3 3 ∧
    Spec.prod (Level.bits : ℕ → ℕ → Prop) (Level.bits : ℕ → ℕ → Prop) = Level.bits ∧
    Spec.prod (Level.reals fun n : ℕ => (n : ℤ)) (Level.reals fun n : ℕ => (n : ℤ)) =
      Level.reals (Prod.map (fun n : ℕ => (n : ℤ)) fun n : ℕ => (n : ℤ)) ∧
    Relation.Comp (Level.reals fun n : ℕ => (n : ℤ)) (Level.reals fun n : ℤ => (n : ℚ)) =
      Level.reals (fun n : ℕ => ((n : ℤ) : ℚ)) ∧
    Relation.Comp (Level.reals fun n : ℕ => (n : ℤ)) (Level.within (fun n : ℤ => (n : ℝ)) 1) =
      Level.within (fun n : ℕ => ((n : ℤ) : ℝ)) 1 :=
  ⟨(Refines.fn_iff.mpr fun n _ h => h ▸ Nat.two_mul n).reals_of_bits _,
    Level.within_of_reals zero_le_one 3 3 rfl, Level.bits_prod, Level.reals_prod _ _,
    Level.reals_comp _ _, Level.reals_comp_within _ _ 1⟩

/-- A refinement to the bits, then one at a level, is one at that level, and the other way. -/
example : Refines (Relation.Comp Eq Eq) Level.bits (Spec.fn fun n : ℕ => 2 * n)
    (Spec.fn fun n => n + n) :=
  (Refines.fn_iff.mpr fun n _ h => h ▸ Nat.two_mul n).trans_bits (Refines.refl _)

/-! ## A certificate -/

/-- The check that `w` is a factor: `a = b * w`. -/
def factor : Certificate ℕ (fun a b : ℕ => b ∣ a) where
  check a b w := a == b * w
  sound a b w h := ⟨w, by simpa using h⟩

/-- Whatever returns a number with an accepted factor returns a divisor, and so a number at most
the input when the input is positive. -/
example : Refines (Given (0 < ·)) Level.bits
    (factor.accepted fun a bw => bw = (1, a)) (fun a b : ℕ => b ≤ a) :=
  factor.refines_at _ fun _ _ ha b hb => ⟨b, ha.2 ▸ Nat.le_of_dvd ha.1 hb, rfl⟩

end FloatLibTests.Numerics.Refine
