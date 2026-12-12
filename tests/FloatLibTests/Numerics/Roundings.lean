/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

import FloatLib.Numerics.Enclosure.Expression.BackendsProof
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination

/-!
# Backends with separate roundings

`Backend.ofRoundings` rounds algebraic results, quotients and elementary results with three
rounders of its own. The backend here keeps the algebra exact and rounds quotients and elementary
results outward to integers, so each example shows which rounder an operation used. Then come
rejected domains, the soundness theorem applied to a real inequality, and `ofRounding` as the
member of the family with one rounder. The last examples use the same endpoint simplifications
as the logarithm enclosure in SymLean, the panel bounds in PDEAtlas and a power bound in TorchLean.
-/

namespace FloatLibTests.Numerics.Roundings

open FloatLib.Numerics FloatLib.Numerics.Interval

/-- Outward rounding of a rational to the integers around it. -/
def integers : OutwardRounding ℚ ℚ :=
  OutwardRounding.ofCandidates some fun q => ⟨(q.floor : ℚ), (q.ceil : ℚ)⟩

/-- Exact algebra, with quotients and elementary results rounded outward to integers. -/
def mixed : Backend ℚ :=
  Backend.ofRoundings .exact integers integers
    (Backend.elementaryBounds? {})

/-- The three rounders of `mixed` read endpoints alike, so it is sound. -/
theorem mixed_sound : mixed.Sound :=
  Backend.ofRoundings_sound _ _ _ _ rfl rfl (Backend.containsReal_elementaryBounds? {})

/-! ## Exact endpoints -/

example (value : ℕ) : (OutwardRounding.exact (α := ℕ)).enclose? value =
    some (Interval.point value) := rfl

example : (OutwardRounding.exact (α := ℚ)).enclose? (1 / 3) =
    some (RationalInterval.mk (1 / 3) (1 / 3)) := rfl

example : ¬(RationalInterval.mk 2 1).Contains (3 / 2) := by
  norm_num [RationalInterval.Contains]

example (lower upper : ℚ) (x : ℝ) :
    RationalInterval.Contains ⟨lower, upper⟩ x ↔ (lower : ℝ) ≤ x ∧ x ≤ upper := Iff.rfl

example (interval : RationalInterval) : RationalInterval.mk interval.lo interval.hi = interval :=
  RationalInterval.recOn (motive := fun box => RationalInterval.mk box.lo box.hi = box)
    interval fun _ _ => rfl

example (box : RationalInterval) : box.add (box.scaleNonnegative 0) = box := by
  simp only [RationalInterval.add_def, RationalInterval.scaleNonnegative_def, zero_mul, add_zero]

example (box : RationalInterval) : box.neg.neg = box := by
  simp only [RationalInterval.neg, neg_neg]

example (left right : RationalInterval) : left.sub right = left.add right.neg := rfl

example (box : Interval ℚ) (x : ℝ) :
    box.ContainsReal OutwardRounding.exact.decode x ↔ (box.lo : ℝ) ≤ x ∧ x ≤ box.hi := by simp

example (config : Backend.Config) (box : Interval ℚ) (x : ℝ) :
    box.ContainsReal (Backend.rational config).decode x ↔ (box.lo : ℝ) ≤ x ∧ x ≤ box.hi := by simp

/-! ## Each operation uses its own rounder -/

-- Sums and powers stay exact.
example : mixed.binary? .add ⟨1 / 3, 1 / 3⟩ ⟨1 / 3, 1 / 3⟩ = some ⟨2 / 3, 2 / 3⟩ := by
  decide +kernel

example : mixed.unary? (.pow 2) ⟨-1 / 2, 1 / 3⟩ = some ⟨0, 1 / 4⟩ := by decide +kernel

-- Quotients and reciprocals are rounded to integers.
example : mixed.binary? .div ⟨1, 1⟩ ⟨3, 3⟩ = some ⟨0, 1⟩ := by decide +kernel

example : mixed.unary? .inv ⟨-3, -2⟩ = some ⟨-1, 0⟩ := by decide +kernel

-- So is the exponential: `e` lies between 2 and 3.
example : mixed.unary? .exp ⟨1, 1⟩ = some ⟨2, 3⟩ := by decide +kernel

/-! ## Rejected domains -/

-- The table has no logarithm for a range that reaches below zero.
example : mixed.unary? .log ⟨-1, 1⟩ = none := by decide +kernel

-- Neither a reciprocal nor a quotient has an enclosure when the denominator can be zero.
example :
    mixed.unary? .inv ⟨-1, 1⟩ = none ∧ mixed.binary? .div ⟨1, 1⟩ ⟨0, 1⟩ = none := by
  decide +kernel

-- A table that encloses nothing rejects every elementary operation and leaves the rest alone.
example :
    (Backend.ofRoundings integers integers integers fun _ _ => none).unary? .sqrt ⟨4, 4⟩ =
        none ∧
      (Backend.ofRoundings integers integers integers fun _ _ => none).unary? .abs ⟨-4, 1⟩ =
        some ⟨0, 4⟩ := by
  decide +kernel

/-! ## Soundness -/

/-- The expression `exp x / 3`. -/
def expThird : Expr :=
  .binary .div (.unary .exp (.var 0)) (.const 3)

/-- On `[0, 1]` the exponential is rounded to `[1, 3]` and the quotient by 3 to `[0, 1]`. -/
theorem expThird_eval : expThird.eval? mixed (fun _ => some ⟨0, 1⟩) = some ⟨0, 1⟩ := by
  decide +kernel

-- So `exp x / 3 ≤ 1` for every real `x` in `[0, 1]`.
example (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) : Real.exp x / 3 ≤ 1 := by
  have h := expThird.containsReal_eval? mixed_sound (values := fun _ => x)
    (fun _ I hI => by
      cases hI
      exact (containsReal_some_iff _ x).2 (by simpa using hx))
    expThird_eval
  simpa [expThird, Expr.eval, UnaryOp.eval, BinaryOp.eval] using
    ((containsReal_some_iff _ _).1 h).2

/-! ## One rounder for everything -/

-- `ofRounding` is the member of the family with one rounder and the table `elementaryBounds?`,
-- and `rational` is that member with exact endpoints. So they share one operation table.
example {α : Type*} (R : OutwardRounding α ℚ) (config : Backend.Config) :
    Backend.ofRounding R config = Backend.ofRoundings R R R (Backend.elementaryBounds? config) :=
  rfl

/-! ## Endpoint reductions in downstream proofs -/

/-- Negating the argument leaves the radius of the logarithm enclosure unchanged. -/
theorem radius_neg (arg : ℚ) (degree : ℕ) :
    Enclosure.logOneSubRadius (-arg) degree = Enclosure.logOneSubRadius arg degree := by
  simp [Enclosure.logOneSubRadius_def]

/-- Both endpoints of SymLean's logarithm reduce to its odd-sum identity. -/
theorem symlean_logSeries (value : ℚ) (degree : ℕ) (oddSum : ℚ → ℕ → ℚ)
    (hsum : ∀ arg, Enclosure.logOneSubTaylor arg degree - Enclosure.logOneSubTaylor (-arg) degree =
      2 * oddSum arg ((degree + 1) / 2)) :
    (Enclosure.logSeries value degree).lo =
        2 * oddSum ((value - 1) / (value + 1)) ((degree + 1) / 2) -
          2 * Enclosure.logOneSubRadius ((value - 1) / (value + 1)) degree ∧
      (Enclosure.logSeries value degree).hi =
        2 * oddSum ((value - 1) / (value + 1)) ((degree + 1) / 2) +
          2 * Enclosure.logOneSubRadius ((value - 1) / (value + 1)) degree := by
  constructor <;>
    simp only [Enclosure.logSeries_def, Enclosure.logOneSub, RationalInterval.around_def,
      RationalInterval.sub, RationalInterval.add_def, RationalInterval.neg, radius_neg] <;>
    linear_combination hsum ((value - 1) / (value + 1))

/-- Multiplication soundness for PDEAtlas's rational rounder yields the real endpoints. -/
theorem pde_product {left right product : Interval ℚ} {first second : ℝ}
    (hmul : mul? Interval.Internal.rationalOutwardRounding left right = some product)
    (hleft : left.ContainsReal some first) (hright : right.ContainsReal some second) :
    (product.lo : ℝ) ≤ first * second ∧ first * second ≤ product.hi := by
  simpa [Interval.Internal.rationalOutwardRounding] using
    containsReal_mul? Interval.Internal.rationalOutwardRounding hmul hleft hright

/-- Sound evaluation of both PDEAtlas panel coordinates gives containment with decoder `some`. -/
theorem pde_panel (config : Backend.Config) (coordinate : ℝ → ℝ) (translation : ℝ)
    (coordinateExpr : Fin 2 → Expr) (point : ℕ → ℝ) (env : ℕ → Option (Interval ℚ))
    (hmap : ∀ i, (coordinateExpr i).eval (fun j ↦ if j < 2 then point j else 0) =
      ![coordinate (point 0), coordinate (point 1 + translation)] i)
    (henv : ∀ j box, env j = some box → box.ContainsReal some (if j < 2 then point j else 0))
    {radial axial : Interval ℚ}
    (hr : (coordinateExpr 0).eval? (Backend.rational config) env = some radial)
    (ha : (coordinateExpr 1).eval? (Backend.rational config) env = some axial) :
    radial.ContainsReal some (coordinate (point 0)) ∧
      axial.ContainsReal some (coordinate (point 1 + translation)) := by
  let values := fun j ↦ if j < 2 then point j else 0
  have henv' : ∀ j box, env j = some box → box.ContainsReal some (values j) := henv
  constructor
  · have h := (coordinateExpr 0).containsReal_eval? (Backend.rational_sound config) henv' hr
    simpa only [Backend.rational, Backend.ofRounding, Backend.ofRoundings,
      Interval.Internal.rationalOutwardRounding, values, hmap, Matrix.cons_val_zero] using h
  · have h := (coordinateExpr 1).containsReal_eval? (Backend.rational_sound config) henv' ha
    simpa only [Backend.rational, Backend.ofRounding, Backend.ofRoundings,
      Interval.Internal.rationalOutwardRounding, values, hmap, Matrix.cons_val_one,
      Matrix.cons_val_zero] using h

/-- In TorchLean's power enclosure, zero raised to zero belongs to the singleton at one;
for nonzero rational exponents, `Real.zero_rpow` puts the value in the singleton at zero. -/
theorem torch_point_power (input : Interval ℚ) (exponent : ℚ) (hzero : input.lo = 0) :
    (exponent = 0 → (Interval.point (1 : ℚ)).ContainsReal some
      ((input.lo : ℝ) ^ (exponent : ℝ))) ∧
    (exponent ≠ 0 → (Interval.point (0 : ℚ)).ContainsReal some
      ((input.lo : ℝ) ^ (exponent : ℝ))) := by
  constructor <;> intro hexponent
  · simp [hexponent]
  · have hcast : (exponent : ℝ) ≠ 0 := by exact_mod_cast hexponent
    simp [hzero, Real.zero_rpow hcast]

end FloatLibTests.Numerics.Roundings
