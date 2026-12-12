/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import FloatLib.Floats.Formats.DecimalInterchange.Algebraic.Root.Runtime

/-!
# Decimal square root by exact squared comparisons

The magnitude is `rootMagnitude` at degree two and positive sign. Its integer square root brackets
the scaled result, and comparing the radicand with the squared midpoint decides nearest rounding,
ties included. `Arithmetic.sqrt` dispatches zeros separately so that `sqrt (-0)` keeps its sign.

The preferred exponent is the floor of half the operand quantum (IEEE 754-2019 §5.4.1). Negative
zero survives, and a negative nonzero operand raises invalid (§§6.3, 7.2).
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange

/-- Decimal scale shift for a square root, computed without evaluating a real square root. -/
def sqrtScaleShift (precision : Nat) (scaledRadicand : ℚ) : Nat :=
  rootScaleShift precision 2 scaledRadicand

/-- Smallest coefficient grid which fits the exact square root. -/
def sqrtQuantum (f : Format) (radicand : ℚ) : Int :=
  rootQuantum f 2 radicand

/-- Integer floor of a nonnegative rational's square root. -/
def sqrtFloor (radicand : ℚ) : Nat :=
  rootFloor 2 radicand

/-- The nearest modes compare with the squared midpoint; `.up` tests `lower ^ 2 < radicand`,
and `.towardZero` and `.down` never increment. The match provides an equation lemma for each
mode; `sqrtRound` itself uses the general root algorithm. -/
def RoundingMode.sqrtIncrement (mode : RoundingMode) (lower : Nat)
    (radicand : ℚ) : Bool :=
  match mode with
  | .nearest =>
      decide ((2 * (lower : ℚ) + 1) ^ 2 < 4 * radicand ∨
        ((2 * (lower : ℚ) + 1) ^ 2 = 4 * radicand ∧ lower % 2 = 1))
  | .nearestAway => decide ((2 * (lower : ℚ) + 1) ^ 2 ≤ 4 * radicand)
  | .up => decide ((lower : ℚ) ^ 2 < radicand)
  | .towardZero | .down => false

/-- The square-root increment is the degree-two root increment with `negative := false`. -/
theorem RoundingMode.sqrtIncrement_eq_rootIncrement (mode : RoundingMode) (lower : Nat)
    (radicand : ℚ) : mode.sqrtIncrement lower radicand =
      mode.rootIncrement false 2 lower radicand := by
  cases mode <;> rfl

/-- Round a nonnegative square root on the integer grid. -/
def RoundingMode.sqrtRound (mode : RoundingMode) (radicand : ℚ) : Nat :=
  mode.rootRound false 2 radicand

/-- Rounded coefficient and quantum. An exact power-of-ten carry loses no value. -/
def sqrtPair (f : Format) (mode : RoundingMode) (radicand : ℚ) : Nat × Int :=
  rootPair f mode false 2 radicand

/-- Round the square root of a nonnegative rational, selecting the preferred
cohort member when the result is exact. -/
def sqrtMagnitude (f : Format) (mode : RoundingMode) (radicand : ℚ)
    (preferred : Int) : Outcome :=
  rootMagnitude f mode false 2 radicand preferred

/-- Square root in all five rounding modes, including signed zeros and NaN diagnostics. -/
def Arithmetic.sqrt (f : Format) (mode : RoundingMode) : Datum → Outcome
  | .nan s t p => nanResult f s p t
  | .infinity s => if s then invalidResult else { value := .infinity false }
  | .finite s c q =>
      if c = 0 then projectMagnitude f mode s 0 (q / 2)
      else if s then invalidResult
      else sqrtMagnitude f mode ((c : ℚ) * (10 : ℚ) ^ q) (q / 2)

end FloatLib.Floats.Formats.DecimalInterchange
