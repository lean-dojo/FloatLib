/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import FloatLib.Floats.Formats.DecimalInterchange.Arithmetic.Runtime
public import FloatLib.Kernels.IntegerRoot.Runtime
public import Mathlib.Data.Int.Log

/-!
# Decimal integer-degree roots by exact power comparisons

`Arithmetic.rootn` takes a root of any integer degree with one rounding. The integer root brackets
the scaled coefficient, and comparing the radicand with the power of the exact midpoint settles
nearest rounding, ties included. Precision, degree, and the intermediate integers have no bound.
The radicand is scaled by a power of ten of about the degree times the precision in digits before
its integer root is taken, so the time grows with the degree: in decimal64 `rootn 2 100000` takes
about a fifth of a second in Lean's interpreter, `rootn 2 1000000` about three seconds and
`rootn 2 10000000` about forty-five.
The grid and the tininess are read off the decimal exponent of the radicand (`rootLeading`,
`rootTiny`), so they form no power of ten with the degree times the least quantum in its
exponent, only the powers that the rounding compares.

Four rules cover the signs and the special degrees:
* a negative degree inverts the exact rational radicand before the root is rounded
* a negative nonzero operand needs an odd degree
* signed zeros follow the same odd-degree sign rule
* a negative degree at zero raises divide-by-zero
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange

/-- Decimal grid shift for a root of positive integer degree. -/
def rootScaleShift (precision degree : Nat) (scaledRadicand : ℚ) : Nat :=
  Nat.log 10 ⌊scaledRadicand⌋₊ / degree + 1 - precision

/--
`Nat.log 10 ⌊radicand / 10 ^ (degree × minQuantum)⌋₊`, the decimal exponent of the leading digit
of the radicand on the scale of the least quantum when it is at least one, and zero otherwise,
taken from the exponent `Int.log 10 radicand` of the radicand (`rootLeading_eq`), so that the
power of ten is not formed.
-/
def rootLeading (f : Format) (degree : Nat) (radicand : ℚ) : Nat :=
  if 0 < radicand then (Int.log 10 radicand - (degree : Int) * f.minQuantum).toNat else 0

/-- Smallest coefficient grid which fits the exact nonnegative root: the least quantum plus the
grid shift `rootScaleShift` of the radicand on the scale of the least quantum
(`rootQuantum_eq`). -/
def rootQuantum (f : Format) (degree : Nat) (radicand : ℚ) : Int :=
  f.minQuantum + ((rootLeading f degree radicand / degree + 1 - f.precision : Nat) : Int)

/-- Whether a nonnegative radicand lies below the `degree`-th power of the least normal
magnitude, `10 ^ (degree × (precision - 1 + minQuantum))`, decided by the exponent of the
radicand (`rootTiny_eq`), so that the power is not formed. -/
def rootTiny (f : Format) (degree : Nat) (radicand : ℚ) : Bool :=
  !decide (0 < radicand) ||
    decide (Int.log 10 radicand < (degree : Int) * ((f.precision : Int) - 1 + f.minQuantum))

/-- Integer floor of a nonnegative rational's positive-degree root. -/
def rootFloor (degree : Nat) (radicand : ℚ) : Nat :=
  Numerics.IntegerRoot.root degree ⌊radicand⌋₊

/-- Exact decision between adjacent coefficients, with directed rounding respecting sign. -/
def RoundingMode.rootIncrement (mode : RoundingMode) (negative : Bool)
    (degree lower : Nat) (radicand : ℚ) : Bool :=
  match mode with
  | .nearest =>
      decide ((2 * (lower : ℚ) + 1) ^ degree < 2 ^ degree * radicand ∨
        ((2 * (lower : ℚ) + 1) ^ degree = 2 ^ degree * radicand ∧ lower % 2 = 1))
  | .nearestAway => decide ((2 * (lower : ℚ) + 1) ^ degree ≤ 2 ^ degree * radicand)
  | .up => !negative && decide ((lower : ℚ) ^ degree < radicand)
  | .down => negative && decide ((lower : ℚ) ^ degree < radicand)
  | .towardZero => false

/-- Round a nonnegative root magnitude on the integer grid. -/
def RoundingMode.rootRound (mode : RoundingMode) (negative : Bool)
    (degree : Nat) (radicand : ℚ) : Nat :=
  let lower := rootFloor degree radicand
  if mode.rootIncrement negative degree lower radicand then lower + 1 else lower

/-- Rounded root coefficient and quantum, after an exact power-of-ten carry. -/
def rootPair (f : Format) (mode : RoundingMode) (negative : Bool)
    (degree : Nat) (radicand : ℚ) : Nat × Int :=
  let q := rootQuantum f degree radicand
  let c := mode.rootRound negative degree (radicand / (10 : ℚ) ^ ((degree : Int) * q))
  Numerics.RadixText.carry 10 ⟨f.precision, f.precision_pos⟩ c q

/-- Round a positive-degree root of a nonnegative rational magnitude.
Only the final root can raise overflow or underflow. Exact results retain the
preferred cohort, and inexactness is decided by an exact power equality. -/
def rootMagnitude (f : Format) (mode : RoundingMode) (negative : Bool)
    (degree : Nat) (radicand : ℚ) (preferred : Int) : Outcome :=
  let result := rootPair f mode negative degree radicand
  if f.maxQuantum < result.2 then
    { value := if mode.overflowToInfinity negative then .infinity negative
        else f.maxFinite negative
      status := { overflow := true, inexact := true } }
  else
    let inexact := decide (((result.1 : ℚ) * (10 : ℚ) ^ result.2) ^ degree ≠ radicand)
    { value := if inexact then .finite negative result.1 result.2
        else preferredCohort f negative result.1 result.2 preferred
      status :=
        { inexact := inexact
          underflow := rootTiny f degree radicand && inexact } }

/-- Integer-degree root with one final rounding. Degree zero is invalid for every
operand, including NaNs. Other degrees use the usual decimal NaN propagation. For an exact finite
result, the preferred quantum is `⌊q / n⌋` for the operand quantum `q` and the signed degree `n`:
`⌊q / |n|⌋` for a positive degree and `⌊-q / |n|⌋` for a negative one, since the reciprocal
negates the quantum. The zero that an infinity gives for a negative degree has the least quantum
exponent of the format, since `⌊Q(∞) / n⌋ = -∞` for `Q(∞) = +∞` and `n < 0`. -/
def Arithmetic.rootn (f : Format) (mode : RoundingMode) : Datum → Int → Outcome
  | .nan s t p, n => if n = 0 then invalidResult else nanResult f s p t
  | .infinity s, n =>
      if n = 0 then invalidResult
      else if s && decide (n % 2 = 0) then invalidResult
      else if n < 0 then { value := .finite (s && decide (n % 2 = 1)) 0 f.minQuantum }
      else { value := .infinity (s && decide (n % 2 = 1)) }
  | .finite s c q, n =>
      if n = 0 then invalidResult
      else
        let negative := s && decide (n % 2 = 1)
        let preferred := (if n < 0 then -q else q) / (n.natAbs : Int)
        if c = 0 then
          if n < 0 then
            { value := .infinity negative, status := { divideByZero := true } }
          else projectMagnitude f mode negative 0 preferred
        else if s && decide (n % 2 = 0) then invalidResult
        else
          let magnitude := (c : ℚ) * (10 : ℚ) ^ q
          rootMagnitude f mode negative n.natAbs
            (if n < 0 then magnitude⁻¹ else magnitude) preferred

end FloatLib.Floats.Formats.DecimalInterchange
