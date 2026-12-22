/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import FloatLib.Floats.Formats.DecimalInterchange.Cohort.Runtime
public import FloatLib.Floats.Formats.DecimalInterchange.Projection.Scale
public import FloatLib.Numerics.Exact.RadixText.Precision
public import FloatLib.Numerics.IEEEStatus


/-!
# Cohort-aware rational projection

This is the rounding step behind decimal arithmetic, and its order follows IEEE 754-2019.
Precision rounding comes before the overflow test (§7.4). Decimal tininess is detected before
rounding (§7.5), and the underflow flag needs both tininess and inexactness. Exact results select
the cohort member closest to the preferred quantum (§5.2).

`projectMagnitude` requires a nonnegative input. `project` handles either sign and takes the sign
of an exact zero as an argument of its own.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange

/-- A decimal result with the exceptions raised by this operation. -/
structure Outcome where
  /-- The delivered decimal datum. -/
  value : Datum
  /-- Exceptions raised while computing the datum. -/
  status : Numerics.IEEEStatus := {}
  deriving DecidableEq, Repr

/-- Default result of an invalid operation without an input NaN. -/
def Arithmetic.invalidResult : Outcome :=
  { value := .nan false false 0, status := { invalid := true } }

/-- Least positive normal value, independent of the chosen cohort. -/
def Format.minNormal (f : Format) : ℚ :=
  (10 : ℚ) ^ (f.precision - 1) * (10 : ℚ) ^ f.minQuantum

/-- Whether a rational lies below the least normal value, from its decimal exponent
(`Format.isTiny_eq`), so that the power of ten of the least quantum is not formed. -/
def Format.isTiny (f : Format) (magnitude : ℚ) : Bool :=
  !decide (0 < magnitude) ||
    decide (Int.log 10 magnitude < (f.precision : Int) - 1 + f.minQuantum)

/-- `Format.isTiny` decides whether a rational lies below the least normal value. -/
theorem Format.isTiny_eq (f : Format) (x : ℚ) : f.isTiny x = decide (x < f.minNormal) := by
  have hnormal : f.minNormal = (10 : ℚ) ^ ((f.precision : Int) - 1 + f.minQuantum) := by
    rw [Format.minNormal, ← zpow_natCast, ← zpow_add₀ (by norm_num),
      Nat.cast_sub f.precision_pos, Nat.cast_one]
  rw [Format.isTiny, hnormal]
  by_cases hx : 0 < x
  · have h := Int.lt_zpow_iff_log_lt (b := 10) (R := ℚ) (by norm_num)
      (x := (f.precision : Int) - 1 + f.minQuantum) hx
    rw [Nat.cast_ofNat] at h
    simp only [hx, decide_true, Bool.not_true, Bool.false_or, h]
  · have hlt : x < (10 : ℚ) ^ ((f.precision : Int) - 1 + f.minQuantum) :=
      (not_lt.mp hx).trans_lt (zpow_pos (by norm_num) _)
    simp [hx, hlt]

/-- Greatest finite magnitude with sign `negative`, in its largest-quantum representation. -/
def Format.maxFinite (f : Format) (negative : Bool) : Datum :=
  .finite negative (f.coefficientBound - 1) f.maxQuantum

/-- Precision-rounded coefficient and exponent with an unbounded upper exponent.
The only possible carry is `10 ^ precision`. -/
def roundedPair (f : Format) (mode : RoundingMode) (negative : Bool) (magnitude : ℚ) :
    Nat × Int :=
  let q := roundingQuantum f magnitude
  let c := mode.roundAt negative magnitude q
  Numerics.RadixText.carry 10 ⟨f.precision, f.precision_pos⟩ c q

local macro "overflowFor% " mode:term:arg sign:term:arg : term =>
  `(dsimp% only [RoundingMode.toIEEE,
      BinaryInterchange.Model.IEEERoundingMode.overflowRoundsMagnitudeUp,
      BinaryInterchange.Model.IEEERoundingMode.roundsAwayFromZero]
      (RoundingMode.toIEEE $mode).overflowRoundsMagnitudeUp $sign)

/-- Whether overflow delivers an infinity rather than the greatest finite value.
Each equation specializes the binary policy to the corresponding decimal direction. -/
def RoundingMode.overflowToInfinity (mode : RoundingMode) (negative : Bool) : Bool :=
  match mode with
  | .nearest => overflowFor% .nearest negative
  | .nearestAway => overflowFor% .nearestAway negative
  | .towardZero => overflowFor% .towardZero negative
  | .up => overflowFor% .up negative
  | .down => overflowFor% .down negative

/-- Project a nonnegative rational magnitude, retaining the supplied sign even at zero.
Exact zero selects its cohort without forming the powers used for rounding or tininess. Compiled
code tests tininess with `Format.isTiny` (`projectMagnitude_eq_internal`). -/
def projectMagnitude (f : Format) (mode : RoundingMode) (negative : Bool)
    (magnitude : ℚ) (preferred : Int) : Outcome :=
  if magnitude = 0 then
    { value := preferredCohort f negative 0 f.minQuantum preferred }
  else
    let result := roundedPair f mode negative magnitude
    if f.maxQuantum < result.2 then
      { value := if mode.overflowToInfinity negative then .infinity negative
          else f.maxFinite negative
        status := { overflow := true, inexact := true } }
    else
      let inexact := decide ((result.1 : ℚ) * (10 : ℚ) ^ result.2 ≠ magnitude)
      { value := if inexact then .finite negative result.1 result.2
          else preferredCohort f negative result.1 result.2 preferred
        status :=
          { inexact := inexact
            underflow := decide (magnitude < f.minNormal) && inexact } }

/-- `projectMagnitude` with the tininess test `Format.isTiny`, which forms no power of ten. -/
def Internal.projectMagnitude (f : Format) (mode : RoundingMode) (negative : Bool)
    (magnitude : ℚ) (preferred : Int) : Outcome :=
  if magnitude = 0 then
    { value := preferredCohort f negative 0 f.minQuantum preferred }
  else
    let result := roundedPair f mode negative magnitude
    if f.maxQuantum < result.2 then
      { value := if mode.overflowToInfinity negative then .infinity negative
          else f.maxFinite negative
        status := { overflow := true, inexact := true } }
    else
      let inexact := decide ((result.1 : ℚ) * (10 : ℚ) ^ result.2 ≠ magnitude)
      { value := if inexact then .finite negative result.1 result.2
          else preferredCohort f negative result.1 result.2 preferred
        status := { inexact := inexact, underflow := f.isTiny magnitude && inexact } }

/-- The compiler evaluates `projectMagnitude` with the tininess test `Format.isTiny`: the two
definitions are equal. -/
@[csimp] theorem projectMagnitude_eq_internal :
    @projectMagnitude = @Internal.projectMagnitude := by
  funext f mode negative x preferred
  simp only [projectMagnitude, Internal.projectMagnitude, Format.isTiny_eq]

/--
Clamp the exponent of `coefficient * 10^exponent` to a range where projection stays cheap.

A zero coefficient gets exponent zero. Otherwise the exponent is kept between a lower bound, where
the magnitude is below half the least subnormal quantum, and `maxQuantum + precision`, where it
overflows. `projectScaled_eq` proves that projecting the clamped magnitude gives the same outcome.
-/
def clampScaledExponent (f : Format) (coefficient : Nat) (exponent : Int) : Int :=
  if coefficient = 0 then 0
  else
    max (f.minQuantum - (coefficient.log2 : Int) - 2)
      (min (f.maxQuantum + (f.precision : Int)) exponent)

/--
Project the exact magnitude `coefficient * 10^exponent` with a preferred quantum.

The exponent is clamped with `clampScaledExponent` before the power of ten is formed, so huge
exponents such as `10^(10^12)` are never materialized. The outcome equals
`projectMagnitude f mode negative (coefficient * 10^exponent) preferred`.
-/
def projectScaled (f : Format) (mode : RoundingMode) (negative : Bool) (coefficient : Nat)
    (exponent preferred : Int) : Outcome :=
  projectMagnitude f mode negative
    ((coefficient : ℚ) * (10 : ℚ) ^ clampScaledExponent f coefficient exponent) preferred

/-- Round an exact rational value with an operation's preferred quantum.
`negativeZero` is consulted only when the exact input equals zero. -/
def project (f : Format) (mode : RoundingMode) (value : ℚ) (preferred : Int)
    (negativeZero : Bool := false) : Outcome :=
  projectMagnitude f mode (if value = 0 then negativeZero else decide (value < 0))
    |value| preferred

end FloatLib.Floats.Formats.DecimalInterchange
