/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import FloatLib.Floats.Formats.DecimalInterchange.Arithmetic.Proof
public import FloatLib.Floats.Formats.DecimalInterchange.Conversion.Format.Runtime
public import FloatLib.Floats.Formats.DecimalInterchange.Projection.Cohort
public import FloatLib.Floats.Formats.DecimalInterchange.Projection.Direction
public import FloatLib.Floats.Formats.DecimalInterchange.Projection.Saturation
public import FloatLib.Floats.Formats.DecimalInterchange.Projection.Zero

/-!
# Decimal format conversion guarantees

These are the guarantees for `Conversion.convertFormat`, stated about the returned datum for every
destination descriptor. A nearest conversion that doesn't overflow is off by at most half a decimal
grid unit, and a directed conversion lands on the required side of the input. Representable inputs
are the easy case. A finite input that the destination can represent keeps its exact value and
raises no exception, even when its coefficient or quantum has to change on the way.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange.Conversion

/-- Projection keeps the given sign when the input arrives as a magnitude. -/
theorem project_signed_magnitude (f : Format) (mode : RoundingMode) (s : Bool)
    (x : ℚ) (hx : 0 ≤ x) (preferred : Int) :
    project f mode (if s then -x else x) preferred s =
      projectMagnitude f mode s x preferred := by
  by_cases hz : x = 0
  · cases s <;> simp [project, hz]
  · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
    cases s <;> simp [project, hz, abs_of_pos hp, not_lt.mpr hx, hp]

/-- Finite conversion uses the supplied sign and the exact nonnegative decimal magnitude. -/
theorem convertFormat_finite (f : Format) (mode : RoundingMode) (s : Bool)
    (c : Nat) (q : Int) :
    convertFormat f mode (.finite s c q) =
      projectMagnitude f mode s ((c : ℚ) * (10 : ℚ) ^ q) q :=
  projectScaled_eq f mode s c q q

/-- Finite conversion is one `project` of the exact value at the source quantum, with the sign of
the source for a zero. -/
theorem convertFormat_finite_eq_project (f : Format) (mode : RoundingMode) (s : Bool)
    (c : Nat) (q : Int) :
    convertFormat f mode (.finite s c q) = project f mode (Datum.finiteValue s c q) q s := by
  have hx : 0 ≤ (c : ℚ) * (10 : ℚ) ^ q :=
    mul_nonneg (Nat.cast_nonneg c) (zpow_pos (by norm_num) _).le
  have he : Datum.finiteValue s c q =
      if s then -((c : ℚ) * (10 : ℚ) ^ q) else (c : ℚ) * (10 : ℚ) ^ q := by
    cases s <;> simp [Datum.finiteValue]
  rw [convertFormat_finite, he, project_signed_magnitude f mode s _ hx q]

/-- Every conversion produces a valid destination datum, even from an unrestricted datum. -/
theorem convertFormat_valid (f : Format) (mode : RoundingMode) (x : Datum) :
    (convertFormat f mode x).value.Valid f := by
  cases x with
  | finite s c q =>
      rw [convertFormat_finite]
      exact projectMagnitude_valid f mode s
        (mul_nonneg (Nat.cast_nonneg c) (zpow_pos (by norm_num) q).le) q
  | infinity s => trivial
  | nan s t p => exact Arithmetic.nanResult_valid ..

/-- Infinity retains its sign and raises no exception. -/
@[simp] theorem convertFormat_infinity (f : Format) (mode : RoundingMode) (s : Bool) :
    convertFormat f mode (.infinity s) = { value := .infinity s } := rfl

/-- NaN conversion preserves a fitting payload, quiets the NaN, and reports its signaling bit. -/
@[simp] theorem convertFormat_nan (f : Format) (mode : RoundingMode)
    (s signaling : Bool) (p : Nat) :
    convertFormat f mode (.nan s signaling p) =
      { value := .nan s false (if p < f.payloadBound then p else 0)
        status := { invalid := signaling } } := rfl

/-- Signed zero keeps its sign and clamps its source quantum to the destination interval. -/
@[simp] theorem convertFormat_zero (f : Format) (mode : RoundingMode) (s : Bool) (q : Int) :
    convertFormat f mode (.finite s 0 q) =
      { value := .finite s 0 (max f.minQuantum (min q f.maxQuantum)) } := by
  rw [convertFormat_finite_eq_project]
  simpa [Datum.finiteValue] using project_zero f mode s q

/-- A source cohort need not itself fit the destination: any valid destination
representation of the same magnitude makes the conversion exact. -/
theorem convertFormat_exact_of_representable (f : Format) (mode : RoundingMode) (s : Bool)
    (c d : Nat) (q r : Int) (hd : (Datum.finite s d r).Valid f)
    (hvalue : (c : ℚ) * (10 : ℚ) ^ q = (d : ℚ) * (10 : ℚ) ^ r) :
    (convertFormat f mode (.finite s c q)).value.toRat? =
      (Datum.finite s d r).toRat? := by
  rw [convertFormat_finite, hvalue]
  exact projectMagnitude_exact f mode s d r q hd

/-- A representable exact value raises no flags even if its source coefficient or
quantum must change to fit the destination. -/
theorem convertFormat_exact_status_of_representable (f : Format) (mode : RoundingMode)
    (s : Bool) (c d : Nat) (q r : Int) (hd : (Datum.finite s d r).Valid f)
    (hvalue : (c : ℚ) * (10 : ℚ) ^ q = (d : ℚ) * (10 : ℚ) ^ r) :
    (convertFormat f mode (.finite s c q)).status = {} := by
  rw [convertFormat_finite, hvalue]
  exact projectMagnitude_exact_status f mode s d r q hd

/-- A finite input whose coefficient and quantum are valid in the destination retains its value. -/
theorem convertFormat_exact (f : Format) (mode : RoundingMode) (s : Bool)
    (c : Nat) (q : Int) (h : (Datum.finite s c q).Valid f) :
    (convertFormat f mode (.finite s c q)).value.toRat? = (Datum.finite s c q).toRat? :=
  convertFormat_exact_of_representable f mode s c c q q h rfl

/-- A finite input whose coefficient and quantum are valid in the destination raises no flags. -/
theorem convertFormat_exact_status (f : Format) (mode : RoundingMode) (s : Bool)
    (c : Nat) (q : Int) (h : (Datum.finite s c q).Valid f) :
    (convertFormat f mode (.finite s c q)).status = {} :=
  convertFormat_exact_status_of_representable f mode s c c q q h rfl

/-- Exact conversion selects the quantum closest to the source quantum over the entire cohort. The
source need not be valid in the destination, so this covers conversion across different widths:
any valid representation `(e, t)` of the source value is at least as far from the source quantum. -/
theorem convertFormat_quantum_closest (f : Format) (mode : RoundingMode) (s : Bool)
    (c : Nat) (q : Int) (d : Nat) (r : Int)
    (hout : (convertFormat f mode (.finite s c q)).value = .finite s d r)
    (e : Nat) (t : Int) (he : (Datum.finite s e t).Valid f)
    (hvalue : (c : ℚ) * (10 : ℚ) ^ q = (e : ℚ) * (10 : ℚ) ^ t) :
    |q - r| ≤ |q - t| := by
  rw [convertFormat_finite] at hout
  exact projectMagnitude_quantum_closest f mode s c q q d r hout e t he hvalue

/-- Both nearest directions bound the actual conversion error by half the selected grid unit. -/
theorem convertFormat_error_le_half (f : Format) (mode : RoundingMode)
    (hm : mode = .nearest ∨ mode = .nearestAway)
    (x : Datum) (a : ℚ) (hx : x.toRat? = some a)
    (hfinite : (convertFormat f mode x).status.overflow = false) :
    ∃ value, (convertFormat f mode x).value.toRat? = some value ∧
      |value - a| ≤ (10 : ℚ) ^ roundingQuantum f |a| / 2 := by
  cases x <;> simp only [Datum.toRat?_eq, Option.some.injEq, reduceCtorEq] at hx
  subst a
  rw [convertFormat_finite_eq_project] at hfinite ⊢
  exact project_error_le_half f mode hm _ _ _ hfinite

/-- All five directions keep a nonoverflowing conversion within one selected grid unit. -/
theorem convertFormat_error_lt_one (f : Format) (mode : RoundingMode)
    (x : Datum) (a : ℚ) (hx : x.toRat? = some a)
    (hfinite : (convertFormat f mode x).status.overflow = false) :
    ∃ value, (convertFormat f mode x).value.toRat? = some value ∧
      |value - a| < (10 : ℚ) ^ roundingQuantum f |a| := by
  cases x <;> simp only [Datum.toRat?_eq, Option.some.injEq, reduceCtorEq] at hx
  subst a
  rw [convertFormat_finite_eq_project] at hfinite ⊢
  exact project_error_lt_one f mode _ _ _ hfinite

/-- Upward conversion encloses the input from above whenever it does not overflow. -/
theorem le_convertFormat_up (f : Format) (x : Datum) (a : ℚ)
    (hx : x.toRat? = some a)
    (hfinite : (convertFormat f .up x).status.overflow = false) :
    ∃ value, (convertFormat f .up x).value.toRat? = some value ∧ a ≤ value := by
  cases x <;> simp only [Datum.toRat?_eq, Option.some.injEq, reduceCtorEq] at hx
  subst a
  rw [convertFormat_finite_eq_project] at hfinite ⊢
  exact le_project_up f _ _ _ hfinite

/-- Downward conversion encloses the input from below whenever it does not overflow. -/
theorem convertFormat_down_le (f : Format) (x : Datum) (a : ℚ)
    (hx : x.toRat? = some a)
    (hfinite : (convertFormat f .down x).status.overflow = false) :
    ∃ value, (convertFormat f .down x).value.toRat? = some value ∧ value ≤ a := by
  cases x <;> simp only [Datum.toRat?_eq, Option.some.injEq, reduceCtorEq] at hx
  subst a
  rw [convertFormat_finite_eq_project] at hfinite ⊢
  exact project_down_le f _ _ _ hfinite

/-- Finite conversion with a finite result raises inexact if and only if the numerical value
changes, also when it overflows to the greatest finite datum. -/
theorem convertFormat_inexact_iff (f : Format) (mode : RoundingMode)
    (x : Datum) (a value : ℚ) (hx : x.toRat? = some a)
    (hv : (convertFormat f mode x).value.toRat? = some value) :
    (convertFormat f mode x).status.inexact = true ↔ value ≠ a := by
  cases x <;> simp only [Datum.toRat?_eq, Option.some.injEq, reduceCtorEq] at hx
  subst a
  rw [convertFormat_finite_eq_project] at hv ⊢
  exact project_inexact_iff f mode _ value _ _ hv

/-- Decimal underflow looks at the exact input magnitude and requires inexactness, and an
overflowing input is never tiny. -/
theorem convertFormat_underflow_iff (f : Format) (mode : RoundingMode)
    (x : Datum) (a : ℚ) (hx : x.toRat? = some a) :
    (convertFormat f mode x).status.underflow = true ↔
      |a| < f.minNormal ∧ (convertFormat f mode x).status.inexact = true := by
  cases x <;> simp only [Datum.toRat?_eq, Option.some.injEq, reduceCtorEq] at hx
  subst a
  rw [convertFormat_finite_eq_project]
  exact project_underflow_iff f mode _ _ _

end FloatLib.Floats.Formats.DecimalInterchange.Conversion
