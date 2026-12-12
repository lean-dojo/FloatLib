/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Directed.Runtime
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Recommended.Proof -- shake: keep (public reexport)

/-!
# `exp`, `expm1`, `log` and `logp1` are correctly rounded in every direction

For every format descriptor (a conventional IEEE one, a format without an infinity such as OCP
E4M3, a format with one zero such as ONNX E4M3FNUZ, or a format in which every encoding is
finite), each rounding direction and a finite operand in the domain, `Directed.exp`, `expm1`,
`log` and `logp1` meet the contract `RoundsTo` for the real function at the operand's exact
value (`exp_roundsTo`, `expm1_roundsTo`, `log_roundsTo`, `logp1_roundsTo`): the result is
finite and denotes `roundAt fmt` of the real value when the magnitude of that rounding is at
most the largest finite value; otherwise it is the overflow result for the direction. In a
format with signed zeros it has the sign of the real value. The `expm1_roundsTo` and
`logp1_roundsTo` theorems exclude zero, where the rules preserve the operand's zero sign.
`log_roundsTo` excludes one, where the real logarithm vanishes.

The comparison rules do not depend on the destination format. In `Recommended.UnaryProof`,
`locates_exp` and `locates_expm1` identify their targets at any finite rational argument;
`locates_log` does so for offsets zero and one when the shifted argument is positive. Binary
and decimal rounding both use these results through `UnaryFunction.locates`. The `expHint_sound`,
`logHint_sound` and `signed` lemmas justify the optional enclosure hints.
In every direction, `inexact` is raised exactly when the finite result is not the real value
(`exp_inexact_iff` and its siblings),
`overflow` exactly when the rounding of the real value with an unbounded exponent range
exceeds the largest finite value in magnitude (`exp_overflow_iff` and its siblings), and
`underflow` exactly when `inexact` is raised and the magnitude of the real value is tiny after
rounding in the direction (`exp_underflow_iff` and its siblings). `invalid` and `divideByZero`
stay clear (`exp_invalid_divideByZero` and its siblings).
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model.Transcendentals.Directed

open FloatLib.Numerics
open ComparisonRounding
open CorrectlyRounded (UnaryFunction)

variable {fmt : FloatFormat}

/-- A nonzero rational input has a nonzero real `expm1` target. -/
theorem exp_sub_one_ne_zero {q : ℚ} (hne : q ≠ 0) : Real.exp (q : ℝ) - 1 ≠ 0 := by
  intro h
  exact hne (by exact_mod_cast (Real.exp_eq_one_iff _).mp (sub_eq_zero.mp h))

/-- A positive rational argument other than one has a nonzero logarithm. -/
theorem log_cast_ne_zero {q : ℚ} (hpos : 0 < q) (hne : q ≠ 1) : Real.log (q : ℝ) ≠ 0 :=
  Real.log_ne_zero_of_pos_of_ne_one (by exact_mod_cast hpos) (by exact_mod_cast hne)

/-- For a nonzero rational input above minus one, `logp1` has nonzero target. -/
theorem log_cast_add_one_ne_zero {q : ℚ} (hdomain : -1 < q) (hne : q ≠ 0) :
    Real.log ((q : ℝ) + 1) ≠ 0 := by
  simpa only [Rat.cast_add, Rat.cast_one] using
    log_cast_ne_zero (q := q + 1) (by linarith) (by grind)

/--
**`exp` is correctly rounded in every direction.** For every format descriptor, each rounding
direction `mode` and a finite operand with the exact value `q`: the result is finite and
denotes `roundAt fmt (exp q) mode` when that value is at most the largest finite magnitude, it
is the overflow result of the direction otherwise, and in a format with signed zeros its sign
bit is clear.
-/
theorem exp_roundsTo {mode : IEEERoundingMode} {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) :
    RoundsTo fmt mode (Real.exp q) false (exp x mode).value := by
  have h := UnaryFunction.apply_roundsTo (mode := mode) .exp hq trivial (Real.exp_pos _).ne'
  change RoundsTo fmt mode (Real.exp q) (decide (Real.exp q < 0)) (exp x mode).value at h
  rwa [decide_eq_false (not_lt.mpr (Real.exp_pos (q : ℝ)).le)] at h

/--
**`expm1` is correctly rounded in every direction.** For every format descriptor and each
rounding direction `mode` and a finite nonzero operand with the exact value `q`, the result
meets the contract `RoundsTo` for `exp q - 1` and the sign of that value.
-/
theorem expm1_roundsTo {mode : IEEERoundingMode} {x : Model fmt}
    {q : ℚ} (hq : toRat? x = some q) (hne : q ≠ 0) :
    RoundsTo fmt mode (Real.exp q - 1) (decide (Real.exp q - 1 < 0)) (expm1 x mode).value :=
  UnaryFunction.apply_roundsTo .expm1 hq trivial (exp_sub_one_ne_zero hne)

/--
**`log` is correctly rounded in every direction.** For every format descriptor and each
rounding direction `mode` and a finite positive operand with the exact value `q` other than 1,
the result meets the contract `RoundsTo` for `log q` and the sign of that value.
-/
theorem log_roundsTo {mode : IEEERoundingMode} {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hpos : 0 < q) (hne : q ≠ 1) :
    RoundsTo fmt mode (Real.log q) (decide (Real.log q < 0)) (log x mode).value :=
  UnaryFunction.apply_roundsTo .log hq hpos (log_cast_ne_zero hpos hne)

/--
**`logp1` is correctly rounded in every direction.** For every format descriptor and each
rounding direction `mode` and a finite nonzero operand above -1 with the exact value `q`, the
result meets the contract `RoundsTo` for `log (1 + q)` and the sign of that value.
-/
theorem logp1_roundsTo {mode : IEEERoundingMode} {x : Model fmt}
    {q : ℚ} (hq : toRat? x = some q) (hdomain : -1 < q) (hne : q ≠ 0) :
    RoundsTo fmt mode (Real.log ((q : ℝ) + 1)) (decide (Real.log ((q : ℝ) + 1) < 0))
      (logp1 x mode).value :=
  UnaryFunction.apply_roundsTo .logp1 hq hdomain (log_cast_add_one_ne_zero hdomain hne)

/--
**`inexact` means that `exp` is not the real value.** For a finite operand and every rounding
direction, `exp` raises `inexact` exactly when its finite result is not `exp q`.
-/
theorem exp_inexact_iff {x : Model fmt} {q : ℚ} (hq : toRat? x = some q)
    (mode : IEEERoundingMode) (hfinite : isFinite (exp x mode).value = true) :
    (exp x mode).status.inexact = true ↔ toReal (exp x mode).value ≠ Real.exp q :=
  UnaryFunction.inexact_apply_iff .exp hq trivial mode hfinite

/-- For a finite operand and every rounding direction, `expm1` raises `inexact` exactly when
its finite result is not `exp q - 1`. -/
theorem expm1_inexact_iff {x : Model fmt} {q : ℚ} (hq : toRat? x = some q)
    (mode : IEEERoundingMode) (hfinite : isFinite (expm1 x mode).value = true) :
    (expm1 x mode).status.inexact = true ↔ toReal (expm1 x mode).value ≠ Real.exp q - 1 :=
  UnaryFunction.inexact_apply_iff .expm1 hq trivial mode hfinite

/-- For a finite positive operand and every rounding direction, `log` raises `inexact` exactly
when its finite result is not `log q`. -/
theorem log_inexact_iff {x : Model fmt} {q : ℚ} (hq : toRat? x = some q) (hpos : 0 < q)
    (mode : IEEERoundingMode) (hfinite : isFinite (log x mode).value = true) :
    (log x mode).status.inexact = true ↔ toReal (log x mode).value ≠ Real.log q :=
  UnaryFunction.inexact_apply_iff .log hq hpos mode hfinite

/-- For a finite operand above -1 and every rounding direction, `logp1` raises `inexact`
exactly when its finite result is not `log (1 + q)`. -/
theorem logp1_inexact_iff {x : Model fmt} {q : ℚ} (hq : toRat? x = some q) (hdomain : -1 < q)
    (mode : IEEERoundingMode) (hfinite : isFinite (logp1 x mode).value = true) :
    (logp1 x mode).status.inexact = true ↔
      toReal (logp1 x mode).value ≠ Real.log ((q : ℝ) + 1) :=
  UnaryFunction.inexact_apply_iff .logp1 hq hdomain mode hfinite

/--
**`overflow` is the overflow of the standard for `exp` and `expm1`.** For a finite operand
(nonzero for `expm1`), every rounding direction and every format descriptor, `overflow` is
raised exactly when the rounding of the real value on the grid of the format with an unbounded
exponent range exceeds the largest finite value in magnitude (IEEE 754-2019 §7.4).
-/
theorem exp_overflow_iff {x : Model fmt} {q : ℚ} (hq : toRat? x = some q)
    (mode : IEEERoundingMode) :
    (exp x mode).status.overflow = true ↔
      toReal (posMaxFinite fmt) < |roundAt fmt (Real.exp q) mode| :=
  UnaryFunction.overflow_apply_iff .exp hq trivial (Real.exp_pos _).ne' mode

/--
**`underflow` is the underflow of the standard for `exp` and `expm1`.** For a finite operand
(nonzero for `expm1`), every rounding direction and every format descriptor, `underflow` is
raised exactly when `inexact` is raised and the magnitude of the real value is tiny after
rounding: its rounding to the precision of the format with an unbounded exponent range is below
the least normal magnitude (IEEE 754-2019 §7.5).
-/
theorem exp_underflow_iff {x : Model fmt} {q : ℚ} (hq : toRat? x = some q)
    (mode : IEEERoundingMode) :
    (exp x mode).status.underflow = true ↔
      (exp x mode).status.inexact = true ∧
        AlgebraicRounding.TinyAfterRounding fmt
          (mode.magnitudeRounding (decide (Real.exp q < 0))) |Real.exp q| :=
  UnaryFunction.underflow_apply_iff .exp hq trivial (Real.exp_pos _).ne' mode

@[inherit_doc exp_overflow_iff]
theorem expm1_overflow_iff {x : Model fmt} {q : ℚ} (hq : toRat? x = some q) (hne : q ≠ 0)
    (mode : IEEERoundingMode) :
    (expm1 x mode).status.overflow = true ↔
      toReal (posMaxFinite fmt) < |roundAt fmt (Real.exp q - 1) mode| :=
  UnaryFunction.overflow_apply_iff .expm1 hq trivial (exp_sub_one_ne_zero hne) mode

@[inherit_doc exp_underflow_iff]
theorem expm1_underflow_iff {x : Model fmt} {q : ℚ} (hq : toRat? x = some q) (hne : q ≠ 0)
    (mode : IEEERoundingMode) :
    (expm1 x mode).status.underflow = true ↔
      (expm1 x mode).status.inexact = true ∧
        AlgebraicRounding.TinyAfterRounding fmt
          (mode.magnitudeRounding (decide (Real.exp q - 1 < 0))) |Real.exp q - 1| :=
  UnaryFunction.underflow_apply_iff .expm1 hq trivial (exp_sub_one_ne_zero hne) mode

/-- `log` at a finite positive operand other than 1 raises `overflow` exactly when the rounding
of `log q` on the grid of the format with an unbounded exponent range exceeds the largest
finite value in magnitude, in every rounding direction and for every format descriptor. -/
theorem log_overflow_iff {x : Model fmt} {q : ℚ} (hq : toRat? x = some q) (hpos : 0 < q)
    (hne : q ≠ 1) (mode : IEEERoundingMode) :
    (log x mode).status.overflow = true ↔
      toReal (posMaxFinite fmt) < |roundAt fmt (Real.log q) mode| :=
  UnaryFunction.overflow_apply_iff .log hq hpos (log_cast_ne_zero hpos hne) mode

/-- `log` at a finite positive operand other than 1 raises `underflow` exactly when it raises
`inexact` and the magnitude of `log q` is tiny after rounding in the direction, in every
rounding direction and for every format descriptor. -/
theorem log_underflow_iff {x : Model fmt} {q : ℚ} (hq : toRat? x = some q) (hpos : 0 < q)
    (hne : q ≠ 1) (mode : IEEERoundingMode) :
    (log x mode).status.underflow = true ↔
      (log x mode).status.inexact = true ∧
        AlgebraicRounding.TinyAfterRounding fmt
          (mode.magnitudeRounding (decide (Real.log q < 0))) |Real.log q| :=
  UnaryFunction.underflow_apply_iff .log hq hpos (log_cast_ne_zero hpos hne) mode

/-- `logp1` at a finite nonzero operand above -1 raises `overflow` exactly when the rounding of
`log (1 + q)` on the grid of the format with an unbounded exponent range exceeds the largest
finite value in magnitude, in every rounding direction and for every format descriptor. -/
theorem logp1_overflow_iff {x : Model fmt} {q : ℚ} (hq : toRat? x = some q) (hdomain : -1 < q)
    (hne : q ≠ 0) (mode : IEEERoundingMode) :
    (logp1 x mode).status.overflow = true ↔
      toReal (posMaxFinite fmt) < |roundAt fmt (Real.log ((q : ℝ) + 1)) mode| :=
  UnaryFunction.overflow_apply_iff .logp1 hq hdomain (log_cast_add_one_ne_zero hdomain hne) mode

/-- `logp1` at a finite nonzero operand above -1 raises `underflow` exactly when it raises
`inexact` and the magnitude of `log (1 + q)` is tiny after rounding in the direction, in every
rounding direction and for every format descriptor. -/
theorem logp1_underflow_iff {x : Model fmt} {q : ℚ} (hq : toRat? x = some q) (hdomain : -1 < q)
    (hne : q ≠ 0) (mode : IEEERoundingMode) :
    (logp1 x mode).status.underflow = true ↔
      (logp1 x mode).status.inexact = true ∧
        AlgebraicRounding.TinyAfterRounding fmt
          (mode.magnitudeRounding (decide (Real.log ((q : ℝ) + 1) < 0)))
          |Real.log ((q : ℝ) + 1)| :=
  UnaryFunction.underflow_apply_iff .logp1 hq hdomain (log_cast_add_one_ne_zero hdomain hne) mode

/--
**`invalid` and `divideByZero` stay clear for `exp`, `expm1`, `log` and `logp1`.** For a finite
operand in the domain, every rounding direction and every format descriptor, neither flag is
raised.
-/
theorem exp_invalid_divideByZero {x : Model fmt} {q : ℚ} (hq : toRat? x = some q)
    (mode : IEEERoundingMode) :
    (exp x mode).status.invalid = false ∧ (exp x mode).status.divideByZero = false :=
  UnaryFunction.invalid_divideByZero_apply .exp hq trivial mode

@[inherit_doc exp_invalid_divideByZero]
theorem expm1_invalid_divideByZero {x : Model fmt} {q : ℚ} (hq : toRat? x = some q)
    (mode : IEEERoundingMode) :
    (expm1 x mode).status.invalid = false ∧ (expm1 x mode).status.divideByZero = false :=
  UnaryFunction.invalid_divideByZero_apply .expm1 hq trivial mode

@[inherit_doc exp_invalid_divideByZero]
theorem log_invalid_divideByZero {x : Model fmt} {q : ℚ} (hq : toRat? x = some q)
    (hpos : 0 < q) (mode : IEEERoundingMode) :
    (log x mode).status.invalid = false ∧ (log x mode).status.divideByZero = false :=
  UnaryFunction.invalid_divideByZero_apply .log hq hpos mode

@[inherit_doc exp_invalid_divideByZero]
theorem logp1_invalid_divideByZero {x : Model fmt} {q : ℚ} (hq : toRat? x = some q)
    (hdomain : -1 < q) (mode : IEEERoundingMode) :
    (logp1 x mode).status.invalid = false ∧ (logp1 x mode).status.divideByZero = false :=
  UnaryFunction.invalid_divideByZero_apply .logp1 hq hdomain mode

end FloatLib.Floats.Formats.BinaryInterchange.Model.Transcendentals.Directed
