/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.P3109.Projection.Correctness
public import FloatLib.Floats.Formats.P3109.Projection.Rational.Direction

/-!
# Correctness of exact-rational P3109 projection

Most of the work is imported. The rational semantics prove the report's exact quantum, floor,
parity, and selection formulas, with direction and error theorems for the deterministic modes and
selection correctness for every supplied stochastic word. `Projection.Rounding` proves that the
rational result fits the direct encoder's precision grid. That fact supplies the premise of the
same saturation-and-encoding theorem used for dyadic projection.

`Projection.Rounding` bounds the floor of the scaled natural-number quotient. Here we apply its
grid theorem; the runtime needs no binary-interchange representation or policy.
-/

@[expose] public section

open FloatLib.Numerics

namespace FloatLib.Floats.Formats.P3109
namespace Format

/--
Decoding exact-rational projection returns its round-then-saturate datum.

The encoding theorem is shared with dyadic projection, so the only new step is that rational
rounding lands on the precision grid.
-/
theorem sameDatum_decode_projectRatCode
    (format : Format) (policy : ProjectionPolicy)
    (value : NumericalValue Rat) :
    SameDatum
      (format.decode (format.projectRatCode policy value))
      (format.projectRatValue policy value) := by
  unfold projectRatCode projectRatValue
  apply format.sameDatum_decode_encodeSaturate
  cases value with
  | finite exact =>
      exact format.roundFiniteRatToPrecision_fitsPrecisionGrid
        policy.rounding exact
  | infinity _ =>
      trivial
  | exceptional _ =>
      trivial

end Format
end FloatLib.Floats.Formats.P3109

namespace FloatLib.Floats.ExecFloat.P3109

variable {format : Formats.P3109.Format}

/-- Decoding `projectRat` gives the P3109 rational round-then-saturate specification. -/
theorem decode_projectRat
    (value : NumericalValue Rat)
    (mode : Formats.P3109.RoundingMode) (saturation : Formats.P3109.SaturationMode) :
    Formats.P3109.Format.SameDatum
      (decode (projectRat (format := format) value mode saturation))
      (format.projectRatValue { rounding := mode, saturation } value) := by
  rw [decode_eq_format_decode]
  exact Formats.P3109.Format.sameDatum_decode_projectRatCode format _ value

end FloatLib.Floats.ExecFloat.P3109
