/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.P3109.Projection.Direction -- shake: keep (public reexport)

/-!
# Mathematical meaning of dyadic rounding decisions

The selection theorem expresses the finite input and its rounded result using the same floor,
binary denominator and remainder. The result uses the report's mode rule at that fractional part,
including for each supplied stochastic word, even a word of width zero. No distribution is assumed.

Reference: P3109 unapproved interim report v4.1, 14 September 2026, §4.7.4.
-/

@[expose] public section

open FloatLib.Numerics

namespace FloatLib.Floats.Formats.P3109
namespace Format

/--
For every finite dyadic, precision rounding selects the report's floor or successor using the
exact fractional part. The witnesses include its binary denominator, so the fractional part lies
in `[0, 1)`. The theorem includes zero inputs and every stochastic word.
-/
theorem roundFiniteToPrecision_report_spec (format : Format) (mode : RoundingMode)
    (value : Numerics.Dyadic) :
    ∃ lower remainder discarded : Nat,
      remainder < 2 ^ discarded ∧
      value.toRat =
        Internal.signRat value.negative * ((lower : Rat) + (remainder : Rat) / 2 ^ discarded) *
          (2 : Rat) ^ format.quantumExponent value ∧
      (format.roundFiniteToPrecision mode value).toRat =
        Internal.signRat value.negative *
          ((if RoundingFormula.roundAway mode value.negative
            (format.lowerCodeIsEven (format.quantumExponent value) lower)
            ((remainder : Rat) / 2 ^ discarded) then lower + 1 else lower : Nat) : Rat) *
          (2 : Rat) ^ format.quantumExponent value := by
  obtain ⟨lower, remainder, discarded, hrange, hvalue, hsig, hresult⟩ :=
    Internal.roundFiniteToPrecision_spec format mode value
  refine ⟨lower, remainder, discarded, hrange, hvalue, ?_⟩
  rw [hresult, hsig, Internal.roundAway_eq_rational format mode _ _ _ _ _ hrange]

end Format
end FloatLib.Floats.Formats.P3109
