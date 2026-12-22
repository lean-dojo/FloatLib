/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Posit.Configured.Instances
public import FloatLib.Floats.Formats.Posit.Formatting.Configured.Runtime
public import FloatLib.Floats.Formats.Posit.Formatting.Proof

import FloatLib.Floats.Formats.Posit.Configured.Storage.Family.Proof

/-!
# Configured posit decimal preservation

A configured posit survives a trip through its decimal string, for every supported storage
carrier and posit width, because the model preserves values exactly and the codec has an inverse
law. A decimal literal is its exact value rounded once (`ofScientific_eq_ofRat`), although the
instance clamps a far-out decimal exponent before forming the rational.
-/

@[expose] public section

namespace FloatLib.Floats

open FloatLib.Floats.Formats.Posit

namespace ExecFloat.Posit

variable {format : Format} {plan : Configured.StoragePlan format} {code : Type}
    [FloatLib.Floats.ExecFloat.ModelCodec plan (Model format) code]

local notation "Value" => FloatLib.Floats.ExecFloat (Configured.Family format code plan)

/-- Parsing the exact decimal display preserves the complete configured posit value. -/
@[simp] theorem parse_display (value : Value) :
    parse (display value) = .ok value := by
  simp [parse, display, Except.map, ofModel, toModel]

/-- Decoding a successful decimal input gives the model rounder's result. -/
theorem toModel_parse (input : String) :
    (parse (format := format) (plan := plan) (code := code) input).map toModel =
      Model.parse format input := by
  cases hparse : Model.parse format input <;>
    simp [parse, hparse, Except.map, toModel, ofModel]

/-- Exact decimal parsing inverts the configured `ToString` display. -/
@[simp] theorem parse_toString (value : Value) :
    parse (toString value) = .ok value :=
  parse_display value

/--
A decimal literal is its exact rational value rounded once, for every width and carrier. The
instance clamps the decimal exponent first (`Model.clampDecimal`), and
`Model.roundRat_clampDecimal` shows that the clamping leaves the rounded posit unchanged.
-/
theorem ofScientific_eq_ofRat (mantissa : Nat) (exponentSign : Bool) (decimalExponent : Nat) :
    (OfScientific.ofScientific mantissa exponentSign decimalExponent : Value) =
      ofRat (OfScientific.ofScientific mantissa exponentSign decimalExponent : Rat) := by
  change ofModel (Model.roundRat format _) = ofModel (Model.roundRat format _)
  rw [Model.roundRat_clampDecimal]
  congr 2
  cases exponentSign
  · rw [show (OfScientific.ofScientific mantissa false decimalExponent : Rat) =
      ((mantissa * 10 ^ decimalExponent : Nat) : Rat) from Rat.ofScientific_false_def]
    simp [FloatLib.Numerics.DecimalText.Decimal.toRat]
  · rw [show (OfScientific.ofScientific mantissa true decimalExponent : Rat) =
      mkRat mantissa (10 ^ decimalExponent) from Rat.ofScientific_true_def, Rat.mkRat_eq_div]
    simp [FloatLib.Numerics.DecimalText.Decimal.toRat, zpow_neg, div_eq_mul_inv]

end ExecFloat.Posit
end FloatLib.Floats
