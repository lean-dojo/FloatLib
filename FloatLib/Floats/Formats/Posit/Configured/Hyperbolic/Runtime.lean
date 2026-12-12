/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Posit.Configured.Value.Runtime -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.Posit.Hyperbolic.Runtime

/-!
# Configured posit hyperbolic functions

`tanH`, `arcTanH`, `sinH`, `cosH`, `arcSinH`, and `arcCosH` lift the correctly rounded model
operations through a lawful model codec. Changing the storage adds no rounding. NaR propagation
and the real-domain checks are the model's own.
-/

@[expose] public section

namespace FloatLib.Floats

open FloatLib.Floats.Formats.Posit

namespace ExecFloat.Posit

variable {format : Format} {plan : Configured.StoragePlan format} {code : Type}
    [FloatLib.Floats.ExecFloat.ModelCodec plan (Model format) code]

local notation "Value" =>
  FloatLib.Floats.ExecFloat (Configured.Family format code plan)

/-- Posit Standard (2022), §5.5.
Correctly rounded hyperbolic tangent. NaR propagates. -/
@[inline] def tanH (value : Value) : Value :=
  Configured.Family.liftUnary Model.tanH value

/-- Posit Standard (2022), §5.5.
Correctly rounded inverse hyperbolic tangent, with real domain `-1 < x < 1`. -/
@[inline] def arcTanH (value : Value) : Value :=
  Configured.Family.liftUnary Model.arcTanH value

/-- Posit Standard (2022), §5.5.
Correctly rounded hyperbolic sine. NaR propagates. -/
@[inline] def sinH (value : Value) : Value :=
  Configured.Family.liftUnary Model.sinH value

/-- Posit Standard (2022), §5.5.
Correctly rounded hyperbolic cosine. NaR propagates. -/
@[inline] def cosH (value : Value) : Value :=
  Configured.Family.liftUnary Model.cosH value

/-- Posit Standard (2022), §5.5.
Correctly rounded inverse hyperbolic sine. NaR propagates. -/
@[inline] def arcSinH (value : Value) : Value :=
  Configured.Family.liftUnary Model.arcSinH value

/-- Posit Standard (2022), §5.5.
Correctly rounded inverse hyperbolic cosine. Inputs below `1` produce NaR. -/
@[inline] def arcCosH (value : Value) : Value :=
  Configured.Family.liftUnary Model.arcCosH value

end ExecFloat.Posit
end FloatLib.Floats
