module

public import Mathlib.Init

/-!
# The signed native conversion table

Each integer type has one bit width and two pairs of public agreement theorems: import from
and export to the integer type, first for `Float`, then for `Float32`. The names are explicit
because the binary64 export theorems predate the binary32 naming scheme.
-/

public meta section

namespace FloatLib.Floats.ExecFloat.Binary

open Lean

/-- Emit one direction of the signed conversion table. The callback receives the integer type,
its bit width, the floating type, the configured binary type, and the public theorem name. -/
def nativeSignedRules (fromInt : Bool)
    (rule : Ident → Term → Ident → Ident → Ident → MacroM (TSyntax `command)) :
    MacroM (TSyntax `command) := do
  let rows : Array (Name × Term × Name × Name × Name × Name) := #[
    (`Int8, ← `(8), `toModel_ofFloat_int8ToFloat,
      `convertToIntegerExact8_eq_convertToIntegerExactSaturating,
      `toModel_ofFloat32_int8ToFloat32, `float32ToInt8_eq_convertToIntegerExactSaturating),
    (`Int16, ← `(16), `toModel_ofFloat_int16ToFloat,
      `convertToIntegerExact16_eq_convertToIntegerExactSaturating,
      `toModel_ofFloat32_int16ToFloat32, `float32ToInt16_eq_convertToIntegerExactSaturating),
    (`Int32, ← `(32), `toModel_ofFloat_int32ToFloat,
      `convertToIntegerExact32_eq_convertToIntegerExactSaturating,
      `toModel_ofFloat32_int32ToFloat32, `float32ToInt32_eq_convertToIntegerExactSaturating),
    (`Int64, ← `(64), `toModel_ofFloat_int64ToFloat,
      `convertToIntegerExact64_eq_convertToIntegerExactSaturating,
      `toModel_ofFloat32_int64ToFloat32, `float32ToInt64_eq_convertToIntegerExactSaturating),
    (`ISize, ← `(System.Platform.numBits), `toModel_ofFloat_iSizeToFloat,
      `floatToISize_eq_convertToIntegerExactSaturating, `toModel_ofFloat32_iSizeToFloat32,
      `float32ToISize_eq_convertToIntegerExactSaturating)]
  let mut commands := #[]
  for (integer, width, from64, to64, from32, to32) in rows do
    commands := commands.push (← rule (mkIdent integer) width (mkIdent `Float) (mkIdent `Binary64)
      (mkIdent (if fromInt then from64 else to64)))
    commands := commands.push (← rule (mkIdent integer) width (mkIdent `Float32) (mkIdent `Binary32)
      (mkIdent (if fromInt then from32 else to32)))
  return ⟨mkNullNode commands⟩

end FloatLib.Floats.ExecFloat.Binary
