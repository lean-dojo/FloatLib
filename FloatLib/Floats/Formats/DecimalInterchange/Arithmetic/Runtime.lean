/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import FloatLib.Floats.Formats.DecimalInterchange.Projection.Runtime

/-!
# Decimal rational arithmetic

Decimal addition, subtraction, multiplication, division, and fused multiply-add all work the same
way: each computes its finite intermediate value in `ℚ` and projects it onto the format once, with
preferred exponents from IEEE 754-2019 §5.4.1 and the rules for signs and exceptional operands
from §§6 and 7.

When NaNs come in, the first NaN operand wins. It keeps its sign, and its payload too if the payload
fits the destination. Any signaling operand raises invalid. For `fma(0, infinity, quietNaN)` we
raise invalid, which is one of the two behaviors §7.2(c) allows. The operations return default
exception flags, so there is no trapping and no mutable floating-point environment.

The exact value of a nonzero operand is a rational with a power of ten of its quantum exponent, so
time and memory grow with the magnitude of that exponent, and from a magnitude of `2 ^ 32`, as in
`1E4294967296`, an operation that forms the value stops Lean. A layout with a conventional bias
reaches such quanta only with an exponent field about 32 bits wide; a custom bias reaches them with
a narrow one, as `{ declets := 1, exponentBits := 1, bias := -(2 ^ 32) }`, whose quantum exponents
are `2 ^ 32` to `2 ^ 32 + 5`. The square root, the comparisons and the neighbors form the same
value. `scale` and the conversion between decimal formats form their exact result, with its
exponent clamped near the range of the destination (`projectScaled`), so they stop only in a
destination whose quantum exponents reach that magnitude. A zero of any quantum exponent forms no
power.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange

/-- Exact rational value of a finite representation with sign `negative`, coefficient
`coefficient` and quantum `quantum`. Both signed zeros have value `0`, so the operations below
pass the sign of a zero result to `project` on its own. Compiled code gives a zero its value
without the power of ten of its quantum (`Datum.finiteValue_eq_internal`). -/
def Datum.finiteValue (negative : Bool) (coefficient : Nat) (quantum : Int) : ℚ :=
  (if negative then -1 else 1) * (coefficient : ℚ) * (10 : ℚ) ^ quantum

/-- `Datum.finiteValue` with the zero shortcut of `Datum.toRat?`: `0` for a zero coefficient,
without the power of ten, so a zero of any quantum exponent is as cheap as `+0`. -/
@[inline] def Datum.Internal.finiteValue (negative : Bool) (coefficient : Nat) (quantum : Int) :
    ℚ :=
  if coefficient = 0 then 0
  else (if negative then -1 else 1) * (coefficient : ℚ) * (10 : ℚ) ^ quantum

/-- The compiler evaluates `Datum.finiteValue` with the zero shortcut in every caller: the two
definitions are equal. -/
@[csimp] theorem Datum.finiteValue_eq_internal :
    @Datum.finiteValue = @Datum.Internal.finiteValue := by
  funext negative coefficient quantum
  by_cases hzero : coefficient = 0
  · simp [Datum.finiteValue, Datum.Internal.finiteValue, hzero]
  · simp [Datum.finiteValue, Datum.Internal.finiteValue, hzero]

/-- Test the signaling bit only on a NaN. -/
def Datum.isSignaling : Datum → Bool
  | .nan _ signaling _ => signaling
  | _ => false

namespace Arithmetic

/-- Quiet NaN propagation. An unrepresentable payload becomes zero. -/
def nanResult (f : Format) (negative : Bool) (payload : Nat) (invalid : Bool) : Outcome :=
  { value := .nan negative false (if payload < f.payloadBound then payload else 0)
    status := { invalid := invalid } }

/-- Sign of an exact zero sum. Equal signs survive, and cancellation gives `-0` only when rounding
downward. -/
def zeroSumSign (mode : RoundingMode) (left right : Bool) : Bool :=
  if left = right then left else decide (mode = .down)

/-- Addition, with preferred quantum the smaller operand quantum. -/
def add (f : Format) (mode : RoundingMode) : Datum → Datum → Outcome
  | .nan s t p, y => nanResult f s p (t || y.isSignaling)
  | _, .nan s t p => nanResult f s p t
  | .infinity sx, .infinity sy =>
      if sx = sy then { value := .infinity sx } else invalidResult
  | .infinity s, .finite _ _ _ | .finite _ _ _, .infinity s =>
      { value := .infinity s }
  | .finite sx cx qx, .finite sy cy qy =>
      project f mode (Datum.finiteValue sx cx qx + Datum.finiteValue sy cy qy)
        (min qx qy) (zeroSumSign mode sx sy)

/-- Subtraction preserves input NaN diagnostics before reversing the second numeric sign. -/
def sub (f : Format) (mode : RoundingMode) : Datum → Datum → Outcome
  | .nan s t p, y => nanResult f s p (t || y.isSignaling)
  | _, .nan s t p => nanResult f s p t
  | x, y => add f mode x y.negate

/-- Multiplication, with preferred quantum the sum of the operand quanta. -/
def mul (f : Format) (mode : RoundingMode) : Datum → Datum → Outcome
  | .nan s t p, y => nanResult f s p (t || y.isSignaling)
  | _, .nan s t p => nanResult f s p t
  | .infinity sx, .infinity sy => { value := .infinity (sx ^^ sy) }
  | .infinity sx, .finite sy c _ | .finite sx c _, .infinity sy =>
      if c = 0 then invalidResult else { value := .infinity (sx ^^ sy) }
  | .finite sx cx qx, .finite sy cy qy =>
      project f mode (Datum.finiteValue sx cx qx * Datum.finiteValue sy cy qy)
        (qx + qy) (sx ^^ sy)

/-- Division, including the distinction between finite nonzero/zero and infinity/zero.
By §5.2 an infinity has quantum exponent `+∞`, so finite/infinity selects the smallest quantum in
the signed-zero cohort. -/
def div (f : Format) (mode : RoundingMode) : Datum → Datum → Outcome
  | .nan s t p, y => nanResult f s p (t || y.isSignaling)
  | _, .nan s t p => nanResult f s p t
  | .infinity _, .infinity _ => invalidResult
  | .infinity sx, .finite sy _ _ => { value := .infinity (sx ^^ sy) }
  | .finite sx _ _, .infinity sy =>
      { value := .finite (sx ^^ sy) 0 f.minQuantum }
  | .finite sx cx qx, .finite sy cy qy =>
      if cy = 0 then
        if cx = 0 then invalidResult
        else { value := .infinity (sx ^^ sy), status := { divideByZero := true } }
      else
        project f mode (Datum.finiteValue sx cx qx / Datum.finiteValue sy cy qy)
          (qx - qy) (sx ^^ sy)

/-- Add a signed infinity to a third operand after a fused product is classified. -/
def addInfinity (f : Format) (negative : Bool) : Datum → Outcome
  | .nan s t p => nanResult f s p t
  | .infinity s =>
      if negative = s then { value := .infinity negative } else invalidResult
  | .finite _ _ _ => { value := .infinity negative }

/-- Test the invalid zero-times-infinity product, without assigning a value to it. -/
def invalidProduct : Datum → Datum → Bool
  | .infinity _, .finite _ c _ | .finite _ c _, .infinity _ => c == 0
  | _, _ => false

/-- Fused multiply-add with unbounded intermediate range and a single rounding.
Neither an overflowing nor an underflowing intermediate product raises a flag. -/
def fma (f : Format) (mode : RoundingMode) : Datum → Datum → Datum → Outcome
  | .nan s t p, y, z => nanResult f s p (t || y.isSignaling || z.isSignaling)
  | _, .nan s t p, z => nanResult f s p (t || z.isSignaling)
  | x, y, .nan s t p => nanResult f s p (t || invalidProduct x y)
  | .finite sx cx qx, .finite sy cy qy, .finite sz cz qz =>
      project f mode
        (Datum.finiteValue sx cx qx * Datum.finiteValue sy cy qy +
          Datum.finiteValue sz cz qz)
        (min (qx + qy) qz) (zeroSumSign mode (sx ^^ sy) sz)
  | .finite _ _ _, .finite _ _ _, .infinity s => { value := .infinity s }
  | .infinity sx, .finite sy c _, z | .finite sx c _, .infinity sy, z =>
      if c = 0 then invalidResult else addInfinity f (sx ^^ sy) z
  | .infinity sx, .infinity sy, z => addInfinity f (sx ^^ sy) z

end Arithmetic
end FloatLib.Floats.Formats.DecimalInterchange
