/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Flocq.Calculation.Round

/-!
# Flocq's truncation and nearest-even selection against exact rationals

A value of `n` quarters of a unit is the mantissa `n / 4` with the place of `n % 4` in the unit.
`roundTruncatedNearestEven` shifts it to the exponent of the format, here a precision of three
digits with a least exponent, and rounds once. The expected mantissa is the nearest-even integer
of the exact quotient, computed here with integers alone.
-/

@[expose] public section

namespace FloatLibTests.Numerics.FlocqCalculation

open FloatLib.Floats.Formats.Flocq

/-- The place of `quarters / 4` between its floor and the next integer. -/
def place : Nat → Location
  | 0 => .exact
  | 1 => .inexact .lt
  | 2 => .inexact .eq
  | _ => .inexact .gt

/-- The nearest-even integer of `numerator / denominator`. -/
def nearestEven (numerator denominator : Nat) : Nat :=
  let floor := numerator / denominator
  let twice := 2 * (numerator % denominator)
  if twice < denominator ∨ (twice = denominator ∧ floor % 2 = 0) then floor else floor + 1

/-- The digits of `value` in the base `base`, none for zero, for a value below `base ^ 12`. -/
def digitCount (base value : Nat) : Nat :=
  ((List.range 12).filter fun k => base ^ k ≤ value).length

/-- Whether `n` quarters of `base ^ exponent` round to the nearest-even multiple of the unit of
three digits, or of `base ^ (-2)` where that is larger. -/
def agrees (radix : FloatLib.Numerics.Radix) (exponent : Int) (n : Nat) : Bool :=
  let base := radix.base
  let format : Int → Int := fun magnitude => max (magnitude - 3) (-2)
  let state : TruncationState := ⟨(n / 4 : Nat), exponent, place (n % 4)⟩
  let target := max exponent (format (digitCount base (n / 4) + exponent))
  let rounded := roundTruncatedNearestEven radix format state
  decide (rounded.exponent = target ∧
    rounded.mantissa = nearestEven n (4 * base ^ (target - exponent).toNat))

example : ∀ n ∈ List.range 400, ∀ exponent ∈ [-6, -4, -3, -2, 0, 5],
    agrees ⟨2, by decide⟩ exponent n ∧ agrees ⟨3, by decide⟩ exponent n ∧
      agrees ⟨10, by decide⟩ exponent n := by
  decide +kernel

end FloatLibTests.Numerics.FlocqCalculation
