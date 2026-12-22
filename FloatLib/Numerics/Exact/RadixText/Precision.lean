/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Floor

/-!
# Significant-digit rounding on an arbitrary radix grid

Decimal and hexadecimal output share the grid calculation, the one integer rounding, and the carry.
Both the radix and the rounding callback are parameters, and there are no format widths or exponent
limits here. A radix only has a meaning when `1 < radix`.
-/

@[expose] public section

namespace FloatLib.Numerics.RadixText

/-- Exponent of the last requested radix digit, with adjusted exponent zero for zero. -/
def significantQuantum (radix coefficient : Nat) (quantum : Int) (digits : ℕ+) : Int :=
  if coefficient = 0 then 1 - (digits : Nat)
  else quantum + ((Nat.log radix coefficient + 1 : Nat) : Int) - (digits : Nat)

/--
Round a coefficient onto another grid using an exact magnitude-rounding callback. Compiled code
(`roundCoefficient_eq_compiled`) forms no power for a zero coefficient. It evaluates the quotient
as written when the quantum is negative, its magnitude is at most the binary logarithm of the
coefficient and at least `4096` places are rounded off, as in the decimal expansion of a wide
binary value, where reducing `coefficient * radix ^ quantum` first costs less than one reduction
by the larger power; the two costs meet at about `4096` places. Otherwise it forms one power of
the radix, for the difference of the two exponents. Either way no power grows with the exponents
beyond the length of the coefficient and the number of places rounded off.
-/
def roundCoefficient (radix : Nat) (roundMagnitude : Bool → ℚ → Nat)
    (negative : Bool) (coefficient : Nat) (quantum destination : Int) : Nat :=
  roundMagnitude negative
    ((coefficient : ℚ) * (radix : ℚ) ^ quantum / (radix : ℚ) ^ destination)

/-- `roundCoefficient` as compiled code runs it. -/
def Compiled.roundCoefficient (radix : Nat) (roundMagnitude : Bool → ℚ → Nat)
    (negative : Bool) (coefficient : Nat) (quantum destination : Int) : Nat :=
  if coefficient = 0 then roundMagnitude negative 0
  else if radix = 0 ∨ quantum < 0 ∧ 4096 ≤ destination - quantum ∧
      (-quantum).toNat ≤ coefficient.log2 then
    RadixText.roundCoefficient radix roundMagnitude negative coefficient quantum destination
  else roundMagnitude negative ((coefficient : ℚ) * (radix : ℚ) ^ (quantum - destination))

/-- Compiled calls of `roundCoefficient` run `Compiled.roundCoefficient`: the two are equal. -/
@[csimp] theorem roundCoefficient_eq_compiled :
    @roundCoefficient = @Compiled.roundCoefficient := by
  funext radix roundMagnitude negative coefficient quantum destination
  unfold Compiled.roundCoefficient
  by_cases hzero : coefficient = 0
  · simp [roundCoefficient, hzero]
  · simp only [hzero, ↓reduceIte]
    split
    · rfl
    · rename_i hroute
      have hpow : (radix : ℚ) ≠ 0 := by exact_mod_cast fun hradix => hroute (Or.inl hradix)
      simp only [roundCoefficient]
      rw [mul_div_assoc, ← zpow_sub₀ hpow]

/-- Carry a rounded coefficient into the next radix position without changing its value. -/
def carry (radix : Nat) (digits : ℕ+) (coefficient : Nat) (quantum : Int) : Nat × Int :=
  if coefficient = radix ^ (digits : Nat) then
    (radix ^ ((digits : Nat) - 1), quantum + 1)
  else (coefficient, quantum)

/-- One significant-digit rounding, followed by a value-preserving radix carry. -/
def significant (radix : Nat) (roundMagnitude : Bool → ℚ → Nat)
    (negative : Bool) (coefficient : Nat) (quantum : Int) (digits : ℕ+) : Nat × Int :=
  let destination := significantQuantum radix coefficient quantum digits
  carry radix digits
    (roundCoefficient radix roundMagnitude negative coefficient quantum destination) destination

end FloatLib.Numerics.RadixText
