/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import FloatLib.Floats.Formats.DecimalInterchange.Arithmetic.Runtime

/-!
# Rounding to a specified decimal quantum

Quantize rounds to a quantum you choose, and IEEE 754-2019 §5.3.2 specifies it apart from ordinary
projection. The target quantum is fixed, so quantizing `1.23` to quantum `-1` gives `1.2`, and a
coefficient that doesn't fit produces invalid, with the quantum left alone. Underflow and overflow
flags are never raised.

The definitions round the exact magnitude `coefficient * 10 ^ q` on the grid `10 ^ r`. Compiled code
rounds the quotient `coefficient * 10 ^ (q - r)` (`quantizeMagnitude_scaled`), so its powers of ten
follow the difference of the two exponents and not their size, and a zero forms none.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange.Arithmetic

/-- Round a nonnegative magnitude to a fixed quantum, retaining the supplied sign.
An invalid quantum or an oversized rounded coefficient produces a quiet NaN. -/
def quantizeMagnitude (f : Format) (mode : RoundingMode) (s : Bool)
    (x : ℚ) (q : Int) : Outcome :=
  let c := mode.roundAt s x q
  if f.minQuantum ≤ q ∧ q ≤ f.maxQuantum ∧ c < f.coefficientBound then
    { value := .finite s c q
      status := { inexact := decide ((c : ℚ) * (10 : ℚ) ^ q ≠ x) } }
  else invalidResult

/-- `quantizeMagnitude` of `c * 10 ^ q` at the quantum exponent `r`, from the quotient
`c * 10 ^ (q - r)`. An `r` outside the range of the format is rejected before any power of ten is
formed, and a zero coefficient forms none. -/
def Internal.quantizeScaled (f : Format) (mode : RoundingMode) (s : Bool) (c : Nat)
    (q r : Int) : Outcome :=
  if f.minQuantum ≤ r ∧ r ≤ f.maxQuantum then
    let x : ℚ := if c = 0 then 0 else (c : ℚ) * (10 : ℚ) ^ (q - r)
    let rounded := mode.roundMagnitude s x
    if rounded < f.coefficientBound then
      { value := .finite s rounded r, status := { inexact := decide ((rounded : ℚ) ≠ x) } }
    else invalidResult
  else invalidResult

/-- Rounding `c * 10 ^ q` on the grid `10 ^ r` is rounding the quotient `c * 10 ^ (q - r)` to an
integer, with the same flags. -/
theorem quantizeMagnitude_scaled (f : Format) (mode : RoundingMode) (s : Bool) (c : Nat)
    (q r : Int) :
    quantizeMagnitude f mode s ((c : ℚ) * (10 : ℚ) ^ q) r =
      Internal.quantizeScaled f mode s c q r := by
  have hr : (10 : ℚ) ^ r ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hx : (if c = 0 then (0 : ℚ) else (c : ℚ) * (10 : ℚ) ^ (q - r)) =
      (c : ℚ) * (10 : ℚ) ^ q / (10 : ℚ) ^ r := by
    split_ifs with hc
    · simp [hc]
    · rw [zpow_sub₀ (by norm_num), mul_div_assoc]
  unfold quantizeMagnitude Internal.quantizeScaled RoundingMode.roundAt
  rw [hx]
  simp only [ne_eq, eq_div_iff hr]
  split_ifs <;> first | rfl | (exfalso; tauto)

/-- Quantize the first operand to the second operand's quantum.
The second operand's sign and coefficient do not affect a finite result. -/
def quantize (f : Format) (mode : RoundingMode) : Datum → Datum → Outcome
  | .nan s t p, y => nanResult f s p (t || y.isSignaling)
  | _, .nan s t p => nanResult f s p t
  | .infinity s, .infinity _ => { value := .infinity s }
  | .infinity _, .finite _ _ _ | .finite _ _ _, .infinity _ => invalidResult
  | .finite s c q, .finite _ _ r =>
      quantizeMagnitude f mode s ((c : ℚ) * (10 : ℚ) ^ q) r

/-- `quantize` with the finite operands rounded by `Internal.quantizeScaled`. -/
def Internal.quantize (f : Format) (mode : RoundingMode) : Datum → Datum → Outcome
  | .nan s t p, y => nanResult f s p (t || y.isSignaling)
  | _, .nan s t p => nanResult f s p t
  | .infinity s, .infinity _ => { value := .infinity s }
  | .infinity _, .finite _ _ _ | .finite _ _ _, .infinity _ => invalidResult
  | .finite s c q, .finite _ _ r => quantizeScaled f mode s c q r

/-- The compiler evaluates `quantize` from the difference of the two quantum exponents: the two
definitions are equal. -/
@[csimp] theorem quantize_eq_internal : @quantize = @Internal.quantize := by
  funext f mode x y
  cases x <;> cases y <;> first | rfl | exact quantizeMagnitude_scaled ..

end FloatLib.Floats.Formats.DecimalInterchange.Arithmetic
