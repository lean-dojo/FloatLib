/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import FloatLib.Floats.Formats.DecimalInterchange.Algebraic.Root.Cohort
public import FloatLib.Floats.Formats.DecimalInterchange.Sqrt.Exact -- shake: keep (public reexport)

/-!
# Preferred cohorts of exact square roots

When the square root is exact and representable, it comes back at the valid exponent closest to
the preferred one. The public operation prefers the floor of half the operand exponent, as IEEE
754-2019 §5.4.1 requires, so the root of `400e-2` prefers quantum `-1` and comes out as `20e-1`.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange

/-- Exact square-root projection minimizes the distance to the preferred exponent. The root's
coefficient and quantum need not be valid themselves, as long as the root has some valid
representation `(e, t)`. -/
theorem sqrtMagnitude_quantum_closest (f : Format) (mode : RoundingMode)
    (c : Nat) (q preferred : Int) (d : Nat) (r : Int)
    (hout : (sqrtMagnitude f mode (((c : ℚ) * (10 : ℚ) ^ q) ^ 2) preferred).value =
      .finite false d r)
    (e : Nat) (t : Int) (he : (Datum.finite false e t).Valid f)
    (hvalue : (c : ℚ) * (10 : ℚ) ^ q = (e : ℚ) * (10 : ℚ) ^ t) :
    |preferred - r| ≤ |preferred - t| := by
  rw [hvalue] at hout
  exact rootMagnitude_quantum_closest f mode false (degree := 2) (by decide) preferred d r e t
    he hout

/-- The public square root uses the closest valid exponent to the floor of half the input quantum.
The exact root `c * 10 ^ q` need not be valid itself, and the comparison ranges over every valid
representation `(e, t)` of it, zero included. -/
theorem Arithmetic.sqrt_quantum_closest (f : Format) (mode : RoundingMode)
    (a : Nat) (b : Int) (c : Nat) (q : Int)
    (hroot : (a : ℚ) * (10 : ℚ) ^ b = ((c : ℚ) * (10 : ℚ) ^ q) ^ 2)
    (d : Nat) (r : Int)
    (hout : (sqrt f mode (.finite false a b)).value = .finite false d r)
    (e : Nat) (t : Int) (he : (Datum.finite false e t).Valid f)
    (hvalue : (c : ℚ) * (10 : ℚ) ^ q = (e : ℚ) * (10 : ℚ) ^ t) :
    |b / 2 - r| ≤ |b / 2 - t| := by
  have heq := rootn_two_eq_sqrt f mode (.finite false a b) (by simp)
  simpa using rootn_quantum_closest f mode false a b 2 d r e t he
    (by simpa [hvalue] using hroot) (by simpa [heq] using hout)

end FloatLib.Floats.Formats.DecimalInterchange
