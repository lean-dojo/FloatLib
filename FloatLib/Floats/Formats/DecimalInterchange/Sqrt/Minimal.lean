/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import FloatLib.Floats.Formats.DecimalInterchange.Projection.Minimal
public import FloatLib.Floats.Formats.DecimalInterchange.Sqrt.Cohort -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.DecimalInterchange.Sqrt.Semantics

/-!
# Least-quantum cohorts of inexact square roots

An inexact root gets the least quantum in its cohort. The theorem compares the actual rounded root
with every valid representation of that rounded value, and it doesn't assume the mathematical
root is rational.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange

/-- A rounded square root is either at the least quantum or has a full coefficient of `precision`
digits, so no cohort member of its value has a smaller quantum. -/
theorem sqrtPair_minimum_or_full (f : Format) (mode : RoundingMode) (x : ℚ) :
    (sqrtPair f mode x).2 = f.minQuantum ∨ f.payloadBound ≤ (sqrtPair f mode x).1 :=
  rootPair_minimum_or_full f mode false (degree := 2) (by decide) x

/-- The rounded square root uses the least quantum among all representations of its value that fit
the precision and the least quantum. -/
theorem sqrtPair_quantum_minimal (f : Format) (mode : RoundingMode)
    (x : ℚ) (d : Nat) (r : Int)
    (hd : d < f.coefficientBound) (hr : f.minQuantum ≤ r)
    (hvalue : ((sqrtPair f mode x).1 : ℚ) * (10 : ℚ) ^ (sqrtPair f mode x).2 =
      (d : ℚ) * (10 : ℚ) ^ r) : (sqrtPair f mode x).2 ≤ r :=
  rootPair_quantum_minimal f mode false (degree := 2) (by decide) x d r hd hr hvalue

/-- An inexact finite root has the least quantum in its valid cohort, even when the exact root is
irrational. -/
theorem sqrtMagnitude_inexact_quantum_minimal (f : Format) (mode : RoundingMode)
    (x : ℚ) (preferred : Int)
    (hinexact : (sqrtMagnitude f mode x preferred).status.inexact = true)
    (c : Nat) (q : Int) (hout : (sqrtMagnitude f mode x preferred).value = .finite false c q)
    (d : Nat) (r : Int) (hv : (Datum.finite false d r).Valid f)
    (hvalue : (c : ℚ) * (10 : ℚ) ^ q = (d : ℚ) * (10 : ℚ) ^ r) : q ≤ r :=
  rootMagnitude_inexact_quantum_minimal f mode false (degree := 2) (by decide) x preferred hinexact
    c q hout d r hv hvalue

/-- Every inexact finite result of the public square root uses the least quantum in its cohort. -/
theorem Arithmetic.sqrt_inexact_quantum_minimal (f : Format) (mode : RoundingMode)
    (s : Bool) (a : Nat) (b : Int)
    (hinexact : (sqrt f mode (.finite s a b)).status.inexact = true)
    (c : Nat) (q : Int) (hout : (sqrt f mode (.finite s a b)).value = .finite false c q)
    (d : Nat) (r : Int) (hv : (Datum.finite false d r).Valid f)
    (hvalue : (c : ℚ) * (10 : ℚ) ^ q = (d : ℚ) * (10 : ℚ) ^ r) : q ≤ r := by
  by_cases ha : a = 0
  · simp [ha, sqrt_zero] at hinexact
  · have heq := rootn_two_eq_sqrt f mode (.finite s a b) (by simp [ha])
    exact rootn_inexact_quantum_minimal f mode s a b 2 (by simpa only [heq] using hinexact)
      c q (by simpa [heq] using hout) d r (by simpa using hv) hvalue

end FloatLib.Floats.Formats.DecimalInterchange
