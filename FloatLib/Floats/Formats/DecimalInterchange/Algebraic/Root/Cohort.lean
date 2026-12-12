module

public import FloatLib.Floats.Formats.DecimalInterchange.Algebraic.Root.Exact
public import FloatLib.Floats.Formats.DecimalInterchange.Projection.Minimal

/-!
# Preferred and least quantum exponents of decimal roots

An exact representable root prefers the closest valid quantum. An inexact finite result needs its
least quantum: it is already at the bottom of the grid or its coefficient fills the precision.
Both conclusions hold in every rounding mode and for either sign of a positive-degree root.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange

/-- The normalized pair of a positive-degree root is at the least quantum or has a full coefficient.
-/
theorem rootPair_minimum_or_full (f : Format) (mode : RoundingMode) (s : Bool) {degree : Nat}
    (hn : degree ≠ 0) (x : ℚ) :
    (rootPair f mode s degree x).2 = f.minQuantum ∨
      f.payloadBound ≤ (rootPair f mode s degree x).1 := by
  simp only [rootPair, f.carry_eq]
  split
  · exact Or.inr le_rfl
  · by_cases hq : rootQuantum f degree x = f.minQuantum
    · exact Or.inl hq
    · right
      have hl := payloadBound_pow_le_div_rootQuantum f
        (lt_of_le_of_ne (rootQuantum_ge_min f degree x) (Ne.symm hq))
      let u := x / (10 : ℚ) ^ ((degree : Int) * rootQuantum f degree x)
      have hfloor : f.payloadBound ^ degree ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast hl)
      have hroot : f.payloadBound ≤ rootFloor degree u := by
        rw [rootFloor_eq_nthRoot]
        exact (Nat.le_nthRoot_iff hn).mpr hfloor
      change f.payloadBound ≤ mode.rootRound s degree u
      rcases mode.rootRound_eq_floor_or_succ s degree u with hr | hr <;> omega

/-- No valid representation of the rounded magnitude has a finer quantum than the normalized pair.
-/
theorem rootPair_quantum_minimal (f : Format) (mode : RoundingMode) (s : Bool) {degree : Nat}
    (hn : degree ≠ 0) (x : ℚ) (d : Nat) (r : Int) (hd : d < f.coefficientBound)
    (hr : f.minQuantum ≤ r)
    (hvalue : ((rootPair f mode s degree x).1 : ℚ) * (10 : ℚ) ^ (rootPair f mode s degree x).2 =
      (d : ℚ) * (10 : ℚ) ^ r) : (rootPair f mode s degree x).2 ≤ r :=
  Arithmetic.quantum_le_of_minimum_or_full f _ d _ r (rootPair_minimum_or_full f mode s hn x)
    hd hr hvalue

/-- At an exact root, the output exponent is at least as close to the preferred exponent as that of
any valid representation of the same magnitude. -/
theorem rootMagnitude_quantum_closest (f : Format) (mode : RoundingMode) (s : Bool) {degree : Nat}
    (hn : degree ≠ 0) (preferred : Int) (d : Nat) (r : Int) (e : Nat) (t : Int)
    (he : (Datum.finite s e t).Valid f)
    (hout : (rootMagnitude f mode s degree (((e : ℚ) * (10 : ℚ) ^ t) ^ degree) preferred).value =
      .finite s d r) :
    |preferred - r| ≤ |preferred - t| := by
  let x := ((e : ℚ) * (10 : ℚ) ^ t) ^ degree
  let pair := rootPair f mode s degree x
  have hq : pair.2 ≤ f.maxQuantum := (rootPair_quantum_le_of_valid f mode s hn he).trans
    ((Datum.valid_quantum_iff ..).mp he).2.2
  have hv : (pair.1 : ℚ) * (10 : ℚ) ^ pair.2 = (e : ℚ) * (10 : ℚ) ^ t :=
    rootPair_exact_value f mode s hn he
  change (rootMagnitude f mode s degree x preferred).value = .finite s d r at hout
  simp only [rootMagnitude, show ¬f.maxQuantum < pair.2 from not_lt.mpr hq, pair, hv, x,
    ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hout
  exact preferredCohort_quantum_closest_of_eq f s pair.1 pair.2 preferred
    (fun a b ha hb _ => rootPair_quantum_minimal f mode s hn x a b ha hb) d r hout e t he hv

/-- An inexact finite root has the least quantum among all valid representations of its magnitude,
including a result saturated at the finite endpoint on overflow. -/
theorem rootMagnitude_inexact_quantum_minimal (f : Format) (mode : RoundingMode) (s : Bool)
    {degree : Nat} (hn : degree ≠ 0) (x : ℚ) (preferred : Int)
    (hinexact : (rootMagnitude f mode s degree x preferred).status.inexact = true)
    (c : Nat) (q : Int) (hout : (rootMagnitude f mode s degree x preferred).value = .finite s c q)
    (d : Nat) (r : Int) (hv : (Datum.finite s d r).Valid f)
    (hvalue : (c : ℚ) * (10 : ℚ) ^ q = (d : ℚ) * (10 : ℚ) ^ r) : q ≤ r := by
  obtain ⟨hd, hmin, _⟩ := (Datum.valid_quantum_iff ..).mp hv
  dsimp only [rootMagnitude] at hinexact hout
  split at hout
  · split at hout
    · contradiction
    · exact f.maxFinite_quantum_minimal s hout d r hd hvalue
  · rename_i hq
    simp only [ite_eq_right hq] at hinexact
    simp only [hinexact, ite_true] at hout
    obtain ⟨_, rfl, rfl⟩ := Datum.finite.inj hout
    exact rootPair_quantum_minimal f mode s hn x d r hd hmin hvalue

/-- An exact finite integer-degree root minimizes the distance to its preferred quantum among
valid representations. A negative degree takes the reciprocal before rounding and negates the
operand quantum before dividing by the absolute degree. Positive-degree zeros are included. -/
theorem Arithmetic.rootn_quantum_closest (f : Format) (mode : RoundingMode) (s : Bool)
    (a : Nat) (b n : Int) (d : Nat) (r : Int) (e : Nat) (t : Int)
    (he : (Datum.finite (s && decide (n % 2 = 1)) e t).Valid f)
    (hroot : (if n < 0 then ((a : ℚ) * (10 : ℚ) ^ b)⁻¹ else (a : ℚ) * (10 : ℚ) ^ b) =
      ((e : ℚ) * (10 : ℚ) ^ t) ^ n.natAbs)
    (hout : (rootn f mode (.finite s a b) n).value = .finite (s && decide (n % 2 = 1)) d r) :
    let preferred := (if n < 0 then -b else b) / (n.natAbs : Int)
    |preferred - r| ≤ |preferred - t| := by
  dsimp only
  by_cases hn : n = 0
  · simp [rootn, hn, invalidResult] at hout
  by_cases ha : a = 0
  · by_cases hneg : n < 0
    · simp [rootn, hn, ha, hneg] at hout
    · have hz : (e : ℚ) * (10 : ℚ) ^ t = 0 := eq_zero_of_pow_eq_zero (n := n.natAbs) (by
        simpa only [ha, Nat.cast_zero, zero_mul, ite_eq_right hneg] using hroot.symm)
      rw [ite_eq_right hneg]
      refine projectMagnitude_quantum_closest f mode _ e t _ d r ?_ e t he rfl
      simpa [rootn, hn, ha, hneg, hz] using hout
  · by_cases hdom : (s && decide (n % 2 = 0)) = true
    · rw [rootn, ite_eq_right hn, ite_eq_right ha, ite_eq_left hdom] at hout
      contradiction
    · simp only [rootn, ite_eq_right hn, ite_eq_right ha, ite_eq_right hdom, hroot] at hout
      exact rootMagnitude_quantum_closest f mode _ (Int.natAbs_ne_zero.mpr hn) _ d r e t he hout

/-- Any inexact finite result of the public integer-degree root has the least valid quantum of
its magnitude. This includes reciprocal roots and directed overflow to a finite endpoint. -/
theorem Arithmetic.rootn_inexact_quantum_minimal (f : Format) (mode : RoundingMode) (s : Bool)
    (a : Nat) (b n : Int) (hinexact : (rootn f mode (.finite s a b) n).status.inexact = true)
    (c : Nat) (q : Int)
    (hout : (rootn f mode (.finite s a b) n).value = .finite (s && decide (n % 2 = 1)) c q)
    (d : Nat) (r : Int) (hv : (Datum.finite (s && decide (n % 2 = 1)) d r).Valid f)
    (hvalue : (c : ℚ) * (10 : ℚ) ^ q = (d : ℚ) * (10 : ℚ) ^ r) : q ≤ r := by
  by_cases hn : n = 0
  · simp [rootn, hn, invalidResult] at hinexact
  by_cases ha : a = 0
  · by_cases hneg : n < 0 <;> simp [rootn, hn, ha, hneg, projectMagnitude_zero] at hinexact
  by_cases hdom : (s && decide (n % 2 = 0)) = true
  · rw [rootn, ite_eq_right hn, ite_eq_right ha, ite_eq_left hdom] at hinexact
    contradiction
  simp only [rootn, ite_eq_right hn, ite_eq_right ha, ite_eq_right hdom] at hout hinexact
  exact rootMagnitude_inexact_quantum_minimal f mode _ (Int.natAbs_ne_zero.mpr hn) _ _ hinexact
    c q hout d r hv hvalue

end FloatLib.Floats.Formats.DecimalInterchange
