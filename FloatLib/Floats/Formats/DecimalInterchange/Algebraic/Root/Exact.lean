module

public import FloatLib.Floats.Formats.DecimalInterchange.Algebraic.Root.Proof
public import FloatLib.Floats.Formats.DecimalInterchange.Projection.Zero

/-!
# Exact representable decimal roots

Write the root's magnitude as `c * 10^q`. On the selected grid `r ≤ q`, its coefficient
`c * 10^(q-r)` is an integer. The power comparisons recover it exactly in every rounding mode;
even a negative root or a subnormal exact result raises no flags.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange

/-- A decimal power becomes an integer power on any finer grid. -/
theorem scaled_decimal_pow (degree c : Nat) {q r : Int} (hqr : r ≤ q) :
    ((c : ℚ) * (10 : ℚ) ^ q) ^ degree / (10 : ℚ) ^ ((degree : Int) * r) =
      ((c * 10 ^ (q - r).toNat : Nat) : ℚ) ^ degree := by
  rw [← Arithmetic.finer_grid_value c q r hqr, mul_comm (degree : Int) r, zpow_mul,
    zpow_natCast, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ (zpow_pos (by norm_num) r).ne')]

/-- At a representable root, rounding on a finer grid preserves the exact magnitude. -/
theorem RoundingMode.rootRound_exact_value (mode : RoundingMode) (negative : Bool) {degree : Nat}
    (hn : degree ≠ 0) (c : Nat) {q r : Int} (hqr : r ≤ q) :
    (mode.rootRound negative degree (((c : ℚ) * (10 : ℚ) ^ q) ^ degree /
      (10 : ℚ) ^ ((degree : Int) * r)) : ℚ) * (10 : ℚ) ^ r = (c : ℚ) * (10 : ℚ) ^ q := by
  rw [scaled_decimal_pow degree c hqr, mode.rootRound_nat_pow negative hn]
  exact Arithmetic.finer_grid_value c q r hqr

/-- The exact coefficient on the selected grid is too small to cause a carry. -/
theorem rootRound_lt_coefficientBound_of_valid (f : Format) (mode : RoundingMode) (negative : Bool)
    {degree : Nat} (hn : degree ≠ 0) {s : Bool} {c : Nat} {q : Int}
    (hvalid : (Datum.finite s c q).Valid f) :
    mode.rootRound negative degree (((c : ℚ) * (10 : ℚ) ^ q) ^ degree /
      (10 : ℚ) ^ ((degree : Int) * rootQuantum f degree (((c : ℚ) * (10 : ℚ) ^ q) ^ degree))) <
      f.coefficientBound := by
  have hq := rootQuantum_le_of_valid f hn hvalid
  have hbound := div_rootQuantum_lt f (Nat.pos_of_ne_zero hn) (((c : ℚ) * (10 : ℚ) ^ q) ^ degree)
  rw [scaled_decimal_pow degree c hq] at hbound ⊢
  rw [mode.rootRound_nat_pow negative hn]
  exact_mod_cast lt_of_pow_lt_pow_left₀ degree (Nat.cast_nonneg _) hbound

/-- The normalized quantum of an exact root is at most that of every valid representation. -/
theorem rootPair_quantum_le_of_valid (f : Format) (mode : RoundingMode) (negative : Bool)
    {degree : Nat} (hn : degree ≠ 0) {s : Bool} {c : Nat} {q : Int}
    (hvalid : (Datum.finite s c q).Valid f) :
    (rootPair f mode negative degree (((c : ℚ) * (10 : ℚ) ^ q) ^ degree)).2 ≤ q := by
  have hlt := rootRound_lt_coefficientBound_of_valid f mode negative hn hvalid
  simp only [rootPair, f.carry_eq, ite_eq_right (Nat.ne_of_lt hlt)]
  exact rootQuantum_le_of_valid f hn hvalid

/-- All rounding modes recover the magnitude of a representable root of either sign. -/
theorem rootPair_exact_value (f : Format) (mode : RoundingMode) (negative : Bool)
    {degree : Nat} (hn : degree ≠ 0) {s : Bool} {c : Nat} {q : Int}
    (hvalid : (Datum.finite s c q).Valid f) :
    let pair := rootPair f mode negative degree (((c : ℚ) * (10 : ℚ) ^ q) ^ degree)
    (pair.1 : ℚ) * (10 : ℚ) ^ pair.2 = (c : ℚ) * (10 : ℚ) ^ q := by
  dsimp only
  rw [rootPair_value]
  exact mode.rootRound_exact_value negative hn c (rootQuantum_le_of_valid f hn hvalid)

/-- A representable positive-degree root raises none of the five default exceptions. -/
theorem rootMagnitude_exact_status (f : Format) (mode : RoundingMode) (negative : Bool)
    {degree : Nat} (hn : degree ≠ 0) (preferred : Int) {s : Bool} {c : Nat} {q : Int}
    (hvalid : (Datum.finite s c q).Valid f) :
    (rootMagnitude f mode negative degree (((c : ℚ) * (10 : ℚ) ^ q) ^ degree) preferred).status =
      {} := by
  have hq := (rootPair_quantum_le_of_valid f mode negative hn hvalid).trans
    ((Datum.valid_quantum_iff ..).mp hvalid).2.2
  have hv := rootPair_exact_value f mode negative hn hvalid
  simp [rootMagnitude, not_lt.mpr hq, hv]

/-- The signed value of a representable positive-degree root is exact in every mode. -/
theorem rootMagnitude_exact (f : Format) (mode : RoundingMode) (negative : Bool) {degree : Nat}
    (hn : degree ≠ 0) (preferred : Int) {s : Bool} {c : Nat} {q : Int}
    (hvalid : (Datum.finite s c q).Valid f) :
    (rootMagnitude f mode negative degree (((c : ℚ) * (10 : ℚ) ^ q) ^ degree)
      preferred).value.toRat? =
        some ((if negative then -1 else 1) * ((c : ℚ) * (10 : ℚ) ^ q)) := by
  have hq := (rootPair_quantum_le_of_valid f mode negative hn hvalid).trans
    ((Datum.valid_quantum_iff ..).mp hvalid).2.2
  rw [rootMagnitude_value f mode negative degree _ preferred hq, mul_assoc,
    mode.rootRound_exact_value negative hn c (rootQuantum_le_of_valid f hn hvalid)]

/-- A zero magnitude at positive degree retains the requested sign, with no flags and with its
preferred quantum clamped to the format's exponent range. -/
theorem rootMagnitude_zero (f : Format) (mode : RoundingMode) (s : Bool) {degree : Nat}
    (hn : degree ≠ 0) (preferred : Int) : rootMagnitude f mode s degree 0 preferred =
      { value := .finite s 0 (max f.minQuantum (min preferred f.maxQuantum)) } := by
  have hq : rootQuantum f degree 0 = f.minQuantum := by
    have hp := f.precision_pos
    simp only [rootQuantum_eq, zero_div, rootScaleShift, Nat.floor_zero, Nat.log_zero_right,
      Nat.zero_div, zero_add]
    omega
  have hr : mode.rootRound s degree 0 = 0 := by simpa [hn] using mode.rootRound_nat_pow s hn 0
  have hp : rootPair f mode s degree 0 = (0, f.minQuantum) := by
    simp [rootPair, f.carry_eq, hq, hr, f.coefficientBound_pos.ne]
  calc
    rootMagnitude f mode s degree 0 preferred = projectMagnitude f mode s 0 preferred := by
      simp [rootMagnitude, hp, hn, not_lt.mpr f.minQuantum_le_maxQuantum, projectMagnitude]
    _ = _ := projectMagnitude_zero f mode s preferred

end FloatLib.Floats.Formats.DecimalInterchange
