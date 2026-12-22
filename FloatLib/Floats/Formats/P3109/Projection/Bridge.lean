module

public import FloatLib.Floats.Formats.P3109.Projection.Rational.Semantics

/-!
# Dyadic precision rounding is rational precision rounding

The dyadic kernel uses shifts rather than rational division. For a nonzero input the two kernels
choose the same quantum; the discarded bits are precisely the fractional part at that quantum.
Applying the same selection rule then gives equality of whole dyadic records. At zero both kernels
return the canonical zero even if the input stores a different sign or exponent.
-/

@[expose] public section

open FloatLib.Numerics

namespace FloatLib.Floats.Formats.P3109
namespace Format

/--
Quantum exponent selected by P3109 precision rounding for a nonzero finite dyadic.

This is the `Q` of Section 4.7.4: the selected precision grid has spacing `2^Q` before saturation.
-/
def quantumExponent (format : Format) (value : Numerics.Dyadic) : Int :=
  max (Int.ofNat value.significand.log2 + value.exponent) format.minimumNormalExponent -
    Int.ofNat format.precision + 1

/-- The quantum `2^Q` as a positive rational. -/
theorem quantum_pos (format : Format) (value : Numerics.Dyadic) :
    (0 : Rat) < (2 : Rat) ^ format.quantumExponent value :=
  zpow_pos (by decide) _

namespace Internal

/-- Rational sign factor of a dyadic. -/
def signRat (negative : Bool) : Rat :=
  RationalRounding.signed negative 1

private theorem toRat_eq_signRat (value : Numerics.Dyadic) :
    value.toRat = signRat value.negative * (value.significand : Rat) * (2 : Rat) ^
      value.exponent := by
  cases hnegative : value.negative <;>
    simp [Numerics.Dyadic.toRat, Numerics.Dyadic.signedSignificand, signRat,
      RationalRounding.signed, hnegative]

/--
Structural description of one precision-rounding step.

The input equals `sign * (lower + rem / 2^d) * 2^Q` with `rem < 2^d`, and the result significand
is `lower` or `lower + 1`, as `roundAway` decides. A zero significand rounds to zero with
`lower = rem = d = 0`.
-/
theorem roundFiniteToPrecision_spec
    (format : Format) (mode : RoundingMode) (value : Numerics.Dyadic) :
    ∃ lower rem d : Nat,
      rem < 2 ^ d ∧
      value.toRat =
        signRat value.negative * ((lower : Rat) + (rem : Rat) / 2 ^ d) *
          (2 : Rat) ^ format.quantumExponent value ∧
      (format.roundFiniteToPrecision mode value).significand =
        (if roundAway format mode value.negative (format.quantumExponent value)
            lower rem d then lower + 1 else lower) ∧
      (format.roundFiniteToPrecision mode value).toRat =
        signRat value.negative *
          ((format.roundFiniteToPrecision mode value).significand : Rat) *
          (2 : Rat) ^ format.quantumExponent value := by
  by_cases hzero : value.significand = 0
  · refine ⟨0, 0, 0, by decide, ?_, ?_, ?_⟩
    · rw [toRat_eq_signRat, hzero]
      simp
    · simp [roundFiniteToPrecision, hzero, roundAway, Numerics.Dyadic.zero]
    · simp [roundFiniteToPrecision, hzero, Numerics.Dyadic.zero, Numerics.Dyadic.toRat,
        Numerics.Dyadic.signedSignificand]
  have hq :
      max (Int.ofNat value.significand.log2 + value.exponent)
          format.minimumNormalExponent - Int.ofNat format.precision + 1 =
        format.quantumExponent value := rfl
  unfold roundFiniteToPrecision
  simp only [beq_iff_eq, hzero, ite_false]
  rw [hq]
  split
  next _ shift heq =>
    refine ⟨Nat.shiftLeft value.significand shift, 0, 0, by decide, ?_, ?_, ?_⟩
    · have hexp : value.exponent = format.quantumExponent value + shift := by
        simp only [Int.ofNat_eq_natCast] at heq
        omega
      rw [toRat_eq_signRat, hexp, zpow_add₀ (by decide : (2 : Rat) ≠ 0), zpow_natCast,
        Nat.shiftLeft_eq', Nat.shiftLeft_eq]
      push_cast
      ring
    · simp [roundAway]
    · rw [toRat_eq_signRat]
  next _ shift heq =>
    refine ⟨Nat.shiftRight value.significand (shift + 1),
      shiftRightRemainder value.significand (shift + 1), shift + 1, ?_, ?_, ?_, ?_⟩
    · rw [shiftRightRemainder_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · have hexp : value.exponent = format.quantumExponent value - (shift + 1 : Nat) := by
        rw [Int.negSucc_eq] at heq
        push_cast
        omega
      rw [toRat_eq_signRat, hexp, zpow_sub₀ (by decide : (2 : Rat) ≠ 0), zpow_natCast,
        shiftRightRemainder_eq_mod, Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow]
      have hdecompose := Nat.div_add_mod value.significand (2 ^ (shift + 1))
      have hcast : (value.significand : Rat) =
          2 ^ (shift + 1) * ((value.significand / 2 ^ (shift + 1) : Nat) : Rat) +
            ((value.significand % 2 ^ (shift + 1) : Nat) : Rat) := by
        exact_mod_cast hdecompose.symm
      have hpow : ((2 : Rat) ^ (shift + 1)) ≠ 0 := NeZero.ne _
      rw [hcast]
      field_simp
    · split <;> rename_i hrounded
      all_goals (split <;> simp_all)
    · split <;> rename_i hrounded
      · rw [toRat_eq_signRat]
        push_cast
        rfl
      · split <;> rename_i hl
        · simp_all
        · rw [toRat_eq_signRat]

/-- Scaling a dyadic fraction by a power of two agrees with exact rational division. -/
theorem scaleFractionFloor_eq_rational (remainder discarded output : Nat) :
    scaleFractionFloor remainder discarded output =
      scaleRationalFractionFloor remainder (2 ^ discarded) output := by
  unfold scaleFractionFloor scaleRationalFractionFloor
  simp only [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.shiftRight_eq',
    Nat.shiftRight_eq_div_pow]
  split
  · rename_i h
    have hp : 2 ^ output = 2 ^ (output - discarded) * 2 ^ discarded := by
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [hp, ← Nat.mul_assoc, Nat.mul_div_cancel]
    exact Nat.two_pow_pos _
  · rename_i h
    have hp : 2 ^ discarded = 2 ^ output * 2 ^ (discarded - output) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hp, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel]
    exact Nat.two_pow_pos _

/-- The same scaling identity before taking a floor or nearest integer. -/
theorem scaled_fraction_eq (remainder discarded output : Nat) :
    ((remainder : Rat) / 2 ^ discarded) * 2 ^ output =
      if discarded ≤ output then (remainder : Rat) * 2 ^ (output - discarded)
      else (remainder : Rat) / 2 ^ (discarded - output) := by
  split
  · rename_i h
    have hp : (2 : Rat) ^ output = 2 ^ (output - discarded) * 2 ^ discarded := by
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [hp]
    field_simp
  · rename_i h
    have hp : (2 : Rat) ^ discarded = 2 ^ output * 2 ^ (discarded - output) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hp]
    field_simp

/-- The shift-based stochastic-C helper computes the report's RNITE. -/
theorem scaleFractionNearestEven_eq (remainder discarded output : Nat) :
    scaleFractionNearestEven remainder discarded output =
      RoundingFormula.nearestEven (((remainder : Rat) / 2 ^ discarded) * 2 ^ output) := by
  rw [scaled_fraction_eq]
  unfold scaleFractionNearestEven
  split
  · have hc : (remainder : Rat) * 2 ^ (output - discarded) =
        ((remainder * 2 ^ (output - discarded) : Nat) : Rat) := by norm_cast
    have hn (n : Nat) : RoundingFormula.nearestEven (n : Rat) = n := by
      simp only [RoundingFormula.nearestEven, Nat.floor_natCast]
      simp
    rw [hc]
    rw [hn]
    simp [Nat.shiftLeft_eq]
  · rw [Numerics.roundShiftRightEven_eq_roundQuotientEven,
      RationalRounding.roundQuotientEven_eq_nearestEven _ _ (Nat.two_pow_pos _)]
    norm_cast

/-- Every valid dyadic remainder uses the report's rational rounding decision. -/
theorem roundAway_eq_rational (format : Format) (mode : RoundingMode)
    (negative : Bool) (quantum : Int) (lower remainder discarded : Nat)
    (hrange : remainder < 2 ^ discarded) :
    roundAway format mode negative quantum lower remainder discarded =
      RoundingFormula.roundAway mode negative (format.lowerCodeIsEven quantum lower)
        ((remainder : Rat) / 2 ^ discarded) := by
  have hb := RationalRounding.roundRationalAwayWithParity_eq mode negative
    (format.lowerCodeIsEven quantum lower) remainder (2 ^ discarded) (Nat.two_pow_pos discarded)
  push_cast at hb
  rw [← hb]
  by_cases hr : remainder = 0
  · simp [roundAway, roundRationalAwayWithParity, hr]
  have hd : 0 < discarded := by
    by_contra h
    have : discarded = 0 := by omega
    simp only [this, pow_zero, Nat.lt_one_iff] at hrange
    omega
  have hp : 2 ^ discarded = 2 * 2 ^ (discarded - 1) := by
    obtain ⟨n, rfl⟩ : ∃ n, discarded = n + 1 := ⟨discarded - 1, by omega⟩
    simp [pow_succ, Nat.mul_comm]
  have heven :
      scaleFractionNearestEven remainder discarded =
        scaleRationalFractionNearestEven remainder (2 ^ discarded) := by
    funext output
    rw [scaleFractionNearestEven_eq,
      RationalRounding.scaleRationalFractionNearestEven_eq _ _ _ (Nat.two_pow_pos _)]
    norm_cast
  have hpos : 0 < 2 ^ (discarded - 1) := Nat.two_pow_pos _
  have hbelow : remainder < 2 * 2 ^ (discarded - 1) := hp ▸ hrange
  -- The top discarded bit compares the remainder with half of `2^discarded`.
  have hhalf : remainder.testBit (discarded - 1) = decide (2 ^ discarded ≤ 2 * remainder) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide, hp]
    generalize 2 ^ (discarded - 1) = p at hpos hbelow ⊢
    constructor
    · intro h
      by_contra hc
      have : remainder / p = 0 := Nat.div_eq_of_lt (by omega)
      omega
    · intro h
      have : remainder / p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      omega
  -- Above the top bit, a nonzero rest makes the remainder exceed that half.
  have habove : (decide (2 ^ discarded ≤ 2 * remainder) &&
      Numerics.shiftRightRemainder remainder (discarded - 1) != 0) =
        decide (2 ^ discarded < 2 * remainder) := by
    rw [shiftRightRemainder_eq_mod, hp]
    generalize 2 ^ (discarded - 1) = p at hpos hbelow ⊢
    have hmod : p ≤ remainder → remainder % p = remainder - p := fun hle => by
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨hle, hne⟩
      have := hmod (by omega)
      omega
    · intro hlt
      exact ⟨by omega, by rw [hmod (by omega)]; omega⟩
  cases mode <;>
    simp only [roundAway, roundRationalAwayWithParity, beq_iff_eq, hr, ite_false,
      scaleFractionFloor_eq_rational, heven, hhalf, habove]
  -- Only `nearest` is left: its tie `2^discarded = 2 * remainder` is `≤` without `<`.
  by_cases hlt : 2 ^ discarded < 2 * remainder
  · simp [hlt]
  · by_cases htie : 2 ^ discarded = 2 * remainder
    · simp [htie]
    · have hle : ¬ 2 ^ discarded ≤ 2 * remainder := by omega
      simp [hlt, hle, beq_false_of_ne htie]

end Internal

private theorem abs_toRat (value : Numerics.Dyadic) :
    |value.toRat| = (value.significand : Rat) * (2 : Rat) ^ value.exponent := by
  cases hsign : value.negative <;>
    simp [Numerics.Dyadic.toRat, Numerics.Dyadic.signedSignificand, hsign, abs_mul,
      abs_of_pos (zpow_pos (by decide : (0 : Rat) < 2) value.exponent)]

/-- Nonzero dyadic and rational inputs select the same quantum. The stored exponent of a
noncanonical zero is not constrained by its rational value. -/
theorem quantumExponent_eq_rational (format : Format) (value : Numerics.Dyadic)
    (hn : value.significand ≠ 0) :
    format.quantumExponent value = RationalRounding.quantum format.precision
      format.exponentBias value.toRat := by
  let leading := (value.significand.log2 : Int) + value.exponent
  have hlow : (2 : Rat) ^ value.significand.log2 ≤ value.significand := by
    exact_mod_cast (Nat.log2_self_le hn)
  have hhigh : (value.significand : Rat) < 2 ^ (value.significand.log2 + 1) := by
    exact_mod_cast (Nat.lt_log2_self (n := value.significand))
  have hdy : (2 : Rat) ^ leading ≤ |value.toRat| ∧ |value.toRat| < (2 : Rat) ^ (leading + 1) := by
    rw [abs_toRat, show leading + 1 = ((value.significand.log2 + 1 : Nat) : Int) +
      value.exponent by dsimp [leading]; omega]
    dsimp only [leading]
    rw [zpow_add₀ (by norm_num : (2 : Rat) ≠ 0), zpow_add₀ (by norm_num : (2 : Rat) ≠ 0)]
    have hp := zpow_pos (by decide : (0 : Rat) < 2) value.exponent
    simpa only [zpow_natCast, mul_le_mul_iff_of_pos_right hp, mul_lt_mul_iff_of_pos_right hp]
      using And.intro hlow hhigh
  have heq : leading = RationalBinary.floorLog2 value.toRat.num.natAbs value.toRat.den := by
    rw [RationalRounding.magnitude_eq_ratio] at hdy
    symm
    apply BinaryInterchange.Model.floorLog2_eq_of_bounds
    · change (2 : ℝ) ^ leading ≤ _
      simpa only [Rat.cast_zpow, Rat.cast_ofNat, Rat.cast_div, Rat.cast_natCast] using
        (Rat.cast_le (K := ℝ)).2 hdy.1
    · change _ < (2 : ℝ) ^ (leading + 1)
      simpa only [Rat.cast_zpow, Rat.cast_ofNat, Rat.cast_div, Rat.cast_natCast] using
        (Rat.cast_lt (K := ℝ)).2 hdy.2
  unfold quantumExponent RationalRounding.quantum
  rw [show Int.ofNat value.significand.log2 + value.exponent = _ from heq]
  rfl

/-- The shift kernel canonicalizes each zero result; every other result carries the input sign
and the selected quantum. -/
theorem roundFiniteToPrecision_shape (format : Format) (mode : RoundingMode)
    (value : Numerics.Dyadic) :
    let result := format.roundFiniteToPrecision mode value
    result = if result.significand = 0 then Numerics.Dyadic.zero
      else ⟨value.negative, result.significand, format.quantumExponent value⟩ := by
  dsimp only
  unfold roundFiniteToPrecision
  simp only [beq_iff_eq]
  split
  · simp
  · rename_i hn
    split
    · simp [Nat.shiftLeft_eq, hn, quantumExponent]
    · split <;> split <;> simp_all [quantumExponent]

private theorem sign_of_nonzero (value : Numerics.Dyadic) (hn : value.significand ≠ 0) :
    decide (value.toRat.num < 0) = value.negative := by
  cases h : value.negative with
  | false =>
    simp [not_lt_of_ge (Rat.num_nonneg.mpr (value.toRat_pos_of_significand_ne_zero hn h).le)]
  | true => simp [Rat.num_neg.mpr (value.toRat_neg_of_significand_ne_zero hn h)]

/-- The shift kernel selects the same natural significand as rounding the scaled rational
magnitude at the dyadic quantum. This includes zero and every stochastic word. -/
theorem roundFiniteToPrecision_significand (format : Format) (mode : RoundingMode)
    (value : Numerics.Dyadic) : (format.roundFiniteToPrecision mode value).significand =
      RationalRounding.roundedInteger mode (value.toRat.num < 0)
        (format.lowerCodeIsEven (format.quantumExponent value))
        (RationalRounding.scaledMagnitude value.toRat (format.quantumExponent value)) := by
  by_cases hn : value.significand = 0
  · simp [roundFiniteToPrecision, hn, (Numerics.Dyadic.toRat_eq_zero_iff value).2 hn,
      RationalRounding.scaledMagnitude, RationalRounding.roundedInteger]
  obtain ⟨lower, remainder, discarded, hrem, hinput, hsig, _⟩ :=
    Internal.roundFiniteToPrecision_spec format mode value
  let fraction := (remainder : Rat) / 2 ^ discarded
  have hf0 : 0 ≤ fraction := by dsimp [fraction]; positivity
  have hf1 : fraction < 1 := by
    apply (div_lt_one (by positivity)).mpr
    exact_mod_cast hrem
  have hscaled : RationalRounding.scaledMagnitude value.toRat (format.quantumExponent value) =
      lower + fraction := by
    unfold RationalRounding.scaledMagnitude
    rw [hinput, abs_mul, abs_mul, abs_of_pos (format.quantum_pos value),
      abs_of_nonneg (show 0 ≤ (lower : Rat) + fraction by positivity)]
    have habs : |Internal.signRat value.negative| = 1 := by
      cases value.negative <;> simp [Internal.signRat, RationalRounding.signed]
    rw [habs, one_mul, mul_assoc, ← zpow_add₀ (by norm_num : (2 : Rat) ≠ 0)]
    simp [fraction]
  have hfloor : ⌊(lower : Rat) + fraction⌋₊ = lower := by
    apply (Nat.floor_eq_iff (by positivity)).2
    exact ⟨by linarith, by linarith⟩
  have hrounded : RationalRounding.roundedInteger mode value.negative
      (format.lowerCodeIsEven (format.quantumExponent value))
      (RationalRounding.scaledMagnitude value.toRat (format.quantumExponent value)) =
        (format.roundFiniteToPrecision mode value).significand := by
    rw [hsig, Internal.roundAway_eq_rational _ _ _ _ _ _ _ hrem, hscaled]
    simp [RationalRounding.roundedInteger, hfloor, fraction]
  rw [sign_of_nonzero value hn]
  exact hrounded.symm

/-- On every finite dyadic input the two precision kernels return the same record, including
the sign and exponent of a rounded zero. Neither input canonicality nor saturation is assumed. -/
theorem roundFiniteToPrecision_eq_rational (format : Format) (mode : RoundingMode)
    (value : Numerics.Dyadic) : format.roundFiniteToPrecision mode value =
      format.roundFiniteRatToPrecision mode value.toRat := by
  by_cases hn : value.significand = 0
  · simp [roundFiniteToPrecision, roundFiniteRatToPrecision, hn,
      (Numerics.Dyadic.toRat_eq_zero_iff value).2 hn]
  rw [roundFiniteRatToPrecision_shape, ← format.quantumExponent_eq_rational _ hn,
    ← roundFiniteToPrecision_significand, sign_of_nonzero value hn]
  exact format.roundFiniteToPrecision_shape mode value

/-- The value of dyadic precision rounding is rational `roundAt` at the dyadic input's quantum.
At a zero input `roundAt` returns zero at any quantum. -/
theorem roundFiniteToPrecision_toRat (format : Format) (mode : RoundingMode)
    (value : Numerics.Dyadic) : (format.roundFiniteToPrecision mode value).toRat =
      RationalRounding.roundAt mode (format.quantumExponent value)
        (format.lowerCodeIsEven (format.quantumExponent value)) value.toRat := by
  rw [roundFiniteToPrecision_eq_rational, roundFiniteRatToPrecision_toRat, RationalRounding.round]
  by_cases hn : value.significand = 0
  · simp [(Numerics.Dyadic.toRat_eq_zero_iff value).2 hn]
  rw [quantumExponent_eq_rational _ _ hn, funext (format.lowerCodeIsEven_eq _)]

end Format
end FloatLib.Floats.Formats.P3109
