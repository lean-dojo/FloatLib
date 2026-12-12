/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.DecimalInterchange.Projection.Semantics
public import FloatLib.Floats.Formats.Flocq.Calculation.GuardSticky
public import FloatLib.Floats.Formats.Flocq.Theory.Format.Formats
public import FloatLib.Floats.Formats.Flocq.Theory.Rounding.Affine
public import FloatLib.Floats.Formats.Flocq.Theory.Rounding.Order

/-!
# Decimal projection and real rounding

For a nonzero magnitude, the decimal digit count selects the same quantum as the radix-ten
Flocq model. At that quantum the integer part and the position of the remainder relative to
zero and one half determine how every mode rounds the signed coefficient. A projection that
raises no overflow flag therefore denotes `roundTo` on the real grid, including subnormals
and ties. The preferred quantum and the sign
chosen for exact zero may affect the encoding but not this real value.

The real grid has no upper exponent bound. Finiteness of the delivered datum suffices at
nearest-even, where overflow delivers infinity. It does not suffice in every mode: on
overflow a directed projection can return the largest finite datum instead.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange.Transcendentals

open FloatLib.Numerics

/-- Decimal precision and gradual underflow, with an unbounded upper exponent. -/
def fexpOf (f : Format) : ℤ → ℤ :=
  Flocq.fltExp f.minQuantum f.precision

/-- The exponent function of a decimal descriptor is a valid exponent function. -/
instance (f : Format) : Flocq.ValidExp (fexpOf f) :=
  Flocq.validExp_flt f.minQuantum f.precision (by exact_mod_cast f.precision_pos)

/--
Rounding of a real number onto the decimal grid of `f`, with its precision and gradual
underflow and no upper bound on the exponent, in the direction `mode`.
-/
noncomputable def roundTo (f : Format) (mode : RoundingMode) (x : ℝ) : ℝ :=
  Flocq.round (β := decimalRadix) (fexp := fexpOf f) (Flocq.roundingFunction mode.toIEEE) x

/-- Nearest-even real rounding at the descriptor's decimal precision and least quantum. -/
noncomputable abbrev roundAt (f : Format) (x : ℝ) : ℝ :=
  dsimp% only [roundTo, RoundingMode.toIEEE, Flocq.roundingFunction] roundTo f .nearest x

/-- Specializing `roundTo` to nearest-even gives `roundAt`. -/
theorem roundTo_nearest (f : Format) (x : ℝ) : roundTo f .nearest x = roundAt f x :=
  rfl

/-- Every direction fixes zero. -/
@[simp] theorem roundTo_zero (f : Format) (mode : RoundingMode) : roundTo f mode 0 = 0 :=
  Flocq.round_preserves_generic _ 0 Flocq.genericRepresentable_zero

/-- Every direction is monotone. -/
theorem roundTo_mono (f : Format) (mode : RoundingMode) {x y : ℝ} (hxy : x ≤ y) :
    roundTo f mode x ≤ roundTo f mode y :=
  Flocq.round_mono (Flocq.roundingFunction mode.toIEEE) hxy

/-- The real decimal rounding specification fixes zero. -/
theorem roundAt_zero (f : Format) : roundAt f 0 = 0 :=
  roundTo_zero f .nearest

/-- Decimal nearest-even rounding is monotone across canonical-exponent boundaries. -/
theorem roundAt_mono (f : Format) {x y : ℝ} (hxy : x ≤ y) :
    roundAt f x ≤ roundAt f y :=
  roundTo_mono f .nearest hxy

/-- A radix-ten power on the real Flocq grid is the cast of the rational power of ten. -/
private theorem bpow_decimalRadix (e : ℤ) :
    Flocq.bpow decimalRadix e = (((10 : ℚ) ^ e : ℚ) : ℝ) := by
  simp [Flocq.bpow, Radix.toReal, decimalRadix]

/-- The exact decimal digit count selects the Flocq canonical exponent away from zero. -/
theorem cexp_eq_roundingQuantum (f : Format) {x : ℚ} (hx : x ≠ 0) :
    Flocq.cexp decimalRadix (fexpOf f) (x : ℝ) = roundingQuantum f |x| := by
  have hxreal : (x : ℝ) ≠ 0 := by exact_mod_cast hx
  have hmin := roundingQuantum_ge_min f |x|
  have hu : 0 < (10 : ℚ) ^ roundingQuantum f |x| := zpow_pos (by norm_num) _
  have hupper := (div_lt_iff₀ hu).mp (div_roundingQuantum_lt f |x|)
  rw [Format.coefficientBound_eq, Nat.cast_pow, Nat.cast_ofNat] at hupper
  have hupper' : |(x : ℝ)| <
      Flocq.bpow decimalRadix (roundingQuantum f |x| + (f.precision : ℤ)) := by
    rw [bpow_decimalRadix, ← Rat.cast_abs, Rat.cast_lt, zpow_add₀ (by norm_num), zpow_natCast,
      mul_comm]
    exact hupper
  have hmag := Flocq.magnitude_le_of_abs_lt_bpow decimalRadix
    (x : ℝ) _ hxreal hupper'
  apply le_antisymm
  · change max (Flocq.magnitude decimalRadix (x : ℝ) - f.precision)
        f.minQuantum ≤ roundingQuantum f |x|
    exact max_le (by omega) hmin
  · by_cases hq : roundingQuantum f |x| = f.minQuantum
    · change roundingQuantum f |x| ≤
        max (Flocq.magnitude decimalRadix (x : ℝ) - f.precision) f.minQuantum
      rw [hq]
      exact le_max_right _ _
    · have hstrict : f.minQuantum < roundingQuantum f |x| :=
        lt_of_le_of_ne hmin (Ne.symm hq)
      have hlower := (le_div_iff₀ hu).mp
        (payloadBound_le_div_roundingQuantum f hstrict)
      rw [Format.payloadBound_eq, Nat.cast_pow, Nat.cast_ofNat] at hlower
      have hprec : ((f.precision - 1 : ℕ) : ℤ) = (f.precision : ℤ) - 1 := by
        have := f.precision_pos
        omega
      have hlower' :
          Flocq.bpow decimalRadix (roundingQuantum f |x| + f.precision - 1) ≤
            |(x : ℝ)| := by
        rw [show roundingQuantum f |x| + (f.precision : ℤ) - 1 =
          ((f.precision - 1 : ℕ) : ℤ) + roundingQuantum f |x| by omega, bpow_decimalRadix,
          ← Rat.cast_abs, Rat.cast_le, zpow_add₀ (by norm_num), zpow_natCast]
        exact hlower
      have hmag' := (Flocq.bpow_lt_bpow_iff decimalRadix _ _).mp
        (hlower'.trans_lt (Flocq.abs_lt_bpow_magnitude decimalRadix (x : ℝ)))
      change roundingQuantum f |x| ≤
        max (Flocq.magnitude decimalRadix (x : ℝ) - f.precision) f.minQuantum
      exact le_max_of_le_left (by omega)

/-- Decimal nearest-even coefficient rounding uses the shared exact quotient decision. -/
theorem roundMagnitude_eq_roundQuotientEven (s : Bool) (x : ℚ) :
    RoundingMode.nearest.roundMagnitude s x =
      roundQuotientEven x.num.toNat x.den := by
  rw [RoundingMode.roundMagnitude_eq_quotientMagnitude]
  rfl

/-- The real specification agrees with exact rational rounding at the selected quantum, zero
included. -/
theorem roundAt_ratCast (f : Format) (x : ℚ) :
    roundAt f (x : ℝ) =
      (roundRatEven (x / (10 : ℚ) ^ roundingQuantum f |x|) : ℝ) *
        (10 : ℝ) ^ roundingQuantum f |x| := by
  by_cases hx : x = 0
  · simp [hx, roundRatEven, roundQuotientEven]
  change (Flocq.nearestEven
      (Flocq.scaledMantissa decimalRadix (fexpOf f) (x : ℝ)) : ℝ) *
      Flocq.bpow decimalRadix (Flocq.cexp decimalRadix (fexpOf f) (x : ℝ)) = _
  rw [Flocq.scaledMantissa_eq_div, cexp_eq_roundingQuantum f hx]
  change (Flocq.nearestEven ((x : ℝ) / (10 : ℝ) ^ roundingQuantum f |x|) : ℝ) *
    (10 : ℝ) ^ roundingQuantum f |x| = _
  have hcast : (x : ℝ) / (10 : ℝ) ^ roundingQuantum f |x| =
      ((x / (10 : ℚ) ^ roundingQuantum f |x| : ℚ) : ℝ) := by push_cast; rfl
  rw [hcast, Flocq.nearestEven_ratCast]

private theorem exists_coefficient_bracket (y : ℚ) (hy : 0 ≤ y) :
    ∃ guard sticky : Bool,
      Flocq.InbetweenInt (⌊y⌋₊ : ℤ) (y : ℝ) (Flocq.guardStickyLocation guard sticky) ∧
      ∀ (mode : RoundingMode) (negative : Bool), mode.roundMagnitude negative y =
        if (mode.toIEEE.magnitudeRounding negative).increment (⌊y⌋₊ % 2 == 1) guard sticky
        then ⌊y⌋₊ + 1 else ⌊y⌋₊ := by
  let lower := ⌊y⌋₊
  by_cases he : y = (lower : ℚ)
  · refine ⟨false, false, .exact (by exact_mod_cast he), ?_⟩
    intro mode negative
    simpa only [MagnitudeRounding.increment_false_false, Bool.false_eq_true, ite_false] using
      (congrArg (mode.roundMagnitude negative) he).trans
        (mode.roundMagnitude_natCast negative lower)
  have hlow : (lower : ℚ) < y := lt_of_le_of_ne (Nat.floor_le hy) (Ne.symm he)
  have hhigh : y < (lower : ℚ) + 1 := Nat.lt_floor_add_one y
  let middle := (lower : ℚ) + 1 / 2
  let order := cmp y middle
  have hcast : (middle : ℝ) = (lower : ℝ) + 1 / 2 := by simp [middle]
  have horder : cmp (y : ℝ) ((lower : ℝ) + 1 / 2) = order := by
    rw [← hcast]
    simp only [order, cmp, cmpUsing, Rat.cast_lt]
  refine ⟨order != .lt, order != .eq, ?_, ?_⟩
  · rw [← horder]
    apply Flocq.inbetweenInt_of_cmp_half
    · exact_mod_cast hlow
    · have h : y < ((lower + 1 : Nat) : ℚ) := by exact_mod_cast hhigh
      exact_mod_cast h
  · intro mode negative
    rw [RoundingMode.roundMagnitude_eq]
    change (if mode.increment negative lower (y - lower) then lower + 1 else lower) = _
    have hpos : 0 < y - lower := sub_pos.mpr hlow
    rcases lt_trichotomy y middle with hlt | heq | hgt
    · have ho : order = .lt := (cmp_eq_lt_iff _ _).2 hlt
      have hhalf : 2 * (y - lower) < 1 := by dsimp [middle] at hlt; linarith
      cases mode <;> cases negative <;>
        simp [RoundingMode.increment, RoundingMode.toIEEE,
          BinaryInterchange.Model.IEEERoundingMode.magnitudeRounding, MagnitudeRounding.increment,
          ho, hhalf.ne, not_lt.mpr hhalf.le, not_le.mpr hhalf, hpos, lower]
    · have ho : order = .eq := (cmp_eq_eq_iff _ _).2 heq
      have hhalf : 2 * (y - lower) = 1 := by dsimp [middle] at heq; linarith
      cases mode <;> cases negative <;>
        simp [RoundingMode.increment, RoundingMode.toIEEE,
          BinaryInterchange.Model.IEEERoundingMode.magnitudeRounding, MagnitudeRounding.increment,
          ho, hhalf, hpos, lower]
    · have ho : order = .gt := (cmp_eq_gt_iff _ _).2 hgt
      have hhalf : 1 < 2 * (y - lower) := by dsimp [middle] at hgt; linarith
      cases mode <;> cases negative <;>
        simp [RoundingMode.increment, RoundingMode.toIEEE,
          BinaryInterchange.Model.IEEERoundingMode.magnitudeRounding, MagnitudeRounding.increment,
          ho, hhalf, hhalf.le, hpos, lower]

private theorem roundTo_signed_ratCast (f : Format) (mode : RoundingMode) (negative : Bool)
    {x : ℚ} (hx : 0 ≤ x) :
    roundTo f mode (if negative then -(x : ℝ) else (x : ℝ)) =
      (if negative then (-1 : ℝ) else 1) *
        ((mode.roundAt negative x (roundingQuantum f x) : ℝ) * (10 : ℝ) ^ roundingQuantum f x) := by
  rcases hx.eq_or_lt with he | hpos
  · subst x
    have hz : mode.roundMagnitude negative 0 = 0 := mode.roundMagnitude_natCast negative 0
    cases negative <;> simp [RoundingMode.roundAt, hz]
  let quantum := roundingQuantum f x
  let scaled := x / (10 : ℚ) ^ quantum
  have hscaled : 0 ≤ scaled := div_nonneg hpos.le (zpow_pos (by norm_num) _).le
  obtain ⟨guard, sticky, hcell, hincrement⟩ := exists_coefficient_bracket scaled hscaled
  have hq : Flocq.cexp decimalRadix (fexpOf f) (x : ℝ) = quantum := by
    simpa only [abs_of_pos hpos] using cexp_eq_roundingQuantum f hpos.ne'
  have hm : Flocq.scaledMantissa decimalRadix (fexpOf f) (x : ℝ) =
      (scaled : ℝ) := by
    rw [Flocq.scaledMantissa_eq_div, hq]
    simp [Flocq.bpow, decimalRadix, Radix.toReal, scaled]
  rw [← hm] at hcell
  have hround := Flocq.round_signed_of_guardSticky hcell mode.toIEEE negative
  rw [hq, ← hincrement mode negative] at hround
  have hradix : decimalRadix.toReal = 10 := by norm_num [decimalRadix, Radix.toReal]
  simpa only [roundTo, RoundingMode.roundAt, scaled, quantum,
    Flocq.bpow, hradix] using hround

/-- When the overflow flag is clear, projection rounds a signed rational on the real radix-ten
grid with no upper exponent bound. Directed overflow can still deliver a finite value. -/
theorem exists_toRat?_project_eq_roundTo (f : Format) (mode : RoundingMode) (x : ℚ)
    (preferred : ℤ) (negativeZero : Bool)
    (h : (project f mode x preferred negativeZero).status.overflow = false) :
    ∃ value : ℚ, (project f mode x preferred negativeZero).value.toRat? = some value ∧
      (value : ℝ) = roundTo f mode (x : ℝ) := by
  let negative := if x = 0 then negativeZero else decide (x < 0)
  have hq := project_quantum_le_of_no_overflow f mode x preferred negativeZero h
  refine ⟨_, projectMagnitude_value f mode negative |x| preferred hq, ?_⟩
  have hsrat : (if negative then -|x| else |x|) = x := signed_abs x negativeZero
  have hs : (if negative then -((|x| : ℚ) : ℝ) else ((|x| : ℚ) : ℝ)) = (x : ℝ) := by
    calc
      _ = ((if negative then -|x| else |x| : ℚ) : ℝ) := by cases negative <;> simp
      _ = _ := congrArg (fun q : ℚ => (q : ℝ)) hsrat
  refine Eq.trans ?_ ((roundTo_signed_ratCast f mode negative (abs_nonneg x)).symm.trans
    (congrArg (roundTo f mode) hs))
  cases negative <;> norm_num

/-- Every finite nearest-even decimal projection equals the independent real rounding. -/
theorem project_nearest_eq_roundAt (f : Format) (x : ℚ)
    (preferred : ℤ) (negativeZero : Bool)
    {value : ℚ}
    (hvalue : (project f .nearest x preferred negativeZero).value.toRat? = some value) :
    (value : ℝ) = roundAt f (x : ℝ) := by
  let s := if x = 0 then negativeZero else decide (x < 0)
  have hno : (project f .nearest x preferred negativeZero).status.overflow = false := by
    cases h : (project f .nearest x preferred negativeZero).status.overflow with
    | false => rfl
    | true =>
      have ht := (projectMagnitude_overflow_iff f .nearest s |x| preferred).mp h
      change (projectMagnitude f .nearest s |x| preferred).value.toRat? = some value at hvalue
      rw [projectMagnitude_eq, ite_eq_left ht] at hvalue
      cases hvalue
  obtain ⟨q, hq, hr⟩ := exists_toRat?_project_eq_roundTo f .nearest x preferred negativeZero hno
  obtain rfl := Option.some.inj (hq.symm.trans hvalue)
  exact hr

/-- Real interpretation of a decimal datum, with the conventional zero fallback for nonfinite
datums. -/
noncomputable def toReal (datum : Datum) : ℝ :=
  (datum.toRat?.getD 0 : ℚ)

/-- Exact finite decoding commutes with the rational-to-real embedding. -/
theorem toReal_of_toRat?_eq_some {datum : Datum} {value : ℚ}
    (hvalue : datum.toRat? = some value) : toReal datum = (value : ℝ) := by
  simp [toReal, hvalue]

/-- Nearest-even real rounding has at most half a decimal ULP of absolute error. -/
theorem roundAt_error_le_half_ulp (f : Format) (x : ℝ) :
    |roundAt f x - x| ≤ Flocq.ulp decimalRadix (fexpOf f) x / 2 :=
  Flocq.error_bound_ulp Flocq.nearestEven x

/-- The real specification selects a nearest value on the decimal gradual-underflow grid. -/
theorem roundAt_nearest (f : Format) (x : ℝ) :
    Flocq.RoundNearestPoint (Flocq.GenericRepresentable decimalRadix (fexpOf f)) x
      (roundAt f x) :=
  Flocq.round_nearestEven_point x

end FloatLib.Floats.Formats.DecimalInterchange.Transcendentals
