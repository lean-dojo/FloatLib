/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLibHardware.Agreement
public import FloatLibHardware.Value
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Grid
public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.DirectedProof
public import IEEEFloat.Theory.Characterisation

/-!
# Both libraries round a rational alike

lean-hardware-float rounds the magnitude of a rational to an integer multiple of the quantum of its
binade, and FloatLib rounds a real with Flocq's `round`. `rmag_eq_roundAt` and
`signRat_mul_rmag_eq_roundAt` say that the two give the same number, for every IEEE format and every
mode both libraries have.
-/

@[expose] public section

namespace FloatLib.HardwareFloat

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model (IEEERoundingMode)
open FloatLib.Floats.Formats

variable {fmt : FloatFormat}

/-- The least exponents of the two grids agree. -/
theorem minQuantumExp_hardwareFormat (h : fmt.isIEEE = true) :
    (hardwareFormat fmt).emin - (hardwareFormat fmt).fracBits = fmt.minSubnormalExponent := by
  have hb := ((FloatFormat.isIEEE_eq_true_iff fmt).mp h).2
  simp only [IEEEFloat.Format.emin, FloatFormat.minSubnormalExponent,
    FloatFormat.minNormalExponent, bias_hardwareFormat, fracBits_hardwareFormat, hb,
    Int.ofNat_eq_natCast]

/-- For a positive real in the binade of exponent `E` the two libraries choose the same quantum. -/
theorem quantumExp_eq_cexp (h : fmt.isIEEE = true) {y : ℝ} {E : ℤ} (hlo : (2 : ℝ) ^ E ≤ y)
    (hhi : y < (2 : ℝ) ^ (E + 1)) :
    (hardwareFormat fmt).quantumExp E =
      Flocq.cexp Numerics.binaryRadix (Model.fexpOf fmt) y := by
  have hy : 0 < y := (zpow_pos (by norm_num) _).trans_le hlo
  have hmag : Flocq.magnitude Numerics.binaryRadix y = E + 1 := by
    apply Flocq.magnitude_eq_of_bpow_bounds
    · rw [Flocq.bpow_binaryRadix, abs_of_pos hy]; simpa using hlo
    · rw [Flocq.bpow_binaryRadix, abs_of_pos hy]; exact hhi
  have hmin := minQuantumExp_hardwareFormat h
  have hfrac := fracBits_hardwareFormat fmt
  unfold IEEEFloat.Format.quantumExp Flocq.cexp Model.fexpOf Flocq.fltExp
  rw [hmag, ← hmin, hfrac]
  omega

/-- FloatLib's rounding of a positive real in the binade of exponent `E`, on the grid of
lean-hardware-float. -/
theorem roundAt_eq_of_binade (h : fmt.isIEEE = true) (mode : IEEERoundingMode) {y : ℝ} {E : ℤ}
    (hlo : (2 : ℝ) ^ E ≤ y) (hhi : y < (2 : ℝ) ^ (E + 1)) :
    Model.roundAt fmt y mode =
      ((Flocq.roundingFunction mode (y / (2 : ℝ) ^ (hardwareFormat fmt).quantumExp E) : ℤ) : ℝ) *
        (2 : ℝ) ^ (hardwareFormat fmt).quantumExp E := by
  rw [Model.roundAt_eq_round]
  unfold Flocq.round Flocq.toReal Flocq.scaledMantissa
  simp only [← quantumExp_eq_cexp h hlo hhi, Flocq.bpow_binaryRadix]
  rw [zpow_neg, div_eq_mul_inv]

/-- A positive rational lies in the binade that lean-hardware-float computes. -/
theorem log2_bounds {q : ℚ} (hq : 0 < q) :
    (2 : ℝ) ^ IEEEFloat.Rat'.log2 q ≤ q ∧ (q : ℝ) < (2 : ℝ) ^ (IEEEFloat.Rat'.log2 q + 1) := by
  have hlog := IEEEFloat.Rat'.log2_spec hq
  have hcast (k : ℤ) : (((2 : ℚ) ^ k : ℚ) : ℝ) = (2 : ℝ) ^ k := by simp
  exact ⟨hcast _ ▸ Rat.cast_le.mpr hlog.1, hcast _ ▸ Rat.cast_lt.mpr hlog.2⟩

/-- On a nonnegative rational the two integer rounding rules of a mode agree. -/
theorem roundToInt_eq_roundingFunction {mode : IEEERoundingMode} {rm : IEEEFloat.RoundingMode}
    (hm : hardwareMode? mode = some rm) {y : ℚ} (hy : 0 ≤ y) :
    ((IEEEFloat.roundToInt rm false y : ℕ) : ℤ) = Flocq.roundingFunction mode (y : ℝ) := by
  have hfloor : ⌊(y : ℝ)⌋ = ((y.floor.toNat : ℕ) : ℤ) := by
    rw [Rat.floor_cast]
    exact (Int.toNat_of_nonneg (Int.floor_nonneg.mpr hy)).symm
  have hy' : ¬ (y : ℝ) < 0 := not_lt.mpr (by exact_mod_cast hy)
  have hfract : Int.fract (y : ℝ) = ((y - (y.floor.toNat : ℚ) : ℚ) : ℝ) := by
    rw [Int.fract, hfloor]; push_cast; rfl
  have hceil : ⌈(y : ℝ)⌉ = if y - (y.floor.toNat : ℚ) = 0 then ((y.floor.toNat : ℕ) : ℤ)
      else ((y.floor.toNat : ℕ) : ℤ) + 1 := by
    split_ifs with h0
    · have : (y : ℝ) = ((y.floor.toNat : ℤ) : ℝ) := by
        have := sub_eq_zero.mp h0
        exact_mod_cast congrArg (Rat.cast (K := ℝ)) this
      rw [this, Int.ceil_intCast]
    · rw [← hfloor]
      refine Int.ceil_eq_floor_add_one_iff_notMem (y : ℝ) |>.mpr ?_
      rintro ⟨z, hz⟩
      apply h0
      have hz' : Int.fract (y : ℝ) = 0 := by rw [← hz, Int.fract_intCast]
      rw [hfract] at hz'
      exact_mod_cast hz'
  have hlt : Int.fract (y : ℝ) < 1 / 2 ↔ y - (y.floor.toNat : ℚ) < 1 / 2 := by
    rw [hfract, ← Rat.cast_lt (K := ℝ)]; norm_num
  have hgt : 1 / 2 < Int.fract (y : ℝ) ↔ 1 / 2 < y - (y.floor.toNat : ℚ) := by
    rw [hfract, ← Rat.cast_lt (K := ℝ)]; norm_num
  cases mode <;> simp only [hardwareMode?, Option.some.injEq, reduceCtorEq] at hm <;> subst hm
  · change _ = Flocq.nearestEven (y : ℝ)
    rw [← Flocq.nearestChoice_even_eq]
    simp only [Flocq.nearestChoice, Flocq.nearestEvenChoice, IEEEFloat.roundToInt, gt_iff_lt, hlt,
      hgt, hfloor, Int.even_natCast, Nat.even_iff]
    split_ifs <;> simp_all
  · simp only [Flocq.roundingFunction, Flocq.nearestChoice, Flocq.nearestAwayChoice,
      IEEEFloat.roundToInt, gt_iff_lt, hlt, hgt, hfloor]
    split_ifs <;> simp_all
  · simp [Flocq.roundingFunction, Flocq.truncRound, IEEEFloat.roundToInt, hy', hfloor]
  · simp only [Flocq.roundingFunction, Flocq.ceilRound, IEEEFloat.roundToInt, hceil]
    split_ifs <;> simp_all
  · simp [Flocq.roundingFunction, Flocq.floorRound, IEEEFloat.roundToInt, hfloor]

/-- The mode of the magnitude of a negative number: the two infinity directions change places. -/
theorem roundToInt_true {mode : IEEERoundingMode} {rm : IEEEFloat.RoundingMode}
    (hm : hardwareMode? mode = some rm) :
    ∃ rm', hardwareMode? mode.negate = some rm' ∧
      ∀ y, IEEEFloat.roundToInt rm true y = IEEEFloat.roundToInt rm' false y := by
  cases mode <;> simp only [hardwareMode?, Option.some.injEq, reduceCtorEq] at hm <;> subst hm <;>
    exact ⟨_, rfl, fun y => by simp [IEEEFloat.roundToInt]⟩

/-- The magnitude lean-hardware-float rounds a positive rational to is FloatLib's rounding. -/
theorem rmag_eq_roundAt (h : fmt.isIEEE = true) {mode : IEEERoundingMode}
    {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm) {q : ℚ} (hq : 0 < q) :
    ((IEEEFloat.Grid.rmag (hardwareFormat fmt) rm false q : ℚ) : ℝ) =
      Model.roundAt fmt (q : ℝ) mode := by
  have hy : 0 ≤ q / (2 : ℚ) ^ IEEEFloat.Grid.cellQ (hardwareFormat fmt) q := by positivity
  have hint := roundToInt_eq_roundingFunction hm hy
  have hcast : (((2 : ℚ) ^ IEEEFloat.Grid.cellQ (hardwareFormat fmt) q : ℚ) : ℝ) =
      (2 : ℝ) ^ IEEEFloat.Grid.cellQ (hardwareFormat fmt) q := by simp
  have hround := roundAt_eq_of_binade h mode (log2_bounds hq).1 (log2_bounds hq).2
  change _ = ((Flocq.roundingFunction mode
    ((q : ℝ) / (2 : ℝ) ^ IEEEFloat.Grid.cellQ (hardwareFormat fmt) q) : ℤ) : ℝ) *
      (2 : ℝ) ^ IEEEFloat.Grid.cellQ (hardwareFormat fmt) q at hround
  rw [hround, ← hcast, ← Rat.cast_div, ← hint, Int.cast_natCast]
  unfold IEEEFloat.Grid.rmag
  exact (Rat.cast_mul _ _).trans (congrArg (· * _) (Rat.cast_natCast _))

/-- **The shared rounding lemma.** For a nonzero rational, the signed magnitude to which
lean-hardware-float rounds is FloatLib's rounding, before either library looks at overflow. -/
theorem signRat_mul_rmag_eq_roundAt (h : fmt.isIEEE = true) {mode : IEEERoundingMode}
    {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm) {q : ℚ} (hq : q ≠ 0) :
    ((IEEEFloat.Value.signRat (decide (q < 0)) *
        IEEEFloat.Grid.rmag (hardwareFormat fmt) rm (decide (q < 0)) q.abs : ℚ) : ℝ) =
      Model.roundAt fmt (q : ℝ) mode := by
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · obtain ⟨rm', hm', hr⟩ := roundToInt_true hm
    have habs : q.abs = -q := ite_eq_right (not_le.mpr hneg)
    have hrmag : IEEEFloat.Grid.rmag (hardwareFormat fmt) rm true (-q) =
        IEEEFloat.Grid.rmag (hardwareFormat fmt) rm' false (-q) := by
      unfold IEEEFloat.Grid.rmag; rw [hr]
    have hround := rmag_eq_roundAt h hm' (neg_pos.mpr hneg)
    have hflip := Model.roundAt_neg fmt (-(q : ℝ)) mode
    rw [neg_neg] at hflip
    rw [decide_eq_true hneg, habs, hrmag, hflip, ← Rat.cast_neg, ← hround]
    simp [IEEEFloat.Value.signRat]
  · have habs : q.abs = q := ite_eq_left hpos.le
    rw [decide_eq_false (not_lt.mpr hpos.le), habs, ← rmag_eq_roundAt h hm hpos]
    simp [IEEEFloat.Value.signRat]

end FloatLib.HardwareFloat
