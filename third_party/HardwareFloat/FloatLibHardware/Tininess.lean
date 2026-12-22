/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLibHardware.Rounding
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Comparison.Underflow

/-!
# Both libraries find the same results tiny

lean-hardware-float rounds a magnitude to the precision of the format with an unbounded exponent
range and compares it with the least normal number. FloatLib compares the exact magnitude with a
boundary (`TinyAfterRounding`). `unboundedRounding_lt_iff` says that the two tests agree on every
positive real, and `isTiny_iff_tinyAfterRounding` is the case of a rational.
-/

@[expose] public section

namespace FloatLib.HardwareFloat

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model
open FloatLib.Floats.Formats

variable {fmt : FloatFormat}

/-- Rounding a nonnegative number below an even `N` stays below `N` exactly up to the boundary of
the mode. -/
theorem roundingFunction_lt_iff (mode : IEEERoundingMode) {y : ℝ} {N : ℕ} (hy : 0 ≤ y)
    (hyN : y < N) (hN : N % 2 = 0) :
    Flocq.roundingFunction mode y < (N : ℤ) ↔
      match mode.magnitudeRounding false with
      | .down => True
      | .up => y ≤ N - 1
      | .nearestEven | .nearestAway => y < N - 1 / 2 := by
  have hle : ((⌊y⌋ : ℤ) : ℝ) ≤ y := Int.floor_le y
  have hlt : y < ((⌊y⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one y
  have h0 : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy
  have hy' : ¬ y < 0 := not_lt.mpr hy
  have hnN : ⌊y⌋ < (N : ℤ) := by exact_mod_cast hle.trans_lt hyN
  have hceil : ⌈y⌉ < (N : ℤ) ↔ y ≤ N - 1 := by
    rw [← Int.le_sub_one_iff, Int.ceil_le]; push_cast; rfl
  have hnearest (choose : ℤ → Bool) (hodd : ⌊y⌋ + 1 = N → choose ⌊y⌋ = true) :
      Flocq.nearestChoice choose y < (N : ℤ) ↔ y < N - 1 / 2 := by
    have hfract : Int.fract y = y - ((⌊y⌋ : ℤ) : ℝ) := rfl
    rcases lt_or_ge (⌊y⌋ + 1) (N : ℤ) with hbelow | habove
    · have hreal : ((⌊y⌋ : ℤ) : ℝ) + 2 ≤ N := by
        exact_mod_cast (by omega : ⌊y⌋ + 2 ≤ (N : ℤ))
      refine iff_of_true ?_ (by linarith)
      simp only [Flocq.nearestChoice]
      split_ifs <;> omega
    · have hlast : ⌊y⌋ + 1 = N := by omega
      have hreal : ((⌊y⌋ : ℤ) : ℝ) + 1 = N := by exact_mod_cast hlast
      simp only [Flocq.nearestChoice, hodd hlast, ite_true, hfract]
      split_ifs with h1 h2
      · exact iff_of_true hnN (by linarith)
      · exact iff_of_false (by omega) (by linarith)
      · exact iff_of_false (by omega) (by linarith)
  cases mode <;>
    simp only [Flocq.roundingFunction, IEEERoundingMode.magnitudeRounding, Flocq.truncRound,
      Flocq.ceilRound, Flocq.floorRound, Flocq.awayRound, hy', ite_false, Bool.false_eq_true,
      iff_true]
  · rw [← Flocq.nearestChoice_even_eq]
    refine hnearest _ fun hlast => ?_
    simp only [Flocq.nearestEvenChoice, decide_eq_true_eq, Int.not_even_iff]
    omega
  · exact hnearest _ fun _ => decide_eq_true h0
  · exact hnN
  · exact hceil
  · exact hnN
  · exact hceil

/-- The least normal number of FloatLib is `2 ^ emin`. -/
theorem toReal_minNormalDyadic_eq (h : fmt.isIEEE = true) :
    (minNormalDyadic fmt).toReal = (2 : ℝ) ^ (hardwareFormat fmt).emin := by
  have hmin := minQuantumExp_hardwareFormat h
  rw [fracBits_hardwareFormat] at hmin
  rw [show (hardwareFormat fmt).emin = (fmt.fracWidth : ℤ) + fmt.minSubnormalExponent by omega,
    zpow_add₀ (by norm_num), zpow_natCast]
  simp [minNormalDyadic, Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand,
    pow2_eq_two_pow]

/-- FloatLib's tininess boundaries, as multiples of half the least subnormal number. -/
theorem tinyAfterRounding_iff (rule : Numerics.MagnitudeRounding) (a : ℝ) :
    AlgebraicRounding.TinyAfterRounding fmt rule a ↔
      match rule with
      | .down => a < ((2 * 2 ^ fmt.fracWidth : ℕ) : ℝ) * 2 ^ (fmt.minSubnormalExponent - 1)
      | .up => a ≤ (((2 * 2 ^ fmt.fracWidth : ℕ) : ℝ) - 1) * 2 ^ (fmt.minSubnormalExponent - 1)
      | .nearestEven | .nearestAway =>
          a < (((2 * 2 ^ fmt.fracWidth : ℕ) : ℝ) - 1 / 2) * 2 ^ (fmt.minSubnormalExponent - 1) := by
  have hM : 1 ≤ 2 ^ fmt.fracWidth := Nat.one_le_two_pow
  have hs : (2 : ℝ) ^ fmt.minSubnormalExponent =
      2 * (2 : ℝ) ^ (fmt.minSubnormalExponent - 1) := by
    rw [zpow_sub_one₀ (by norm_num)]; ring
  have hs2 : (2 : ℝ) ^ (fmt.minSubnormalExponent - 1) =
      2 * (2 : ℝ) ^ (fmt.minSubnormalExponent - 2) := by
    rw [show fmt.minSubnormalExponent - 1 = fmt.minSubnormalExponent - 2 + 1 by ring,
      zpow_add_one₀ (by norm_num), mul_comm]
  have hnormal : (minNormalDyadic fmt).toReal =
      ((2 * 2 ^ fmt.fracWidth : ℕ) : ℝ) * 2 ^ (fmt.minSubnormalExponent - 1) := by
    simp [minNormalDyadic, Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand,
      pow2_eq_two_pow, hs]
    ring
  have hpred : (underflowPredecessor fmt).toReal =
      (((2 * 2 ^ fmt.fracWidth : ℕ) : ℝ) - 1) * 2 ^ (fmt.minSubnormalExponent - 1) := by
    simp only [underflowPredecessor, Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand,
      pow2_eq_two_pow, Bool.false_eq_true, ite_false, Int.ofNat_eq_natCast, Int.cast_natCast]
    push_cast [Nat.cast_sub (show 1 ≤ 2 * 2 ^ fmt.fracWidth by omega)]
    rfl
  have hmid : (underflowMidpoint fmt).toReal =
      (((2 * 2 ^ fmt.fracWidth : ℕ) : ℝ) - 1 / 2) * 2 ^ (fmt.minSubnormalExponent - 1) := by
    simp only [underflowMidpoint, Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand,
      pow2_eq_two_pow, Bool.false_eq_true, ite_false, Int.ofNat_eq_natCast, Int.cast_natCast]
    push_cast [Nat.cast_sub (show 1 ≤ 4 * 2 ^ fmt.fracWidth by omega), hs2]
    ring
  cases rule <;>
    simp only [AlgebraicRounding.TinyAfterRounding, hnormal, hpred, hmid]

/-- **Tininess after rounding**, for a magnitude `a` in the binade of exponent `E`: rounding `a` to
the precision of the format with an unbounded exponent range gives a number below the least normal
one exactly when `a` is below FloatLib's boundary. -/
theorem unboundedRounding_lt_iff (h : fmt.isIEEE = true) (mode : IEEERoundingMode) {a : ℝ} {E : ℤ}
    (hlo : (2 : ℝ) ^ E ≤ a) (hhi : a < (2 : ℝ) ^ (E + 1)) :
    ((Flocq.roundingFunction mode (a / (2 : ℝ) ^ (E - (fmt.fracWidth : ℤ))) : ℤ) : ℝ) *
        (2 : ℝ) ^ (E - (fmt.fracWidth : ℤ)) < (2 : ℝ) ^ (hardwareFormat fmt).emin ↔
      AlgebraicRounding.TinyAfterRounding fmt (mode.magnitudeRounding false) a := by
  have hmin := minQuantumExp_hardwareFormat h
  rw [fracBits_hardwareFormat] at hmin
  have hemin : (hardwareFormat fmt).emin = (fmt.fracWidth : ℤ) + fmt.minSubnormalExponent := by
    omega
  have ha : 0 < a := (zpow_pos (by norm_num) _).trans_le hlo
  rw [tinyAfterRounding_iff, hemin]
  generalize fmt.minSubnormalExponent = s at *
  have hw : (0 : ℝ) < (2 : ℝ) ^ (E - (fmt.fracWidth : ℤ)) := zpow_pos (by norm_num) _
  have hu : (0 : ℝ) < (2 : ℝ) ^ (s - 1) := zpow_pos (by norm_num) _
  have hE : (2 : ℝ) ^ E = ((2 ^ fmt.fracWidth : ℕ) : ℝ) * (2 : ℝ) ^ (E - (fmt.fracWidth : ℤ)) := by
    rw [Nat.cast_pow, ← zpow_natCast, Nat.cast_ofNat, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have hE1 : (2 : ℝ) ^ (E + 1) = 2 * (2 : ℝ) ^ E := by rw [zpow_add_one₀ (by norm_num)]; ring
  have hs : (2 : ℝ) ^ ((fmt.fracWidth : ℤ) + s) =
      ((2 * 2 ^ fmt.fracWidth : ℕ) : ℝ) * (2 : ℝ) ^ (s - 1) := by
    rw [zpow_add₀ (by norm_num), zpow_natCast, zpow_sub_one₀ (by norm_num)]; push_cast; ring
  have hM : (1 : ℝ) ≤ ((2 ^ fmt.fracWidth : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hy1 : ((2 ^ fmt.fracWidth : ℕ) : ℝ) ≤ a / (2 : ℝ) ^ (E - (fmt.fracWidth : ℤ)) := by
    rw [le_div_iff₀ hw, ← hE]; exact hlo
  have hy2 : a / (2 : ℝ) ^ (E - (fmt.fracWidth : ℤ)) < ((2 * 2 ^ fmt.fracWidth : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hw]
    calc a < 2 * (2 : ℝ) ^ E := hE1 ▸ hhi
      _ = _ := by rw [hE]; push_cast; ring
  have hy0 : 0 ≤ a / (2 : ℝ) ^ (E - (fmt.fracWidth : ℤ)) := (div_pos ha hw).le
  have hlt := roundingFunction_lt_iff mode hy0 hy2 (Nat.mul_mod_right 2 _)
  have hid (n : ℕ) : Flocq.roundingFunction mode (n : ℝ) = (n : ℤ) := by
    exact_mod_cast Flocq.ValidRnd.id (rnd := Flocq.roundingFunction mode) (n : ℤ)
  have hmu1 := (hid _).symm.le.trans
    (Flocq.ValidRnd.monotone (rnd := Flocq.roundingFunction mode) _ _ hy1)
  have hmu2 := (Flocq.ValidRnd.monotone (rnd := Flocq.roundingFunction mode) _ _ hy2.le).trans
    (hid _).le
  generalize Flocq.roundingFunction mode (a / (2 : ℝ) ^ (E - (fmt.fracWidth : ℤ))) = mu at *
  have hmu1' : ((2 ^ fmt.fracWidth : ℕ) : ℝ) ≤ mu := by exact_mod_cast hmu1
  have hmu2' : (mu : ℝ) ≤ ((2 * 2 ^ fmt.fracWidth : ℕ) : ℝ) := by exact_mod_cast hmu2
  rcases lt_trichotomy E ((fmt.fracWidth : ℤ) + s - 1) with hsmall | heq | hlarge
  · have hle : (2 : ℝ) ^ (E + 1) ≤ ((2 ^ fmt.fracWidth : ℕ) : ℝ) * (2 : ℝ) ^ (s - 1) := by
      rw [Nat.cast_pow, ← zpow_natCast, Nat.cast_ofNat, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hN : ((2 * 2 ^ fmt.fracWidth : ℕ) : ℝ) =
        2 * ((2 ^ fmt.fracWidth : ℕ) : ℝ) := by push_cast; rfl
    have hleft : (mu : ℝ) * (2 : ℝ) ^ (E - (fmt.fracWidth : ℤ)) ≤
        ((2 ^ fmt.fracWidth : ℕ) : ℝ) * (2 : ℝ) ^ (s - 1) := by
      refine (mul_le_mul_of_nonneg_right hmu2' hw.le).trans ?_
      rw [hN, mul_assoc, ← hE, ← hE1]; exact hle
    have hMu : (2 : ℝ) ^ (s - 1) ≤ ((2 ^ fmt.fracWidth : ℕ) : ℝ) * (2 : ℝ) ^ (s - 1) :=
      le_mul_of_one_le_left hu.le hM
    have _ha' := hhi.trans_le hle
    rw [hs, hN]
    refine iff_of_true (by nlinarith) ?_
    cases mode.magnitudeRounding false <;> dsimp only <;> nlinarith
  · have hQ : E - (fmt.fracWidth : ℤ) = s - 1 := by omega
    rw [hQ] at hlt ⊢
    rw [hs, mul_lt_mul_iff_left₀ hu, ← Int.cast_natCast, Int.cast_lt, hlt]
    cases mode.magnitudeRounding false <;> dsimp only
    · exact iff_of_true trivial (by rw [hQ, div_lt_iff₀ hu] at hy2; exact hy2)
    all_goals first | rw [div_le_iff₀ hu]; rfl | rw [div_lt_iff₀ hu]; rfl
  · have hle : (2 : ℝ) ^ ((fmt.fracWidth : ℤ) + s) ≤ (2 : ℝ) ^ E :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hleft : (2 : ℝ) ^ E ≤ (mu : ℝ) * (2 : ℝ) ^ (E - (fmt.fracWidth : ℤ)) := by
      rw [hE]; exact mul_le_mul_of_nonneg_right hmu1' hw.le
    refine iff_of_false (not_lt.mpr (hle.trans hleft)) ?_
    rw [hs] at hle
    cases mode.magnitudeRounding false <;> dsimp only <;> nlinarith

/-- **Tininess after rounding agrees** for every nonzero rational. -/
theorem isTiny_iff_tinyAfterRounding (h : fmt.isIEEE = true) {mode : IEEERoundingMode}
    {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm) {q : ℚ} (hq : q ≠ 0) :
    IEEEFloat.isTiny (hardwareFormat fmt) rm q = true ↔
      AlgebraicRounding.TinyAfterRounding fmt (mode.magnitudeRounding (decide (q < 0)))
        |(q : ℝ)| := by
  have habs : (if decide (q < 0) = true then -q else q) = |q| := by
    by_cases hneg : q < 0
    · simp [hneg, abs_of_neg hneg]
    · simp [hneg, abs_of_nonneg (not_lt.mp hneg)]
  have ha : 0 < |q| := abs_pos.mpr hq
  unfold IEEEFloat.isTiny
  dsimp only
  rw [habs, ← Rat.cast_abs, decide_eq_true_iff, fracBits_hardwareFormat]
  obtain ⟨mode', rm', hm', hround, hrule⟩ : ∃ mode' rm', hardwareMode? mode' = some rm' ∧
      (∀ y, IEEEFloat.roundToInt rm (decide (q < 0)) y = IEEEFloat.roundToInt rm' false y) ∧
      mode.magnitudeRounding (decide (q < 0)) = mode'.magnitudeRounding false := by
    cases decide (q < 0)
    · exact ⟨mode, rm, hm, fun _ => rfl, rfl⟩
    · obtain ⟨rm', hm', hr⟩ := roundToInt_true hm
      exact ⟨mode.negate, rm', hm', hr, by cases mode <;> rfl⟩
  rw [hround, hrule]
  have hcast (k : ℤ) : (((2 : ℚ) ^ k : ℚ) : ℝ) = (2 : ℝ) ^ k := by simp
  obtain ⟨hlo, hhi⟩ := log2_bounds ha
  rw [← unboundedRounding_lt_iff h mode' hlo hhi, ← hcast, ← hcast, ← Rat.cast_div,
    ← roundToInt_eq_roundingFunction hm' (div_nonneg ha.le (zpow_nonneg (by norm_num) _)),
    ← Rat.cast_lt (K := ℝ)]
  refine iff_of_eq (congrArg (· < _) ((Rat.cast_mul _ _).trans (congrArg (· * _) ?_)))
  exact (Rat.cast_natCast _).trans (Int.cast_natCast _).symm

end FloatLib.HardwareFloat
