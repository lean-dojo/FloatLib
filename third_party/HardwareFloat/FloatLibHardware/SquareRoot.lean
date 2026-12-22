/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLibHardware.Special

import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.DirectedRange
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.DyadicOrder
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Constants
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SqrtSemantics
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.SquareRoot
import FloatLib.Floats.Formats.BinaryInterchange.KernelPath.Reference
import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Policy.Grid
import FloatLib.Floats.Formats.BinaryInterchange.Status.Proof
import IEEEFloat.Theory.SqrtNoTie

/-!
# Square root

Square root agrees on every word. Both libraries round the real square root of a positive finite
operand once: lean-hardware-float chooses between two candidates by comparing squares
(`sqrtPosWith_delivers`), FloatLib rounds an integer root or the end of an enclosure
(`delivers_sqrt`). Neither ever meets a tie, and the root is always in range.
-/

@[expose] public section

namespace FloatLib.HardwareFloat

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model
open FloatLib.Floats.Formats

variable {fmt : FloatFormat}

/-! ## The candidates of lean-hardware-float -/

/-- Comparing a rational with the square of a multiple of `2 ^ Q` compares the scaled roots. -/
theorem sqrt_compare {x : ℚ} (hx : 0 < x) (Q : ℤ) {c : ℚ} (hc : 0 ≤ c) :
    (x < c * 2 ^ Q * (c * 2 ^ Q) ↔ √(x : ℝ) / (2 : ℝ) ^ Q < c) ∧
      (c * 2 ^ Q * (c * 2 ^ Q) = x ↔ √(x : ℝ) / (2 : ℝ) ^ Q = c) := by
  have hw : (0 : ℝ) < (2 : ℝ) ^ Q := zpow_pos (by norm_num) _
  have hsquare : √(x : ℝ) * √(x : ℝ) = x := Real.mul_self_sqrt (by exact_mod_cast hx.le)
  have hc' : 0 ≤ (c : ℝ) * (2 : ℝ) ^ Q := mul_nonneg (by exact_mod_cast hc) hw.le
  have hcast : ((c * 2 ^ Q * (c * 2 ^ Q) : ℚ) : ℝ) = (c : ℝ) * 2 ^ Q * ((c : ℝ) * 2 ^ Q) := by
    push_cast; rfl
  constructor
  · have hiff := mul_self_lt_mul_self_iff (Real.sqrt_nonneg (x : ℝ)) hc'
    rw [hsquare] at hiff
    rw [← Rat.cast_lt (K := ℝ), hcast, div_lt_iff₀ hw]
    exact hiff.symm
  · have hiff := mul_self_inj hc' (Real.sqrt_nonneg (x : ℝ))
    rw [hsquare] at hiff
    rw [← Rat.cast_inj (α := ℝ), hcast, div_eq_iff hw.ne']
    exact hiff.trans eq_comm

/-- The lower candidate is the floor of the scaled root. -/
theorem floor_sqrt_div {x : ℚ} (hx : 0 < x) (Q : ℤ) :
    ⌊√(x : ℝ) / (2 : ℝ) ^ Q⌋ = (Nat.sqrt (x / (2 : ℚ) ^ (2 * Q)).floor.toNat : ℤ) := by
  have hpow : (2 : ℚ) ^ (2 * Q) = 2 ^ Q * 2 ^ Q := by
    rw [← zpow_add₀ (by norm_num), two_mul]
  have hw : (0 : ℚ) < (2 : ℚ) ^ Q := zpow_pos (by norm_num) _
  have hnonneg : 0 ≤ x / (2 : ℚ) ^ (2 * Q) := by positivity
  have hfloor : (((x / (2 : ℚ) ^ (2 * Q)).floor.toNat : ℕ) : ℚ) =
      ((⌊x / (2 : ℚ) ^ (2 * Q)⌋ : ℤ) : ℚ) := by
    exact_mod_cast congrArg (Int.cast (R := ℚ)) (Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnonneg))
  have hle : (((x / (2 : ℚ) ^ (2 * Q)).floor.toNat : ℕ) : ℚ) ≤ x / (2 : ℚ) ^ (2 * Q) :=
    hfloor ▸ Int.floor_le _
  have hlt : x / (2 : ℚ) ^ (2 * Q) < (((x / (2 : ℚ) ^ (2 * Q)).floor.toNat : ℕ) : ℚ) + 1 :=
    hfloor ▸ Int.lt_floor_add_one _
  generalize (x / (2 : ℚ) ^ (2 * Q)).floor.toNat = t at hle hlt
  have h1 : ((Nat.sqrt t * Nat.sqrt t : ℕ) : ℚ) ≤ t := Nat.cast_le.mpr (Nat.sqrt_le t)
  have h2 : (t : ℚ) + 1 ≤ (((Nat.sqrt t + 1) * (Nat.sqrt t + 1) : ℕ) : ℚ) := by
    exact_mod_cast Nat.lt_succ_sqrt t
  rw [hpow] at hle hlt
  rw [div_lt_iff₀ (mul_pos hw hw)] at hlt
  rw [le_div_iff₀ (mul_pos hw hw)] at hle
  push_cast at h1 h2
  rw [Int.floor_eq_iff]
  have hbelow := (sqrt_compare hx Q (c := (Nat.sqrt t : ℚ)) (Nat.cast_nonneg _)).1
  have habove := (sqrt_compare hx Q (c := (Nat.sqrt t : ℚ) + 1) (by positivity)).1
  push_cast at hbelow habove ⊢
  refine ⟨not_lt.mp (mt hbelow.mpr (not_lt.mpr ?_)), habove.mp ?_⟩
  · nlinarith [mul_pos hw hw]
  · nlinarith [mul_pos hw hw]

/-- When `x` is not the square of the midpoint of the candidates, the scaled root is not a tie. -/
theorem fract_sqrt_ne_half {x : ℚ} (hx : 0 < x) (Q : ℤ)
    (hmid : x ≠ ((IEEEFloat.Spec.sqrtCandidates x Q).1 + (IEEEFloat.Spec.sqrtCandidates x Q).2.1) /
      2 * (((IEEEFloat.Spec.sqrtCandidates x Q).1 +
        (IEEEFloat.Spec.sqrtCandidates x Q).2.1) / 2)) :
    Int.fract (√(x : ℝ) / (2 : ℝ) ^ Q) ≠ 1 / 2 := by
  intro hhalf
  apply hmid
  unfold IEEEFloat.Spec.sqrtCandidates
  dsimp only
  have hfloor := floor_sqrt_div hx Q
  generalize Nat.sqrt (x / (2 : ℚ) ^ (2 * Q)).floor.toNat = m at hfloor ⊢
  have heq := (sqrt_compare hx Q (c := (m : ℚ) + 1 / 2) (by positivity)).2.mpr (by
    rw [Int.fract, hfloor] at hhalf
    push_cast at hhalf ⊢
    linarith)
  rw [← heq]
  ring

/-- **The candidate that lean-hardware-float chooses is the rounding of the root** at the quantum
`2 ^ Q`, and its exactness test says whether that is the root. -/
theorem sqrtChoose_eq {mode : IEEERoundingMode} {rm : IEEEFloat.RoundingMode}
    (hm : hardwareMode? mode = some rm) {x : ℚ} (hx : 0 < x) (Q : ℤ)
    (hhalf : Int.fract (√(x : ℝ) / (2 : ℝ) ^ Q) ≠ 1 / 2) :
    (((IEEEFloat.Spec.sqrtChoose rm x Q).1 : ℚ) : ℝ) =
        ((Flocq.roundingFunction mode (√(x : ℝ) / (2 : ℝ) ^ Q) : ℤ) : ℝ) * (2 : ℝ) ^ Q ∧
      ((IEEEFloat.Spec.sqrtChoose rm x Q).2 = true ↔
        ((Flocq.roundingFunction mode (√(x : ℝ) / (2 : ℝ) ^ Q) : ℤ) : ℝ) * (2 : ℝ) ^ Q =
          √(x : ℝ)) := by
  have hw : (0 : ℝ) < (2 : ℝ) ^ Q := zpow_pos (by norm_num) _
  have hfloor := floor_sqrt_div hx Q
  unfold IEEEFloat.Spec.sqrtChoose IEEEFloat.Spec.sqrtCandidates
  dsimp only
  generalize Nat.sqrt (x / (2 : ℚ) ^ (2 * Q)).floor.toNat = m at hfloor ⊢
  have hexact := (sqrt_compare hx Q (c := (m : ℚ)) (Nat.cast_nonneg _)).2
  have hbelow := (sqrt_compare hx Q (c := (m : ℚ) + 1 / 2) (by positivity)).1
  have hmiddle : ((m : ℚ) * 2 ^ Q + ((m : ℚ) + 1) * 2 ^ Q) / 2 = ((m : ℚ) + 1 / 2) * 2 ^ Q := by
    ring
  have hz : √(x : ℝ) = √(x : ℝ) / (2 : ℝ) ^ Q * (2 : ℝ) ^ Q := (div_mul_cancel₀ _ hw.ne').symm
  have hz0 : 0 ≤ √(x : ℝ) / (2 : ℝ) ^ Q := div_nonneg (Real.sqrt_nonneg _) hw.le
  have hroot (k : ℤ) : (k : ℝ) * (2 : ℝ) ^ Q = √(x : ℝ) ↔
      (k : ℝ) = √(x : ℝ) / (2 : ℝ) ^ Q := (eq_div_iff hw.ne').symm
  rw [hmiddle, hroot]
  simp only [hexact, hbelow, decide_eq_true_eq]
  push_cast
  generalize √(x : ℝ) / (2 : ℝ) ^ Q = z at *
  have hle : (m : ℝ) ≤ z := by exact_mod_cast hfloor ▸ Int.floor_le z
  have hlt : z < (m : ℝ) + 1 := by exact_mod_cast hfloor ▸ Int.lt_floor_add_one z
  have hfract : Int.fract z = z - m := by rw [Int.fract, hfloor, Int.cast_natCast]
  by_cases hzm : z = m
  · have hid : Flocq.roundingFunction mode z = (m : ℤ) := by
      rw [hzm]; exact_mod_cast Flocq.ValidRnd.id (rnd := Flocq.roundingFunction mode) (m : ℤ)
    rw [hid]
    simp [hzm]
  have hceil : ⌈z⌉ = (m : ℤ) + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    exact ⟨by linarith [lt_of_le_of_ne hle (Ne.symm hzm)], hlt.le⟩
  have hnearest (choose : ℤ → Bool) :
      Flocq.nearestChoice choose z = if z < (m : ℝ) + 1 / 2 then (m : ℤ) else (m : ℤ) + 1 := by
    rw [hfract] at hhalf
    simp only [Flocq.nearestChoice, hfract, hfloor]
    split_ifs with h1 h2 h3 h4 h5 <;>
      first
        | rfl
        | exact absurd (by linarith) h2
        | exact absurd (by linarith) h1
        | exact absurd (le_antisymm (by linarith) (by linarith)) hhalf
  suffices hvalue : ∃ k : ℤ, Flocq.roundingFunction mode z = k ∧ (k = m ∨ k = m + 1) ∧
      ((match (generalizing := false) rm with
        | .nearestEven | .nearestAway =>
            if z < (m : ℝ) + 1 / 2 then (m : ℚ) * 2 ^ Q else ((m : ℚ) + 1) * 2 ^ Q
        | .towardZero | .down => (m : ℚ) * 2 ^ Q
        | .up => ((m : ℚ) + 1) * 2 ^ Q
        | .odd => if m % 2 = 1 then (m : ℚ) * 2 ^ Q else ((m : ℚ) + 1) * 2 ^ Q : ℚ) : ℝ) =
          (k : ℝ) * (2 : ℝ) ^ Q by
    obtain ⟨k, hk, hcases, hreal⟩ := hvalue
    rw [hk]
    simp only [hzm, ite_false, false_iff]
    refine ⟨hreal, ?_⟩
    rcases hcases with rfl | rfl
    · push_cast; exact Ne.symm hzm
    · push_cast; exact hlt.ne'
  have hy' : ¬ z < 0 := not_lt.mpr hz0
  cases mode <;> simp only [hardwareMode?, Option.some.injEq, reduceCtorEq] at hm <;> subst hm <;>
    simp only [Flocq.roundingFunction, Flocq.truncRound, Flocq.ceilRound, Flocq.floorRound, hy',
      ite_false, hfloor, hceil, hnearest, ← Flocq.nearestChoice_even_eq]
  · split_ifs
    · exact ⟨m, rfl, Or.inl rfl, by push_cast; rfl⟩
    · exact ⟨m + 1, rfl, Or.inr rfl, by push_cast; rfl⟩
  · split_ifs
    · exact ⟨m, rfl, Or.inl rfl, by push_cast; rfl⟩
    · exact ⟨m + 1, rfl, Or.inr rfl, by push_cast; rfl⟩
  · exact ⟨m, rfl, Or.inl rfl, by push_cast; rfl⟩
  · exact ⟨m + 1, rfl, Or.inr rfl, by push_cast; rfl⟩
  · exact ⟨m, rfl, Or.inl rfl, by push_cast; rfl⟩

/-- The root of a positive rational lies in the binade that lean-hardware-float computes. -/
theorem sqrt_binade {x : ℚ} (hx : 0 < x) :
    (2 : ℝ) ^ Int.fdiv (IEEEFloat.Rat'.log2 x) 2 ≤ √(x : ℝ) ∧
      √(x : ℝ) < (2 : ℝ) ^ (Int.fdiv (IEEEFloat.Rat'.log2 x) 2 + 1) := by
  obtain ⟨hlo, hhi⟩ := IEEEFloat.Spec.sqrtNoTie_E_bounds hx
  generalize Int.fdiv (IEEEFloat.Rat'.log2 x) 2 = E at hlo hhi
  have hsquare (k : ℤ) : (((2 : ℚ) ^ (2 * k) : ℚ) : ℝ) = ((2 : ℝ) ^ k) ^ 2 := by
    push_cast; rw [mul_comm, zpow_mul, zpow_ofNat]
  have hpos (k : ℤ) : (0 : ℝ) ≤ (2 : ℝ) ^ k := zpow_nonneg (by norm_num) _
  constructor
  · rw [Real.le_sqrt (hpos _), ← hsquare]
    · exact Rat.cast_le.mpr hlo
    · exact_mod_cast hx.le
  · rw [Real.sqrt_lt' (zpow_pos (by norm_num) _), ← hsquare, mul_add]
    exact Rat.cast_lt.mpr hhi

/-! ## The root of a positive finite value -/

/-- The real root of a positive finite value lies between the least and the greatest positive
values of the format. -/
theorem sqrt_range (h : fmt.isIEEE = true) {x : Model fmt}
    (hx : isFinite x = true) (hpos : 0 < toReal x) :
    bpow fmt.minSubnormalExponent ≤ √(toReal x) ∧ √(toReal x) ≤ toReal (posMaxFinite fmt) := by
  have hone : (1 : ℝ) ≤ toReal (posMaxFinite fmt) := by
    simpa using abs_toReal_le_posMaxFinite_of_isFinite _ (isFinite_posOne fmt)
  have hmax := (le_abs_self _).trans (abs_toReal_le_posMaxFinite_of_isFinite x hx)
  have hmin : bpow fmt.minSubnormalExponent ≤ toReal x := by
    obtain ⟨d, hd⟩ := exists_toDyadic?_of_isFinite hx
    have hreal : toReal x = d.toReal := by simp [toReal_eq, hd]
    have hsign : d.negative = false := by
      rw [sign_eq_signBit_of_toDyadic?_some hd]; exact signBit_eq_false_of_toReal_pos hx hpos
    have hzero : d.significand ≠ 0 := fun h0 =>
      hpos.ne' (hreal.trans ((Dyadic.toReal_eq_zero_iff d).mpr h0))
    rw [hreal, toReal_dyadic_eq, hsign]
    refine ((Flocq.bpow_le_bpow_iff Numerics.binaryRadix _ _).mpr
      (minSubnormalExponent_le_toDyadic? x hd)).trans ?_
    exact le_mul_of_one_le_left (Flocq.bpow.pos _ _).le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hzero)
  have hle : bpow fmt.minSubnormalExponent ≤ 1 := by
    have he := minQuantumExp_hardwareFormat h
    have hb : 1 ≤ (hardwareFormat fmt).bias := by
      rw [bias_hardwareFormat]; exact FloatFormat.bias_pos fmt
    rw [bpow, Flocq.bpow_binaryRadix, ← he]
    refine zpow_le_one_of_nonpos₀ (by norm_num) ?_
    unfold IEEEFloat.Format.emin
    omega
  have hbpos : 0 < bpow fmt.minSubnormalExponent := Flocq.bpow.pos _ _
  constructor
  · refine Real.le_sqrt_of_sq_le ((?_ : _ ≤ bpow fmt.minSubnormalExponent).trans hmin)
    nlinarith
  · refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith

/-- The rounded root of a positive finite value is positive and in range, in every mode. -/
theorem roundAt_sqrt_range (h : fmt.isIEEE = true) {x : Model fmt}
    (hx : isFinite x = true) (hpos : 0 < toReal x) (mode : IEEERoundingMode) :
    0 < roundAt fmt √(toReal x) mode ∧
      ¬ toReal (posMaxFinite fmt) < |roundAt fmt √(toReal x) mode| := by
  obtain ⟨hlo, hhi⟩ := sqrt_range h hx hpos
  constructor
  · have hgrid := toReal_genericFormat_of_isFinite _ (isFinite_posMinSubnormal fmt)
    rw [toReal_posMinSubnormal] at hgrid
    have hmono := roundAt_mono fmt hlo mode
    rw [roundAt_of_genericFormat fmt hgrid mode] at hmono
    exact (Flocq.bpow.pos _ _).trans_le hmono
  · exact not_lt.mpr (abs_roundAt_le_posMaxFinite
      (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)]) mode)

/-- The root of a positive finite value is no tie, neither on the grid of the format nor at its
precision with an unbounded exponent range. -/
theorem fract_sqrt_ne_half_of_isFinite (h : fmt.isIEEE = true) {x : Model fmt}
    (hx : isFinite x = true) (hpos : 0 < toReal x) {q : ℚ} (hq : (q : ℝ) = toReal x)
    (hrat : q = (IEEEFloat.decode (toHardware x)).rat) {Q : ℤ}
    (hQ : Q = (hardwareFormat fmt).quantumExp (Int.fdiv (IEEEFloat.Rat'.log2 q) 2) ∨
      Q = Int.fdiv (IEEEFloat.Rat'.log2 q) 2 - (hardwareFormat fmt).fracBits) :
    Int.fract (√(q : ℝ) / (2 : ℝ) ^ Q) ≠ 1 / 2 := by
  have hq0 : 0 < q := by exact_mod_cast hq ▸ hpos
  have hzero : isZero x = false := Bool.eq_false_iff.mpr fun hz =>
    hpos.ne' (toReal_eq_zero_of_isZero x hz)
  refine fract_sqrt_ne_half hq0 Q ?_
  rw [hrat] at hQ ⊢
  exact IEEEFloat.Spec.sqrtNoTie (toHardware x) ((isFinite_toHardware h x).trans hx)
    ((sign_toHardware x).trans (signBit_eq_false_of_toReal_pos hx hpos))
    ((isZero_toHardware h x).trans hzero) Q hQ

/-- **lean-hardware-float rounds the root of a positive finite value once**, under either tininess
rule. -/
theorem sqrtPosWith_delivers (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth)
    (t : IEEEFloat.Tininess) {mode : IEEERoundingMode} {rm : IEEEFloat.RoundingMode}
    (hm : hardwareMode? mode = some rm) {x : Model fmt} (hx : isFinite x = true)
    (hpos : 0 < toReal x) {q : ℚ} (hq : (q : ℝ) = toReal x)
    (hrat : q = (IEEEFloat.decode (toHardware x)).rat) :
    HardwareDelivers t mode √(toReal x)
      (IEEEFloat.Spec.sqrtPosWith t (hardwareFormat fmt) rm q) := by
  have hq0 : 0 < q := by exact_mod_cast hq ▸ hpos
  obtain ⟨hrpos, hrange⟩ := roundAt_sqrt_range h hx hpos mode
  obtain ⟨hlo, hhi⟩ := sqrt_binade hq0
  have hround := roundAt_eq_of_binade h mode hlo hhi
  obtain ⟨hvalue, hexact⟩ := sqrtChoose_eq hm hq0 _
    (fract_sqrt_ne_half_of_isFinite h hx hpos hq hrat (Or.inl rfl))
  have hunbounded := (sqrtChoose_eq hm hq0 _
    (fract_sqrt_ne_half_of_isFinite h hx hpos hq hrat (Or.inr rfl))).1
  have htiny := unboundedRounding_lt_iff h mode hlo hhi
  rw [← fracBits_hardwareFormat fmt, ← hunbounded] at htiny
  rw [← hround] at hvalue hexact
  rw [hq] at hvalue hexact htiny hlo hhi
  have hneg : decide (√(toReal x) < 0) = false :=
    decide_eq_false (not_lt.mpr (Real.sqrt_nonneg _))
  have hcast : (((2 : ℚ) ^ (hardwareFormat fmt).emin : ℚ) : ℝ) =
      (2 : ℝ) ^ (hardwareFormat fmt).emin := by simp
  have htest : IEEEFloat.Spec.sqrtTiny t (hardwareFormat fmt) rm q = true ↔
      AlgebraicRounding.TinyAfterRounding fmt ((underflowMode t mode).magnitudeRounding false)
        √(toReal x) := by
    cases t
    · simp only [IEEEFloat.Spec.sqrtTiny, underflowMode, IEEERoundingMode.magnitudeRounding,
        AlgebraicRounding.TinyAfterRounding, decide_eq_true_eq, toReal_minNormalDyadic_eq h]
      rw [Real.sqrt_lt' (zpow_pos (by norm_num) _), ← hq, ← hcast, ← Rat.cast_pow, Rat.cast_lt,
        mul_comm, zpow_mul, zpow_ofNat]
    · simp only [IEEEFloat.Spec.sqrtTiny, underflowMode, decide_eq_true_eq]
      rw [← htiny, ← hcast, Rat.cast_lt]
  have hresult : IEEEFloat.Spec.sqrtPosWith t (hardwareFormat fmt) rm q =
      ((IEEEFloat.roundBits (hardwareFormat fmt) rm (IEEEFloat.Spec.sqrtChoose rm q
          ((hardwareFormat fmt).quantumExp (Int.fdiv (IEEEFloat.Rat'.log2 q) 2))).1).1,
        { precision := !(IEEEFloat.Spec.sqrtChoose rm q
            ((hardwareFormat fmt).quantumExp (Int.fdiv (IEEEFloat.Rat'.log2 q) 2))).2,
          underflow := !(IEEEFloat.Spec.sqrtChoose rm q
            ((hardwareFormat fmt).quantumExp (Int.fdiv (IEEEFloat.Rat'.log2 q) 2))).2 &&
              IEEEFloat.Spec.sqrtTiny t (hardwareFormat fmt) rm q }) := by
    cases t <;> rfl
  rw [hresult]
  generalize IEEEFloat.Spec.sqrtChoose rm q
    ((hardwareFormat fmt).quantumExp (Int.fdiv (IEEEFloat.Rat'.log2 q) 2)) = r at hvalue hexact
  have hr0 : 0 < r.1 := by exact_mod_cast hvalue ▸ hrpos
  have hinexact : r.2 = false ↔ roundAt fmt √(toReal x) mode ≠ √(toReal x) := by
    rw [ne_eq, ← hexact, Bool.not_eq_true]
  refine ⟨fun v hv => ?_, rfl, rfl, ?_, ?_, ?_⟩
  · refine encode_round_eq_of_roundsTo h hfrac hm hr0.ne' ?_
    rw [decide_eq_false (not_lt.mpr hr0.le)]
    rw [hneg] at hv
    refine roundsTo_congr hv ?_ rfl
    rw [hvalue, roundAt_of_genericFormat fmt (genericFormat_roundAt fmt _ mode) mode]
  · simp [hrange]
  · simp [hrange, hinexact]
  · rw [hneg, abs_of_nonneg (Real.sqrt_nonneg _)]
    simp [hrange, hinexact, htest]

/-! ## The root of FloatLib -/

/-- The enclosure of a root ends on a grid at least as fine as that of the format: a grid value
below the root is at most the lower end, and one above it is at least the upper end. -/
theorem roundAt_sqrtDyadicBracket {d : Numerics.Dyadic} (hsign : d.negative = false)
    (hd : d.significand ≠ 0) :
    roundAt fmt (sqrtDyadicBracket fmt d).lower.toReal .down = roundAt fmt √d.toReal .down ∧
      roundAt fmt (sqrtDyadicBracket fmt d).upper.toReal .up = roundAt fmt √d.toReal .up ∧
      (sqrtDyadicBracket fmt d).lower.negative = false ∧
      (sqrtDyadicBracket fmt d).upper.negative = false ∧
      (sqrtDyadicBracket fmt d).lower.significand ≠ 0 ∧
      (sqrtDyadicBracket fmt d).upper.significand ≠ 0 := by
  have hsound := sqrtDyadicBracket_sound fmt d hsign
  -- Both ends have the exponent `k`, and `N` is the radicand scaled by `2 ^ (-2 * k)`.
  obtain ⟨N, k, hlower, hupper, hsource, hlarge⟩ : ∃ (N : ℕ) (k : ℤ),
      (sqrtDyadicBracket fmt d).lower = ⟨false, Nat.sqrt N, k⟩ ∧
      (sqrtDyadicBracket fmt d).upper =
        ⟨false, if N - Nat.sqrt N * Nat.sqrt N == 0 then Nat.sqrt N else Nat.sqrt N + 1, k⟩ ∧
      d.toReal = (N : ℝ) * (bpow k * bpow k) ∧ 2 ^ (2 * fmt.fracWidth) ≤ N := by
    refine ⟨_, _, rfl, rfl, ?_, ?_⟩
    · have hbpow (a b : ℤ) : bpow a * bpow b = bpow (a + b) := (Flocq.bpow.add_exp _ a b).symm
      have hnat (n : ℕ) : ((2 ^ n : ℕ) : ℝ) = bpow (n : ℤ) := by
        rw [bpow, Flocq.bpow_binaryRadix, zpow_natCast]; push_cast; rfl
      have htwo : (2 : ℝ) = bpow 1 := by simp [bpow, Flocq.bpow_binaryRadix]
      rw [toReal_dyadic_eq, hsign]
      simp only [Bool.false_eq_true, ite_false, Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.cast_mul,
        hnat, hbpow, mul_assoc, bne_iff_ne, ne_eq]
      split_ifs with heven
      · congr 2
        simp only [Int.ofNat_eq_natCast]
        push_cast
        omega
      · simp only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
        rw [htwo, hbpow]
        congr 2
        simp only [Int.ofNat_eq_natCast]
        omega
    · have hm (m : ℕ) (hm0 : m ≠ 0) : 2 ^ (2 * fmt.fracWidth) ≤
          Nat.shiftLeft m (2 * (fmt.fracWidth - Nat.log2 m / 2)) := by
        rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
        calc 2 ^ (2 * fmt.fracWidth)
            ≤ 2 ^ (m.log2 + 2 * (fmt.fracWidth - m.log2 / 2)) :=
              Nat.pow_le_pow_right (by decide) (by omega)
          _ = 2 ^ m.log2 * 2 ^ (2 * (fmt.fracWidth - m.log2 / 2)) := Nat.pow_add _ _ _
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.log2_self_le hm0)
      exact hm _ (by split_ifs <;> omega)
  have hroot : 2 ^ fmt.fracWidth ≤ Nat.sqrt N := by
    rw [Nat.le_sqrt, ← Nat.pow_add, ← two_mul]; exact hlarge
  have hroot0 : Nat.sqrt N ≠ 0 := (Nat.two_pow_pos _).trans_le hroot |>.ne'
  have hk : (0 : ℝ) < bpow k := Flocq.bpow.pos _ _
  have hy : 0 < √d.toReal := by
    refine Real.sqrt_pos.mpr ?_
    rw [hsource]
    exact mul_pos (Nat.cast_pos.mpr ((Nat.two_pow_pos _).trans_le hlarge)) (mul_pos hk hk)
  have hysquare : √d.toReal * √d.toReal = (N : ℝ) * (bpow k * bpow k) := by
    rw [Real.mul_self_sqrt (Real.sqrt_pos.mp hy).le, hsource]
  -- Both roundings of the root are multiples of `2 ^ k`.
  have hgrid (mode : IEEERoundingMode) :
      ∃ z : ℤ, roundAt fmt √d.toReal mode = (z : ℝ) * bpow k := by
    have hfine : k ≤ Flocq.cexp Numerics.binaryRadix (fexpOf fmt) √d.toReal := by
      have hbound : Flocq.bpow Numerics.binaryRadix ((fmt.fracWidth : ℤ) + k) ≤ |√d.toReal| := by
        rw [abs_of_pos hy]
        refine le_trans ?_ hsound.1
        rw [hlower, toReal_dyadic_eq]
        simp only [Bool.false_eq_true, ite_false]
        rw [Flocq.bpow.add_exp]
        refine mul_le_mul_of_nonneg_right ?_ hk.le
        rw [Flocq.bpow_binaryRadix, zpow_natCast]
        exact_mod_cast hroot
      have hmag := (Flocq.bpow_lt_bpow_iff Numerics.binaryRadix _ _).mp
        (hbound.trans_lt (Flocq.abs_lt_bpow_magnitude Numerics.binaryRadix √d.toReal))
      unfold Flocq.cexp fexpOf Flocq.fltExp
      omega
    rw [roundAt_eq_round]
    unfold Flocq.round Flocq.toReal
    generalize Flocq.cexp Numerics.binaryRadix (fexpOf fmt) √d.toReal = c at hfine
    refine ⟨Flocq.roundingFunction mode (Flocq.scaledMantissa Numerics.binaryRadix (fexpOf fmt)
      √d.toReal) * 2 ^ (c - k).toNat, ?_⟩
    have hsplit : Flocq.bpow Numerics.binaryRadix c = ((2 ^ (c - k).toNat : ℤ) : ℝ) * bpow k := by
      rw [bpow, Flocq.bpow_binaryRadix, Flocq.bpow_binaryRadix, Int.cast_pow, Int.cast_ofNat,
        ← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 1
      omega
    rw [Int.cast_mul, mul_assoc, ← hsplit]
  refine ⟨le_antisymm (roundAt_mono fmt hsound.1 .down) ?_,
    le_antisymm ?_ (roundAt_mono fmt hsound.2 .up), by rw [hlower], by rw [hupper], by
      rw [hlower]; exact hroot0, by rw [hupper]; dsimp only; split_ifs <;> omega⟩
  · obtain ⟨z, hz⟩ := hgrid .down
    have hle : (z : ℝ) * bpow k ≤ √d.toReal := by
      rw [← hz, roundAt_eq_round]; exact Flocq.round_floor_le _
    have hbound : roundAt fmt √d.toReal .down ≤ (sqrtDyadicBracket fmt d).lower.toReal := by
      rw [hz, hlower, toReal_dyadic_eq]
      simp only [Bool.false_eq_true, ite_false]
      refine mul_le_mul_of_nonneg_right ?_ hk.le
      rcases lt_or_ge z 0 with hneg | hnonneg
      · exact (Int.cast_nonpos.mpr hneg.le).trans (Nat.cast_nonneg _)
      · lift z to ℕ using hnonneg
        have hsq : ((z * z : ℕ) : ℝ) ≤ N := by
          have := mul_self_le_mul_self (mul_nonneg (by positivity) hk.le) hle
          rw [hysquare] at this
          push_cast at this ⊢
          exact le_of_mul_le_mul_right (by linarith) (mul_pos hk hk)
        exact_mod_cast Nat.le_sqrt.mpr (by exact_mod_cast hsq)
    have hmono := roundAt_mono fmt hbound .down
    rwa [roundAt_of_genericFormat fmt (genericFormat_roundAt fmt _ .down) .down] at hmono
  · obtain ⟨z, hz⟩ := hgrid .up
    have hle : √d.toReal ≤ (z : ℝ) * bpow k := by
      rw [← hz, roundAt_eq_round]; exact Flocq.le_round_ceil _
    have hbound : (sqrtDyadicBracket fmt d).upper.toReal ≤ roundAt fmt √d.toReal .up := by
      rw [hz, hupper, toReal_dyadic_eq]
      simp only [Bool.false_eq_true, ite_false]
      refine mul_le_mul_of_nonneg_right ?_ hk.le
      have hzpos : 0 < z := by
        have := pos_of_mul_pos_left (hy.trans_le hle) hk.le
        exact_mod_cast this
      lift z to ℕ using hzpos.le
      have hsq : (N : ℝ) ≤ ((z * z : ℕ) : ℝ) := by
        have := mul_self_le_mul_self hy.le hle
        rw [hysquare] at this
        push_cast at this ⊢
        exact le_of_mul_le_mul_right (by linarith) (mul_pos hk hk)
      have hsq' : N ≤ z * z := by exact_mod_cast hsq
      have hle' : Nat.sqrt N ≤ z := by
        have := Nat.sqrt_le_sqrt hsq'
        rwa [Nat.sqrt_eq] at this
      have hgoal : (if N - Nat.sqrt N * Nat.sqrt N == 0 then Nat.sqrt N else Nat.sqrt N + 1) ≤
          z := by
        split_ifs with hrem
        · exact hle'
        · rcases Nat.lt_or_ge (Nat.sqrt N) z with hlt | hge
          · exact hlt
          · have heq : Nat.sqrt N = z := le_antisymm hle' hge
            simp only [beq_iff_eq] at hrem
            rw [heq] at hrem
            omega
      exact_mod_cast hgoal
    have hmono := roundAt_mono fmt hbound .up
    rwa [roundAt_of_genericFormat fmt (genericFormat_roundAt fmt _ .up) .up] at hmono

/-- FloatLib's tininess test on a radicand is `TinyAfterRounding` of its root. -/
theorem dyadicSqrtIsTiny_iff (mode : IEEERoundingMode) {d : Numerics.Dyadic}
    (hsign : d.negative = false) :
    dyadicSqrtIsTinyAfterRounding fmt mode d = true ↔
      AlgebraicRounding.TinyAfterRounding fmt (mode.magnitudeRounding false) √d.toReal := by
  have hclear : ({ d with negative := false } : Numerics.Dyadic) = d := by rw [← hsign]
  have hd : 0 ≤ d.toReal := by
    rw [toReal_dyadic_eq, hsign]; exact mul_nonneg (Nat.cast_nonneg _) (Flocq.bpow.pos _ _).le
  have hcompare (b : Numerics.Dyadic) (hb : b.negative = false) :
      cmpDyadic d ⟨false, b.significand * b.significand, b.exponent + b.exponent⟩ =
        compare √d.toReal b.toReal := by
    have hb0 : 0 ≤ b.toReal := by
      rw [toReal_dyadic_eq, hb]; exact mul_nonneg (Nat.cast_nonneg _) (Flocq.bpow.pos _ _).le
    have hmul : (⟨false, b.significand * b.significand, b.exponent + b.exponent⟩ :
        Numerics.Dyadic).toReal = b.toReal * b.toReal := by
      simpa [hb] using Dyadic.toReal_mul b b
    rw [cmpDyadic_eq_compare, hmul]
    have hlt : compare √d.toReal b.toReal = .lt ↔ d.toReal < b.toReal * b.toReal := by
      have hiff := mul_self_lt_mul_self_iff (Real.sqrt_nonneg d.toReal) hb0
      rw [Real.mul_self_sqrt hd] at hiff
      exact compare_lt_iff_lt.trans hiff
    have hgt : compare √d.toReal b.toReal = .gt ↔ b.toReal * b.toReal < d.toReal := by
      have hiff := mul_self_lt_mul_self_iff hb0 (Real.sqrt_nonneg d.toReal)
      rw [Real.mul_self_sqrt hd] at hiff
      exact compare_gt_iff_gt.trans hiff
    rcases lt_trichotomy d.toReal (b.toReal * b.toReal) with hl | he | hg
    · rw [compare_lt_iff_lt.mpr hl, hlt.mpr hl]
    · rw [compare_eq_iff_eq.mpr he, eq_comm, compare_eq_iff_eq, he, Real.sqrt_mul_self hb0]
    · rw [compare_gt_iff_gt.mpr hg, hgt.mpr hg]
  unfold dyadicSqrtIsTinyAfterRounding
  dsimp only
  rw [hclear, hcompare _ (by cases mode <;> rfl)]
  cases mode <;>
    simp only [IEEERoundingMode.magnitudeRounding, AlgebraicRounding.TinyAfterRounding,
      IEEERoundingMode.roundsAwayFromZero, Bool.false_eq_true, ite_false, Bool.not_false]
  all_goals
    generalize √d.toReal = y
    generalize Numerics.Dyadic.toReal _ = b
    rcases lt_trichotomy y b with hl | he | hg
    · simp [compare_lt_iff_lt.mpr hl, hl, hl.le]
    · simp [he]
    · simp [compare_gt_iff_gt.mpr hg, hg.not_gt, hg]

/-- FloatLib's root of a positive finite value is one rounding of the real root, in each of its six
modes. -/
theorem sqrt_roundsTo (h : fmt.isIEEE = true) {x : Model fmt}
    (hx : isFinite x = true) (hpos : 0 < toReal x) (mode : IEEERoundingMode) :
    RoundsTo fmt mode √(toReal x) false (Model.sqrt x (mode := mode)) := by
  have hsign := signBit_eq_false_of_toReal_pos hx hpos
  have hzero : isZero x = false := Bool.eq_false_iff.mpr fun hz =>
    hpos.ne' (toReal_eq_zero_of_isZero x hz)
  obtain ⟨d, hd⟩ := exists_toDyadic?_of_isFinite hx
  have hreal : toReal x = d.toReal := by simp [toReal_eq, hd]
  have hdsign : d.negative = false := (sign_eq_signBit_of_toDyadic?_some hd).trans hsign
  have hd0 : d.significand ≠ 0 := fun h0 =>
    hpos.ne' (hreal.trans ((Dyadic.toReal_eq_zero_iff d).mpr h0))
  have hnearest : RoundsTo fmt .nearest √(toReal x) false (Model.sqrt x) := by
    obtain ⟨hrpos, hrange⟩ := roundAt_sqrt_range h hx hpos .nearest
    have hfinite := isFinite_sqrt_of_isFinite x h hx (Or.inr hsign)
    have hvalue := toReal_sqrt_eq_roundAt x h hx (Or.inr hsign)
    exact ⟨fun _ => ⟨hfinite, hvalue⟩, fun hover => absurd hover hrange,
      fun _ => signBit_eq_false_of_toReal_pos hfinite (hvalue ▸ hrpos)⟩
  obtain ⟨hdown, hup, hlsign, husign, hl0, hu0⟩ :=
    roundAt_sqrtDyadicBracket (fmt := fmt) hdsign hd0
  have hlower : RoundsTo fmt .down √(toReal x) false
      (roundDyadicDown fmt (sqrtDyadicBracket fmt d).lower) := by
    have hbase := roundDyadic_roundsTo_of_isIEEE h .down _ hl0
    rw [hlsign] at hbase
    exact roundsTo_congr hbase (hdown.trans (by rw [hreal])) rfl
  have hupper : RoundsTo fmt .up √(toReal x) false
      (roundDyadicUp fmt (sqrtDyadicBracket fmt d).upper) := by
    have hbase := roundDyadic_roundsTo_of_isIEEE h .up _ hu0
    rw [husign] at hbase
    exact roundsTo_congr hbase (hup.trans (by rw [hreal])) rfl
  have hroot := KernelPath.sqrt_of_positive (fmt := fmt)
  have hnonneg := Real.sqrt_nonneg (toReal x)
  cases mode
  · exact hnearest
  · have hsame : Model.sqrt x (mode := .nearestAway) = Model.sqrt x := by
      rw [hroot .nearestAway x d hd hzero hsign, hroot .nearest x d hd hzero hsign]; rfl
    rw [hsame]
    refine roundsTo_congr hnearest ?_ rfl
    obtain ⟨be, m, hc, hrat, -⟩ := decode_of_toDyadic h hd
    have hq := hrat.trans hreal.symm
    have hq0 : (0 : ℚ) < (IEEEFloat.Value.finite d.negative be m :
      IEEEFloat.Value (hardwareFormat fmt)).rat := by exact_mod_cast hq ▸ hpos
    obtain ⟨hlo, hhi⟩ := sqrt_binade hq0
    have hhalf := fract_sqrt_ne_half_of_isFinite h hx hpos hq (by rw [hc]) (Or.inl rfl)
    rw [← hq, roundAt_eq_of_binade h _ hlo hhi, roundAt_eq_of_binade h _ hlo hhi]
    refine congrArg (fun k : ℤ => (k : ℝ) * _) ?_
    exact (Flocq.nearestChoice_even_eq _).symm.trans
      (Flocq.nearestChoice_eq_of_fract_ne_half _ _ hhalf)
  · rw [hroot .towardZero x d hd hzero hsign]
    exact roundsTo_congr hlower
      (roundAt_of_nonneg fmt (mode := .towardZero) (by decide) (by decide) hnonneg).symm rfl
  · rw [hroot .up x d hd hzero hsign]; exact hupper
  · rw [hroot .down x d hd hzero hsign]; exact hlower
  · rw [hroot .away x d hd hzero hsign]
    exact roundsTo_congr hupper
      (roundAt_of_nonneg fmt (mode := .away) (by decide) (by decide) hnonneg).symm rfl

/-- **FloatLib rounds the root of a positive finite value once**, and its flags describe that
rounding. -/
theorem delivers_sqrt (h : fmt.isIEEE = true) {x : Model fmt}
    (hx : isFinite x = true) (hpos : 0 < toReal x) :
    Delivers √(toReal x) (fun m => Model.sqrt x (mode := m) (status := true)) := by
  have hsign := signBit_eq_false_of_toReal_pos hx hpos
  obtain ⟨d, hd⟩ := exists_toDyadic?_of_isFinite hx
  have hreal : toReal x = d.toReal := by simp [toReal_eq, hd]
  have hdsign : d.negative = false := (sign_eq_signBit_of_toDyadic?_some hd).trans hsign
  have hneg : decide (√(toReal x) < 0) = false :=
    decide_eq_false (not_lt.mpr (Real.sqrt_nonneg _))
  have hstatus (m : IEEERoundingMode) := sqrt_status_of_toDyadic m hd hdsign
  have hround (m : IEEERoundingMode) := sqrt_roundsTo h hx hpos m
  have hrange (m : IEEERoundingMode) := (roundAt_sqrt_range h hx hpos m).2
  have hvalue (m : IEEERoundingMode) := ((hround m).finite (not_lt.mp (hrange m))).2
  have hinexact (m : IEEERoundingMode) :
      (Model.sqrt x (mode := m) (status := true)).status.inexact = true ↔
        roundAt fmt √(toReal x) m ≠ √(toReal x) := by
    rw [sqrt_inexact_iff m hx hsign, value_sqrt, hvalue]
  refine ⟨fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_⟩
  · rw [hneg, value_sqrt]; exact hround m
  · rw [hstatus]
  · rw [hstatus]
  · rw [hstatus]; simp [hrange m]
  · rw [hinexact]; simp [hrange m]
  · have hflag : (Model.sqrt x (mode := m) (status := true)).status.underflow =
        ((Model.sqrt x (mode := m) (status := true)).status.inexact &&
          (isTinyAfterRounding (Model.sqrt x (mode := m)) ||
            dyadicSqrtIsTinyAfterRounding fmt m d)) := by rw [hstatus]
    have hsub : isTinyAfterRounding (Model.sqrt x (mode := m)) = true →
        AlgebraicRounding.TinyAfterRounding fmt (m.magnitudeRounding false) √(toReal x) :=
      fun hv => by
        have hlt := abs_toReal_lt_of_isTiny hv
        rw [hvalue] at hlt
        exact AlgebraicRounding.TinyAfterRounding.of_roundsBelowNormal
          ((AlgebraicRounding.abs_roundAt_lt_minNormal_iff (fmt := fmt) m false
            (Real.sqrt_pos.mpr hpos)).mp hlt)
    have htiny := dyadicSqrtIsTiny_iff (fmt := fmt) m hdsign
    rw [← hreal] at htiny
    rw [hflag, hneg, abs_of_nonneg (Real.sqrt_nonneg _), Bool.and_eq_true, hinexact,
      Bool.or_eq_true, htiny]
    simp only [hrange m, not_false_eq_true, true_and]
    exact and_congr_right fun _ => or_iff_right_of_imp hsub

/-! ## Every operand -/

/-- **Square root agrees** on every word: equal words unless both results are NaNs, and equal
flags. -/
theorem sqrt_agrees {P : IEEEFloat.Policy} (hP : Conforms P (hardwareFormat fmt))
    (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth) {mode : IEEERoundingMode}
    {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm) (x : Model fmt) :
    Agrees P.tininess mode
      (IEEEFloat.Spec.sqrt P (hardwareFormat fmt) rm (toHardware x))
      (fun m => Model.sqrt x (mode := m) (status := true)) := by
  have hdefault := hP.lawful.defaultNaN_isNaN _ (wf_hardwareFormat hfrac)
  have hinvalid := isNaN_invalidResult h
  have hcases (m : IEEERoundingMode) := KernelPath.sqrt_cases m x
  unfold IEEEFloat.Spec.sqrt IEEEFloat.Policy.unpack1
  simp only [hP.flushInput]
  by_cases hnan : isNaN x = true
  · obtain ⟨s, hs, hsn⟩ := hP.nan1 (toHardware x) ((isNaN_toHardware h x).trans hnan)
    rw [isSNaN_toHardware h] at hs
    have hstatus (m : IEEERoundingMode) := sqrt_status_of_isNaN m hnan
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp
      (mt (chooseNaN1_eq_none_iff x).mp (by simp [hnan]))
    simp only [hs]
    refine agrees_special h _ mode (denormal := false) (value_sqrt x mode)
      (fun m => by rw [hstatus]; rfl) (Or.inl ⟨hsn, ?_⟩)
    rw [hcases, hn]
    exact isNaN_of_chooseNaN1_eq_some hn
  rw [Bool.not_eq_true] at hnan
  have hnone := hP.lawful.nan1_none (toHardware x) ((isNaN_toHardware h x).trans hnan)
  simp only [(chooseNaN1_eq_none_iff x).mpr hnan, Option.getD_none] at hcases
  simp only [hnone]
  by_cases hinf : isInfinite x = true
  · simp only [decode_of_isInfinite h hinf]
    simp only [hinf, ite_true] at hcases
    cases hs : signBit x
    · simp only [hs, Bool.false_eq_true, ite_false] at hcases
      exact agrees_special h _ mode (invalid := false) (denormal := false)
        ((value_sqrt x mode).trans (hcases mode))
        (fun m => congrArg IEEEOutcome.status (sqrt_status_of_isInfinite m hinf hs))
        (Or.inr (encode_inf h _))
    · simp only [hs, ite_true] at hcases
      exact agrees_special h _ mode (invalid := true) (denormal := false)
        ((value_sqrt x mode).trans (hcases mode))
        (fun m => congrArg IEEEOutcome.status
          (sqrt_status_of_signBit m hnan (isZero_of_isInfinite h hinf) hs))
        (Or.inl ⟨hdefault, hinvalid⟩)
  rw [Bool.not_eq_true] at hinf
  have hfinite := isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false x hnan hinf
  obtain ⟨d, hd⟩ := exists_toDyadic?_of_isFinite hfinite
  obtain ⟨be, m, hc, hrat, hz⟩ := decode_of_toDyadic h hd
  have hreal : toReal x = d.toReal := by simp [toReal_eq, hd]
  have hzero : decide (d.significand = 0) = isZero x := by
    rw [← hz, ← hc]; exact isZero_toHardware h x
  have hsign := sign_eq_signBit_of_toDyadic?_some hd
  rw [hzero] at hz
  rw [hsign] at hc hz hrat
  simp only [hc, hz, denormalFlag_eq, IEEEFloat.Value.sign]
  simp only [hinf, Bool.false_eq_true, ite_false] at hcases
  by_cases hx0 : isZero x = true
  · simp only [hx0, ite_true] at hcases ⊢
    exact agrees_special h _ mode (invalid := false) (denormal := false)
      ((value_sqrt x mode).trans (hcases mode))
      (fun m => congrArg IEEEOutcome.status (sqrt_status_of_isZero m hx0)) (Or.inr rfl)
  rw [Bool.not_eq_true] at hx0
  simp only [hx0, Bool.false_eq_true, ite_false] at hcases ⊢
  cases hs : signBit x
  · simp only [Bool.false_eq_true, ite_false]
    have hpos : 0 < toReal x := by
      refine lt_of_le_of_ne (toReal_nonneg_of_signBit_eq_false hs) (Ne.symm fun h0 => ?_)
      rw [(isZero_eq_true_iff_toReal_eq_zero x hfinite).mpr h0] at hx0
      exact absurd hx0 (by decide)
    rw [hs] at hc hrat
    have hresult : IEEEFloat.Spec.sqrtPosP P (hardwareFormat fmt) rm
        (IEEEFloat.Value.finite false be m : IEEEFloat.Value (hardwareFormat fmt)).rat =
          IEEEFloat.Spec.sqrtPosWith P.tininess (hardwareFormat fmt) rm
            (IEEEFloat.Value.finite false be m : IEEEFloat.Value (hardwareFormat fmt)).rat := by
      unfold IEEEFloat.Spec.sqrtPosP
      simp only [hP.flushOutput, hP.exactTinyUnderflow, Bool.false_and, Bool.cond_false]
    rw [hresult]
    exact (sqrtPosWith_delivers h hfrac P.tininess hm hfinite hpos (hrat.trans hreal.symm)
      (by rw [hc])).agrees h (delivers_sqrt h hfinite hpos) _
  · simp only [hs, ite_true] at hcases ⊢
    exact agrees_special h _ mode (invalid := true) (denormal := false)
      ((value_sqrt x mode).trans (hcases mode))
      (fun m => congrArg IEEEOutcome.status (sqrt_status_of_signBit m hnan hx0 hs))
      (Or.inl ⟨hdefault, hinvalid⟩)

end FloatLib.HardwareFloat
