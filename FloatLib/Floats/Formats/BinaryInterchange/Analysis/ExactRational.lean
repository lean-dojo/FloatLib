/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Rational
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Proof

import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Bounds
import FloatLib.Floats.Formats.BinaryInterchange.KernelPath.Literal
import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Policy.Grid

/-!
# A rounded result is the conversion of its exact rational value

`ofRat fmt q` rounds the rational `q` to nearest even. The roundings of a rational given by a
numerator and a denominator, of a dyadic number, of a product and of a quotient are that
conversion of the exact value, as words:

* `roundRat_eq_ofRat`: `roundRat fmt sign num den` is `ofRat` of `± num / den`, for every
  descriptor;
* `roundDyadic_eq_ofRat`: `roundDyadic fmt d` is `ofRat fmt d.toRat`, for every descriptor;
* `mul_eq_ofRat`: the product of two finite values is `ofRat` of the product of their rational
  values, for every descriptor;
* `div_eq_ofRat`: the quotient of two finite values by a nonzero divisor is `ofRat` of the
  quotient of their rational values, for an IEEE descriptor;
* `signBit_ofRat`: for an IEEE descriptor the conversion has the sign of the rational;
* `toRat?_ofRat_natCast`: a natural number up to `2 ^ p`, with `p = fracWidth + 1`, within the
  finite range converts to itself.

`ofRat` gives an exact zero the positive sign, and a rounding keeps the sign bit it is given.
So each statement asks, where the exact value is zero, for a clear sign bit: of the dyadic
number, or of the product or quotient, whose sign bit is the exclusive or of the operands'.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

open FloatLib.Numerics

variable {fmt : FloatFormat}

/-! ## A rational and a dyadic number -/

/--
**The rounding of `± num / den` is the conversion of that rational**, for every descriptor: the
reference rounding does not see a common factor of the numerator and the denominator. A zero
numerator asks for the positive sign.
-/
theorem roundRat_eq_ofRat (fmt : FloatFormat) (sign : Bool) (num den : Nat) (hden : den ≠ 0)
    (hsign : num = 0 → sign = false) :
    roundRat fmt sign num den = ofRat fmt ((if sign then -1 else 1) * ((num : ℚ) / den)) := by
  obtain ⟨q, hq⟩ : ∃ q : ℚ, q = (num : ℚ) / den := ⟨_, rfl⟩
  obtain ⟨g, hg, hnum, hdenEq, hnonneg⟩ := KernelPath.exists_common_factor q num den hden hq
  have hreduced : roundRat fmt sign num den = roundRat fmt sign q.num.natAbs q.den := by
    conv_lhs => rw [hnum, hdenEq]
    exact KernelPath.roundRat_mul_right fmt sign _ _ g hg
  rw [hreduced, ← hq]
  cases sign
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    change _ = roundRat fmt (decide (q.num < 0)) q.num.natAbs q.den
    simp [hnonneg]
  · have hnum0 : num ≠ 0 := fun h => by simpa using hsign h
    have hpos : 0 < q := by
      rw [hq]
      exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hnum0)
        (by exact_mod_cast Nat.pos_of_ne_zero hden)
    simp only [↓reduceIte, neg_one_mul]
    change _ = roundRat fmt (decide ((-q).num < 0)) (-q).num.natAbs (-q).den
    simp [Rat.neg_num, Rat.neg_den, hpos]

/-- The rational value of a dyadic number is its sign times its scaled numerator over its
scaled denominator. -/
private theorem toRat_eq_scaled (d : Numerics.Dyadic) :
    d.toRat = (if d.negative then -1 else 1) *
      (((RationalBinary.scaleByPowerOfTwo d.significand 1 d.exponent).1 : ℚ) /
        (RationalBinary.scaleByPowerOfTwo d.significand 1 d.exponent).2) := by
  rcases d with ⟨negative, significand, exponent⟩
  cases exponent with
  | ofNat shift =>
      cases negative <;>
        simp [Numerics.Dyadic.toRat, Numerics.Dyadic.signedSignificand,
          RationalBinary.scaleByPowerOfTwo, Nat.shiftLeft_eq, Rat.ofInt_eq_cast]
  | negSucc shift =>
      cases negative <;>
        simp [Numerics.Dyadic.toRat, Numerics.Dyadic.signedSignificand,
          RationalBinary.scaleByPowerOfTwo, Nat.shiftLeft_eq, Rat.ofInt_eq_cast, zpow_negSucc,
          div_eq_mul_inv]

/--
**Nearest-even rounding of a dyadic number is the conversion of its rational value**, for every
descriptor. A zero significand asks for the positive sign: `roundDyadic` keeps the sign of a
zero, and `ofRat` gives `+0`.
-/
theorem roundDyadic_eq_ofRat (fmt : FloatFormat) (d : Numerics.Dyadic)
    (hsign : d.significand = 0 → d.negative = false) : roundDyadic fmt d = ofRat fmt d.toRat := by
  rw [toRat_eq_scaled]
  rcases d with ⟨sign, mantissa, exponent⟩
  have hden : (RationalBinary.scaleByPowerOfTwo mantissa 1 exponent).2 ≠ 0 :=
    RationalBinary.scaleByPowerOfTwo_snd_ne_zero mantissa 1 exponent (by decide)
  have hzero : (RationalBinary.scaleByPowerOfTwo mantissa 1 exponent).1 = 0 → sign = false := by
    intro h
    refine hsign ?_
    cases exponent <;> simpa [RationalBinary.scaleByPowerOfTwo, Nat.shiftLeft_eq] using h
  rw [← roundRat_eq_ofRat fmt sign _ _ hden hzero, ← roundDyadicGeneral_eq_roundDyadic,
    ← Policy.roundRatGeneralOfDenNeZero_nearest_dyadic_eq fmt sign 0 mantissa exponent]
  exact (Option.some.inj ((Policy.roundRat_nearest_eq_execFloat fmt 0 sign _ _ hden).symm.trans
    (Policy.roundRat_nearest_eq_general fmt .native 0 sign _ _ hden))).symm

/--
**The conversion of a rational has the sign of the rational**, for an IEEE descriptor: the sign
bit is set exactly for a negative rational, also when it rounds to zero.
-/
theorem signBit_ofRat (hfmt : fmt.isIEEE = true) (q : ℚ) :
    signBit (ofRat fmt q) = decide (q < 0) := by
  change signBit (roundRat fmt (decide (q.num < 0)) q.num.natAbs q.den) = _
  rw [roundRat, roundRatScaled, dite_eq_left_of_eq_true (eq_true hfmt),
    signBit_ieeeRoundRatScaled hfmt _ _ _ _ q.den_nz]
  exact decide_eq_decide.mpr Rat.num_neg

/-! ## A product and a quotient -/

/-- A word with a rational value is finite. -/
theorem isFinite_of_toRat?_eq_some {x : Model fmt} {q : ℚ} (hx : toRat? x = some q) :
    isFinite x = true := by
  cases hd : toDyadic? x with
  | none => simp [toRat?, hd] at hx
  | some d => exact isFinite_eq_true_of_toDyadic?_some hd

/-- The rational value of a finite word is that of its dyadic number. -/
private theorem exists_toDyadic?_of_toRat? {x : Model fmt} {q : ℚ} (hx : toRat? x = some q) :
    ∃ d, toDyadic? x = some d ∧ d.toRat = q := by
  cases hd : toDyadic? x with
  | none => simp [toRat?, hd] at hx
  | some d => exact ⟨d, rfl, by simpa [toRat?, hd] using hx⟩

/-- The conversion of zero is the positive zero, in every format. -/
theorem ofRat_zero (fmt : FloatFormat) : ofRat fmt 0 = posZero fmt := by
  change roundRat fmt (decide ((0 : ℚ).num < 0)) (0 : ℚ).num.natAbs (0 : ℚ).den = _
  simp [zero]

/--
**A product is the conversion of the exact product.** For every descriptor and finite `x` and
`y` with rational values `qx` and `qy`, `mul x y` is `ofRat fmt (qx * qy)`, as a word: the
rounded product, a subnormal one, or the overflow result. When the exact product is zero, the
result is the zero whose sign is the exclusive or of the two sign bits, so the statement asks
for equal sign bits there.
-/
theorem mul_eq_ofRat {x y : Model fmt} {qx qy : ℚ} (hx : toRat? x = some qx)
    (hy : toRat? y = some qy) (hsign : qx * qy = 0 → signBit x = signBit y) :
    mul x y = ofRat fmt (qx * qy) := by
  obtain ⟨dx, hdx, rfl⟩ := exists_toDyadic?_of_toRat? hx
  obtain ⟨dy, hdy, rfl⟩ := exists_toDyadic?_of_toRat? hy
  rw [Proof.mul_eq_spec]
  simp only [Spec.mul, hdx, hdy]
  split_ifs with hzero
  · have hproduct : dx.toRat * dy.toRat = 0 := by
      rcases Bool.or_eq_true_iff.mp hzero with h | h
      · rw [(Numerics.Dyadic.toRat_eq_zero_iff dx).2 (by simpa using h), zero_mul]
      · rw [(Numerics.Dyadic.toRat_eq_zero_iff dy).2 (by simpa using h), mul_zero]
    rw [hproduct, ofRat_zero, sign_eq_signBit_of_toDyadic?_some hdx,
      sign_eq_signBit_of_toDyadic?_some hdy, hsign hproduct, Bool.xor_self]
    simp [zero]
  · rw [roundDyadic_eq_ofRat fmt _ fun h => by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hzero
      exact absurd h (Nat.mul_ne_zero hzero.1 hzero.2)]
    exact congrArg (ofRat fmt) (Numerics.Dyadic.mul_toRat dx dy)

/--
**A quotient is the conversion of the exact quotient.** For an IEEE descriptor and finite `x`
and `y` with rational values `qx` and `qy ≠ 0`, `div x y` is `ofRat fmt (qx / qy)`, as a word.
When `qx` is zero the result is the zero whose sign is the exclusive or of the two sign bits,
so the statement asks for equal sign bits there.
-/
theorem div_eq_ofRat (hfmt : fmt.isIEEE = true) {x y : Model fmt} {qx qy : ℚ}
    (hx : toRat? x = some qx) (hy : toRat? y = some qy) (hy0 : qy ≠ 0)
    (hsign : qx = 0 → signBit x = signBit y) : div x y = ofRat fmt (qx / qy) := by
  obtain ⟨dx, hdx, rfl⟩ := exists_toDyadic?_of_toRat? hx
  obtain ⟨dy, hdy, rfl⟩ := exists_toDyadic?_of_toRat? hy
  have hden : dy.significand ≠ 0 := fun h => hy0 ((Numerics.Dyadic.toRat_eq_zero_iff dy).2 h)
  rw [Proof.div_eq_spec]
  simp only [Spec.div, hdx, hdy, beq_iff_eq, hden, ite_false]
  split_ifs with hzero
  · have hnum : dx.toRat = 0 := (Numerics.Dyadic.toRat_eq_zero_iff dx).2 hzero
    rw [hnum, zero_div, ofRat_zero, sign_eq_signBit_of_toDyadic?_some hdx,
      sign_eq_signBit_of_toDyadic?_some hdy, hsign hnum, Bool.xor_self]
    simp [zero]
  · refine roundRatScaled_eq_ofRat hfmt _ _ _ _ hden ?_ fun h => ?_
    · rw [signedScaledRatToReal_eq_div_toReal, Rat.cast_div, Numerics.Dyadic.cast_toRat,
        Numerics.Dyadic.cast_toRat]
    · exact absurd ((div_eq_zero_iff.mp h).resolve_right hy0)
        (mt (Numerics.Dyadic.toRat_eq_zero_iff dx).1 hzero)

/-! ## Naturals that convert exactly -/

/--
**A natural number up to `2 ^ p` converts to itself.** For an IEEE descriptor with precision
`p = fracWidth + 1`, the conversion of a natural `n ≤ 2 ^ p` that is at most the largest finite
value has the rational value `n`.
-/
theorem toRat?_ofRat_natCast (hfmt : fmt.isIEEE = true) (n : ℕ)
    (hn : (n : ℝ) ≤ 2 ^ (fmt.fracWidth + 1)) (hrange : (n : ℝ) ≤ toReal (posMaxFinite fmt)) :
    toRat? (ofRat fmt (n : ℚ)) = some (n : ℚ) := by
  have hfinite : isFinite (ofRat fmt (n : ℚ)) = true :=
    isFinite_ofRat _ hfmt
      (by simpa [abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] using hrange)
  have hreal : toReal (ofRat fmt (n : ℚ)) = n := by
    rw [toReal_ofRat_eq_roundAt _ hfmt hfinite]
    have h := roundAt_intCast_of_abs_le fmt (n := (n : ℤ))
      (by simpa [abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] using hn)
    simpa using h
  obtain ⟨d, hd⟩ := exists_toDyadic?_of_isFinite hfinite
  have hvalue : ((d.toRat : ℚ) : ℝ) = ((n : ℚ) : ℝ) := by
    rw [Numerics.Dyadic.cast_toRat, Rat.cast_natCast, ← hreal, toReal_eq, hd]
  simp [toRat?, hd, Rat.cast_injective hvalue]

end FloatLib.Floats.Formats.BinaryInterchange.Model
