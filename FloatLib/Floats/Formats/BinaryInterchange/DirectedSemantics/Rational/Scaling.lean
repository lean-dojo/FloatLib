/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Power
public import FloatLib.Floats.Formats.BinaryInterchange.Model.RealSemantics -- shake: keep (public reexport)

/-!
# Exact real semantics of scaled natural rationals

Directed rational rounding works on scaled natural rationals: a natural numerator and
denominator together with an external binary exponent. The shared exact operation
`Numerics.RationalBinary.scaleByPowerOfTwo` moves that exponent into one side of the quotient,
and the main theorem proves that this keeps the exact real value.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Floats
open FloatLib.Floats.Formats.Flocq

section

/-- Mantissa on the normal grid, with the exact quotient passed to the supplied rounder. -/
abbrev normalGridMantissa (fmt : FloatFormat) (rounder : Nat → Nat → Nat)
    (numerator denominator : Nat) : Nat :=
  Numerics.RationalBinary.applyScaled rounder numerator denominator
    (Int.ofNat fmt.fracWidth - Numerics.RationalBinary.floorLog2 numerator denominator)

/-- Apply the supplied integer rounder to the quotient scaled onto the fixed subnormal grid. -/
abbrev subnormalGridMantissa (fmt : FloatFormat) (rounder : Nat → Nat → Nat)
    (numerator denominator : Nat) (exponent : Int) : Nat :=
  Numerics.RationalBinary.applyScaled rounder numerator denominator
    (exponent + Int.ofNat (FloatFormat.subnormalAlignExp fmt))

/-- Exact nonnegative real value represented by a scaled natural rational. -/
noncomputable def scaledRatToReal (numerator denominator : Nat) (exponent : Int) : Real :=
  (numerator : Real) / (denominator : Real) * bpow exponent

/-- Apply a stored sign bit to the exact value of a scaled natural rational. -/
noncomputable def signedScaledRatToReal (sign : Bool) (numerator denominator : Nat)
    (exponent : Int) : Real :=
  if sign then
    -scaledRatToReal numerator denominator exponent
  else
    scaledRatToReal numerator denominator exponent

/--
The signed scaled rational formed from two dyadics is their exact real quotient.

The equality also covers a zero denominator because division in `ℝ` is totalized at zero.
-/
theorem signedScaledRatToReal_eq_div_toReal (dx dy : Numerics.Dyadic) :
    signedScaledRatToReal
        (Bool.xor dx.negative dy.negative) dx.significand dy.significand (dx.exponent -
          dy.exponent) =
      dx.toReal / dy.toReal := by
  cases hxSign : dx.negative <;> cases hySign : dy.negative <;>
    simp only [signedScaledRatToReal, xor, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      scaledRatToReal, bpow, Flocq.bpow, Numerics.Radix.toReal, Numerics.binaryRadix,
      Nat.cast_ofNat, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), Numerics.Dyadic.toReal,
      Numerics.Dyadic.signedSignificand, hxSign, Int.ofNat_eq_natCast, Int.cast_natCast,
      hySign, Bool.bne_true, Bool.not_false, Int.cast_neg, neg_mul, Bool.bne_false,
      neg_div_neg_eq] <;>
    ring

/-- Shifting the numerator realizes multiplication by a nonnegative binary power. -/
theorem div_mul_bpow_ofNat (numerator denominator shift : Nat) :
    (numerator : Real) / (denominator : Real) * bpow (Int.ofNat shift) =
      (Nat.shiftLeft numerator shift : Nat) / (denominator : Real) :=
  (Numerics.RationalBinary.div_scaleByPowerOfTwo numerator denominator (Int.ofNat shift)).symm

/-- Shifting the denominator realizes multiplication by a negative binary power. -/
theorem div_mul_bpow_negSucc (numerator denominator shift : Nat) :
    (numerator : Real) / (denominator : Real) * bpow (Int.negSucc shift) =
      (numerator : Real) / (Nat.shiftLeft denominator (shift + 1) : Nat) :=
  (Numerics.RationalBinary.div_scaleByPowerOfTwo numerator denominator (Int.negSucc shift)).symm

/--
Moving a binary exponent into the numerator or denominator preserves the represented real ratio.
-/
theorem scaleByPowerOfTwo_real (numerator denominator : Nat) (exponent : Int) :
    ((Numerics.RationalBinary.scaleByPowerOfTwo numerator denominator exponent).1 : Real) /
        ((Numerics.RationalBinary.scaleByPowerOfTwo
          numerator denominator exponent).2 : Real) =
      scaledRatToReal numerator denominator exponent :=
  Numerics.RationalBinary.div_scaleByPowerOfTwo numerator denominator exponent

/-- The unsigned scaled rational is nonnegative. -/
theorem scaledRatToReal_nonneg
    (numerator denominator : Nat) (exponent : Int) :
    0 ≤ scaledRatToReal numerator denominator exponent := by
  unfold scaledRatToReal
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg numerator) (Nat.cast_nonneg denominator))
    (le_of_lt (bpow_pos exponent))

/-- The unsigned scaled rational is positive when both natural components are nonzero. -/
theorem scaledRatToReal_pos
    (numerator denominator : Nat) (exponent : Int)
    (hnumerator : numerator ≠ 0) (hdenominator : denominator ≠ 0) :
    0 < scaledRatToReal numerator denominator exponent := by
  unfold scaledRatToReal
  have hnumeratorPos : (0 : Real) < numerator := by
    exact_mod_cast Nat.pos_of_ne_zero hnumerator
  have hdenominatorPos : (0 : Real) < denominator := by
    exact_mod_cast Nat.pos_of_ne_zero hdenominator
  exact mul_pos (div_pos hnumeratorPos hdenominatorPos) (bpow_pos exponent)

/-- Combining two external binary scales adds their exponents. -/
theorem scaledRatToReal_mul_bpow
    (numerator denominator : Nat) (left right : Int) :
    scaledRatToReal numerator denominator left * bpow right =
      scaledRatToReal numerator denominator (left + right) := by
  unfold scaledRatToReal
  rw [bpow_add]
  ring

end

end Model
end FloatLib.Floats.Formats.BinaryInterchange
