/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import FloatLib.Floats.Formats.DecimalInterchange.Runtime
public import FloatLib.Floats.Formats.DecimalInterchange.Sign.Runtime -- shake: keep (public reexport)
public import FloatLib.Numerics.IEEEClass

/-!
# Decimal classification and quantum queries

The predicates of IEEE 754-2019 §§5.7.2 and 5.7.3 never signal, even on signaling NaNs. Normality
depends on the numerical magnitude and has nothing to do with coefficient length, so `1000000e-6`
and `1e0` are both normal in decimal32, and every member of a cohort gets the same classification.
`quantumExponent` is a finite-datum query of our own that IEEE doesn't name. Canonicality is a
property of the stored word, since decoding accepts redundant words.

Compiled code decides normality from the exponent of the leading digit (`Internal.isTiny`), so the
classification of a datum forms no power of ten, whatever its quantum exponent.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange

/-- Decimal classification uses the shared ten IEEE floating-point classes. -/
abbrev Class := Numerics.IEEEClass

namespace Datum

/-- Whether the exponent of the leading digit of `c * 10 ^ q` is below that of the least normal
value of the format. -/
def Internal.isTiny (f : Format) (c : Nat) (q : Int) : Bool :=
  decide ((Nat.log 10 c : Int) + q < (f.precision : Int) - 1 + f.minQuantum)

/-- For a nonzero coefficient, `Internal.isTiny` decides whether `c * 10 ^ q` is below the least
normal value. -/
theorem Internal.isTiny_eq (f : Format) {c : Nat} (hc : c ≠ 0) (q : Int) :
    Internal.isTiny f c q = decide ((c : ℚ) * (10 : ℚ) ^ q < f.minNormal) := by
  have hpos : (0 : ℚ) < c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
  have hx : (0 : ℚ) < (c : ℚ) * (10 : ℚ) ^ q := mul_pos hpos (zpow_pos (by norm_num) q)
  have hlog := Numerics.RationalBinary.log_div_zpow (K := ℚ) (by norm_num : 1 < 10) hpos (-q)
  rw [Nat.cast_ofNat, zpow_neg, div_inv_eq_mul, Int.log_natCast, sub_neg_eq_add] at hlog
  rw [← Format.isTiny_eq, Format.isTiny, hlog, Internal.isTiny]
  simp [hx]

/-- Finiteness includes either sign of zero. -/
def isFinite : Datum → Bool
  | .finite _ _ _ => true
  | _ => false

/-- Test numerical zero, independently of its sign and quantum. -/
def isZero : Datum → Bool
  | .finite _ c _ => c == 0
  | _ => false

/-- Test either signed infinity. -/
def isInfinite : Datum → Bool
  | .infinity _ => true
  | _ => false

/-- Test either signaling or quiet NaN. -/
def isNaN : Datum → Bool
  | .nan _ _ _ => true
  | _ => false

/-- Test a quiet NaN, a NaN whose signaling bit is clear. `isSignaling` tests the other kind. -/
def isQNaN : Datum → Bool
  | .nan _ signaling _ => !signaling
  | _ => false

/-- A finite value is normal when its magnitude reaches the format's normal threshold. -/
def isNormal (f : Format) : Datum → Bool
  | .finite _ c q => decide (f.minNormal ≤ (c : ℚ) * (10 : ℚ) ^ q)
  | _ => false

/-- `isNormal` from the exponent of the leading digit. -/
def Internal.isNormal (f : Format) : Datum → Bool
  | .finite _ c q => c != 0 && !isTiny f c q
  | _ => false

/-- The compiler evaluates `isNormal` from the exponent of the leading digit: the two definitions
are equal. -/
@[csimp] theorem isNormal_eq_internal : @isNormal = @Internal.isNormal := by
  funext f x
  cases x with
  | finite s c q =>
      by_cases hc : c = 0
      · have hnormal : ¬f.minNormal ≤ 0 := not_le.mpr
          (mul_pos (pow_pos (by norm_num) _) (zpow_pos (by norm_num) _))
        simp [isNormal, Internal.isNormal, hc, hnormal]
      · rw [Bool.eq_iff_iff]
        simp [isNormal, Internal.isNormal, hc, Internal.isTiny_eq f hc]
  | infinity s => rfl
  | nan s t p => rfl

/-- A subnormal is nonzero and smaller in magnitude than the normal threshold. -/
def isSubnormal (f : Format) : Datum → Bool
  | .finite _ c q => decide (c ≠ 0 ∧ (c : ℚ) * (10 : ℚ) ^ q < f.minNormal)
  | _ => false

/-- `isSubnormal` from the exponent of the leading digit. -/
def Internal.isSubnormal (f : Format) : Datum → Bool
  | .finite _ c q => c != 0 && isTiny f c q
  | _ => false

/-- The compiler evaluates `isSubnormal` from the exponent of the leading digit: the two
definitions are equal. -/
@[csimp] theorem isSubnormal_eq_internal : @isSubnormal = @Internal.isSubnormal := by
  funext f x
  cases x with
  | finite s c q =>
      by_cases hc : c = 0
      · simp [isSubnormal, Internal.isSubnormal, hc]
      · simp [isSubnormal, Internal.isSubnormal, hc, Internal.isTiny_eq f hc]
  | infinity s => rfl
  | nan s t p => rfl

/-- Classify a datum without changing it or raising invalid on a signaling NaN. -/
def classify (f : Format) : Datum → Class
  | .nan _ t _ => if t then .signalingNaN else .quietNaN
  | .infinity s => if s then .negativeInfinity else .positiveInfinity
  | .finite s c q =>
      if c = 0 then
        if s then .negativeZero else .positiveZero
      else if (c : ℚ) * (10 : ℚ) ^ q < f.minNormal then
        if s then .negativeSubnormal else .positiveSubnormal
      else
        if s then .negativeNormal else .positiveNormal

/-- `classify` from the exponent of the leading digit. -/
def Internal.classify (f : Format) : Datum → Class
  | .nan _ t _ => if t then .signalingNaN else .quietNaN
  | .infinity s => if s then .negativeInfinity else .positiveInfinity
  | .finite s c q =>
      if c = 0 then
        if s then .negativeZero else .positiveZero
      else if isTiny f c q then
        if s then .negativeSubnormal else .positiveSubnormal
      else
        if s then .negativeNormal else .positiveNormal

/-- The compiler evaluates `classify` from the exponent of the leading digit: the two definitions
are equal. -/
@[csimp] theorem classify_eq_internal : @classify = @Internal.classify := by
  funext f x
  cases x with
  | finite s c q =>
      by_cases hc : c = 0
      · simp [classify, Internal.classify, hc]
      · simp [classify, Internal.classify, hc, Internal.isTiny_eq f hc]
  | infinity s => rfl
  | nan s t p => rfl

/-- Return a finite datum's stored quantum exponent, or `none` for special values. -/
def quantumExponent : Datum → Option Int
  | .finite _ _ q => some q
  | _ => none

/-- Equal finite quanta, or two infinities, or two NaNs, as specified by §5.7.3.
Signs, coefficients and NaN signaling bits are immaterial. -/
def sameQuantum : Datum → Datum → Bool
  | .finite _ _ q, .finite _ _ r => q == r
  | .infinity _, .infinity _ | .nan _ _ _, .nan _ _ _ => true
  | _, _ => false

/-- The decimal radix, including for a special operand. -/
def radix (_ : Datum) : Nat := 10

end Datum

/-- Test canonical storage, including redundant DPD declets, oversized BID coefficients
and ignored infinity/NaN bits. Decoding alone cannot distinguish these representations. -/
def Encoding.isCanonical (encoding : Encoding) (f : Format) (w : BitVec f.bitWidth) :
    Bool :=
  decide (encoding.canonicalize f w = w)

end FloatLib.Floats.Formats.DecimalInterchange
