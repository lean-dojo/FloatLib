/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import FloatLib.Floats.Formats.DecimalInterchange.Format
public import FloatLib.Floats.Formats.DecimalInterchange.Rounding.Runtime -- shake: keep (public reexport)
public import FloatLib.Numerics.Exact.RationalLogarithm
public import Mathlib.Data.Nat.Log

/-!
# Selecting the decimal rounding grid

To pick the rounding grid we scale the input to the least quantum and count digits, with `Nat.log`
on the scaled integer part. That works for any exact rational input, even one below the least
subnormal. The selected exponent has no upper bound, so overflow can be tested *after* precision
rounding, as IEEE 754-2019 §7.4 requires.

The definition of `roundingQuantum` divides by the power of ten of the least quantum. Compiled code
reads the same exponent off `Int.log 10` of the magnitude (`roundingQuantum_eq_internal`), so its
cost follows the magnitude and not the exponent range of the format.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange

/-- Number of decimal places to remove from the least-quantum grid. -/
def scaleShift (precision : Nat) (scaled : ℚ) : Nat :=
  Nat.log 10 ⌊scaled⌋₊ + 1 - precision

/-- Least quantum retaining the format's precision, before overflow is handled.
Zero selects the least quantum without constructing its radix power. -/
def roundingQuantum (f : Format) (magnitude : ℚ) : Int :=
  if magnitude = 0 then f.minQuantum
  else f.minQuantum + (scaleShift f.precision (magnitude / (10 : ℚ) ^ f.minQuantum) : Int)

/-- `roundingQuantum` from the decimal exponent of the magnitude, without the power of ten of the
least quantum. -/
def Internal.roundingQuantum (f : Format) (magnitude : ℚ) : Int :=
  if 0 < magnitude then
    f.minQuantum + (((Int.log 10 magnitude - f.minQuantum).toNat + 1 - f.precision : Nat) : Int)
  else f.minQuantum

/-- The compiler evaluates `roundingQuantum` from the decimal exponent of the magnitude: the two
definitions are equal. -/
@[csimp] theorem roundingQuantum_eq_internal :
    @roundingQuantum = @Internal.roundingQuantum := by
  funext f x
  have hpow : (0 : ℚ) < (10 : ℚ) ^ f.minQuantum := zpow_pos (by norm_num) _
  have hprecision := f.precision_pos
  unfold roundingQuantum Internal.roundingQuantum scaleShift
  by_cases hx : 0 < x
  · rw [ite_eq_left hx, ite_eq_right hx.ne']
    have hlog := Numerics.RationalBinary.log_div_zpow (K := ℚ) (by norm_num : 1 < 10) hx
      f.minQuantum
    rw [Nat.cast_ofNat] at hlog
    rw [← hlog]
    rcases le_or_gt 1 (x / (10 : ℚ) ^ f.minQuantum) with h1 | h1
    · rw [Int.log_of_one_le_right 10 h1, Int.toNat_natCast]
    · have hneg := (Int.lt_zpow_iff_log_lt (b := 10) (x := 0) (by norm_num)
        (div_pos hx hpow)).mp (by simpa using h1)
      rw [Nat.floor_eq_zero.mpr h1, Nat.log_zero_right, Int.toNat_of_nonpos hneg.le]
  · have hfloor : ⌊x / (10 : ℚ) ^ f.minQuantum⌋₊ = 0 := Nat.floor_eq_zero.mpr
      ((div_nonpos_of_nonpos_of_nonneg (not_lt.mp hx) hpow.le).trans_lt one_pos)
    rw [ite_eq_right hx, hfloor, Nat.log_zero_right]
    split_ifs <;> omega

end FloatLib.Floats.Formats.DecimalInterchange
