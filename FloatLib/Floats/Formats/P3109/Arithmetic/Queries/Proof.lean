/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.P3109.Arithmetic.Queries.Classification -- shake: keep (public reexport)

/-!
# P3109 classification and adjacency facts

For each valid descriptor, positive finite magnitude codes decode in strictly increasing order.
Code one therefore denotes the least positive magnitude, and no magnitude code decodes to a
value strictly between those of consecutive codes. This also holds at precision one, where
there are no positive subnormal codes.

Two imported facets do most of the work. The classification facet connects all eight value
queries to exact decoding and order, and the neighbor facet proves immediate adjacency and the
absence of a neighbor at either endpoint, infinite endpoints included. What this file adds is the
least positive magnitude, adjacency of magnitude codes, and the split of finite values into normal
and subnormal cases.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§3.1, 4.13 and 4.16.
-/

@[expose] public section

open FloatLib.Numerics

namespace FloatLib.Floats.Formats.P3109.Format

/-- Code one denotes a value no larger than the decoding of any positive magnitude code. -/
theorem minPositive_le_decodePositiveFinite (format : Format) (bits : Nat) (hbits : 0 < bits) :
    (format.decodePositiveFinite 1).toRat ≤ (format.decodePositiveFinite bits).toRat :=
  format.decodePositiveFinite_strictMono.monotone hbits

/-- No magnitude code decodes strictly between the values of codes `bits` and `bits + 1`. -/
theorem no_decodePositiveFinite_between (format : Format) (bits candidate : Nat) :
    ¬ ((format.decodePositiveFinite bits).toRat <
        (format.decodePositiveFinite candidate).toRat ∧
      (format.decodePositiveFinite candidate).toRat <
        (format.decodePositiveFinite (bits + 1)).toRat) := by
  rw [format.decodePositiveFinite_strictMono.lt_iff_lt,
    format.decodePositiveFinite_strictMono.lt_iff_lt]
  omega

/-- Precision one leaves no strictly positive subnormal magnitude code. -/
theorem no_subnormal_of_precision_eq_one (format : Format) (hprecision : format.precision = 1)
    (bits : Nat) :
    ¬ (0 < bits ∧ bits < 2 ^ format.trailingBits) := by
  simp only [trailingBits, hprecision, tsub_self, pow_zero, Order.lt_one_iff, not_and]
  omega

/-- The maximum-subnormal query returns the single NaN at precision one. -/
theorem maxSubnormalOf_eq_nan (format : Format) (hprecision : format.precision = 1) :
    format.MaxSubnormalOf = ExecFloat.P3109.nan := by
  simp [MaxSubnormalOf, hprecision]

end FloatLib.Floats.Formats.P3109.Format

namespace FloatLib.Floats.ExecFloat.P3109

open Formats.P3109

variable {format : Format}

/-- A normal value is finite. -/
theorem isFinite_of_isNormal (value : ExecFloat.P3109 format)
    (h : value.IsNormal = true) : value.IsFinite = true := by
  simp only [IsNormal, Bool.and_eq_true] at h
  exact h.1

/-- A subnormal value is finite. -/
theorem isFinite_of_isSubnormal (value : ExecFloat.P3109 format)
    (h : value.IsSubnormal = true) : value.IsFinite = true := by
  simp only [IsSubnormal, Bool.and_eq_true] at h
  exact h.1.1

/-- Normal and subnormal classifications are disjoint. -/
theorem not_isNormal_and_isSubnormal (value : ExecFloat.P3109 format) :
    ¬ (value.IsNormal = true ∧ value.IsSubnormal = true) := by
  simp only [IsNormal, IsSubnormal, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Every nonzero finite magnitude code is classified as either normal or subnormal. -/
theorem isNormal_or_isSubnormal (value : ExecFloat.P3109 format)
    (hfinite : value.IsFinite = true) (hpositive : 0 < value.magnitudeBits) :
    value.IsNormal = true ∨ value.IsSubnormal = true := by
  simp only [IsNormal, IsSubnormal, hfinite, Bool.true_and, decide_eq_true_eq,
    Bool.and_eq_true]
  omega

/-- Precision-one formats classify no value as subnormal. -/
theorem isSubnormal_eq_false_of_precision_eq_one (value : ExecFloat.P3109 format)
    (hprecision : format.precision = 1) : value.IsSubnormal = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [IsSubnormal, Bool.and_eq_true, decide_eq_true_eq] at h
  exact format.no_subnormal_of_precision_eq_one hprecision _ ⟨h.1.2, h.2⟩

/-- The upper neighbor of NaN is NaN. -/
theorem nextGreaterThan_of_isNaN (value : ExecFloat.P3109 format)
    (h : value.IsNaN = true) : value.NextGreaterThan = nan := by
  simp [NextGreaterThan, h]

/-- The lower neighbor of NaN is NaN. -/
theorem nextLessThan_of_isNaN (value : ExecFloat.P3109 format)
    (h : value.IsNaN = true) : value.NextLessThan = nan := by
  simp [NextLessThan, h]

/-- Interior nonnegative codes advance by one under the upper-neighbor operation. -/
theorem nextGreaterThan_of_nonnegative (value : ExecFloat.P3109 format)
    (hnan : value.IsNaN = false) (hsign : value.IsSignMinus = false)
    (hend : value.toNatBits ≠ format.positiveInfinityBits) :
    value.NextGreaterThan = ofNatBits (value.toNatBits + 1) := by
  simp [NextGreaterThan, hnan, hsign, hend]

/-- Positive codes descend by one under the lower-neighbor operation. -/
theorem nextLessThan_of_positive (value : ExecFloat.P3109 format)
    (hnan : value.IsNaN = false) (hzero : value.IsZero = false)
    (hsign : value.IsSignMinus = false) :
    value.NextLessThan = ofNatBits (value.toNatBits - 1) := by
  simp [NextLessThan, hnan, hzero, hsign]

end FloatLib.Floats.ExecFloat.P3109
