/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Model.RealSemantics
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Policy.Proof

import FloatLib.Floats.Formats.BinaryInterchange.Operations.Classification.Semantics

/-!
# Input flushing of subnormal operands

Many processors can replace a subnormal *operand* by the zero of its sign before an operation:
x86 DAZ ("denormals are zero"), the Arm FZ mode and the flush-to-zero variants of GPU instructions.
On a `Model` word this replacement is `Policy.applyUnderflow fmt .flushToZero`, the same function
that flushes a subnormal *result*, so the library gives it no second name.

`Policy.abs_toReal_applyUnderflow_flushToZero_sub_lt` bounds the error that input flushing
introduces in one operand, for every format: less than the smallest normal magnitude. An error
analysis of an operation with flushed inputs adds this operand error to the operation's own
rounding error.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model.Policy

open FloatLib.Numerics

/--
Flushing a subnormal to zero moves its real value by less than the smallest normal magnitude
`2 ^ minNormalExponent`, for every format and every encoding.

This is the operand error of input flushing (denormals are zero): an operation that flushes its
subnormal operands computes on operands that each differ from the given ones by less than
`2 ^ minNormalExponent`. A normal, zero, infinite or NaN operand is unchanged
(`applyUnderflow_flush_of_not_subnormal`).
-/
theorem abs_toReal_applyUnderflow_flushToZero_sub_lt (fmt : FloatFormat) (x : Model fmt) :
    |toReal (applyUnderflow fmt .flushToZero x) - toReal x| <
      (2 : ℝ) ^ fmt.minNormalExponent := by
  cases hx : isSubnormal x
  · rw [applyUnderflow_flush_of_not_subnormal fmt x hx, sub_self, abs_zero]
    exact zpow_pos (by norm_num) _
  · rw [applyUnderflow_flush_of_subnormal fmt x hx, toReal_zero, zero_sub, abs_neg]
    exact ((isSubnormal_iff_abs_toReal x).mp hx).2.2

end FloatLib.Floats.Formats.BinaryInterchange.Model.Policy
