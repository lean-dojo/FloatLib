/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Proof
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.NonNaN

/-!
# Which casts are NaNs

A cast into a destination with NaNs keeps a NaN a NaN, for every source descriptor and every
rounding direction.

* `isNaN_cast_of_isNaN`: the cast of a NaN is a NaN in every destination that has one, which is
  every encoding but `finite`.
* `isNaN_cast_eq_false`: into an IEEE destination, the cast of a number is no NaN. A finite value
  rounds to a number or overflows to an infinity or to the largest finite value, and an infinity
  stays one.
* `isNaN_cast`: so into an IEEE destination the cast is a NaN exactly when its operand is.

The second statement is about IEEE destinations: a `finiteMaxNaN` destination delivers its NaN on
overflow.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

variable {src dst : FloatFormat}

/--
**The cast of a NaN is a NaN**, in every rounding direction, in a destination that has NaNs.
-/
theorem isNaN_cast_of_isNaN (hdst : dst.encoding ≠ .finite) {x : Model src}
    (hx : isNaN x = true) (mode : IEEERoundingMode := .nearest) :
    isNaN (cast src dst x mode) = true := by
  rw [cast_of_isNaN x hx mode]
  exact isNaN_propagatedNaN dst _ _ hdst

/-- The nearest-even cast of a number into an IEEE format is no NaN. -/
private theorem isNaN_nearest_cast_eq_false (hdst : dst.isIEEE = true) (x : Model src)
    (hx : isNaN x = false) : isNaN (Internal.Nearest.cast src dst x) = false := by
  unfold Internal.Nearest.cast
  simp only [hx, Bool.false_eq_true, ↓reduceDIte]
  split_ifs with hinf h hexp hbias henc hfrac
  · cases signBit x <;> simp [nativeOverflow_eq_signedInf_of_isIEEE dst hdst]
  · subst h; simpa using hx
  · exact isNaN_eq_false_of_isFinite_eq_true _ (isFinite_widenExact x hexp hbias henc hfrac
      (isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false x hx (by simpa using hinf)))
  all_goals exact isNaN_roundDyadic_eq_false dst _ hdst

/--
**The cast of a number into an IEEE format is no NaN**, in every rounding direction: a finite
value rounds to a number or to an infinity, and an infinity stays an infinity.
-/
theorem isNaN_cast_eq_false (hdst : dst.isIEEE = true) (x : Model src) (hx : isNaN x = false)
    (mode : IEEERoundingMode := .nearest) : isNaN (cast src dst x mode) = false := by
  have hnearest := isNaN_nearest_cast_eq_false hdst x hx
  cases mode
  · exact hnearest
  all_goals
    simp only [cast, Internal.Directed.cast, hx, Bool.false_eq_true, ↓reduceDIte]
    split_ifs with hinf h hexp hbias henc hfrac
    · exact hnearest
    · subst h; simpa using hx
    · exact isNaN_eq_false_of_isFinite_eq_true _ (isFinite_widenExact x hexp hbias henc hfrac
        (isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false x hx (by simpa using hinf)))
    all_goals exact Internal.Directed.isNaN_roundDyadic_eq_false dst _ _ hdst

/--
**Into an IEEE format, a cast is a NaN exactly when its operand is**, in every rounding
direction.
-/
theorem isNaN_cast (hdst : dst.isIEEE = true) (x : Model src)
    (mode : IEEERoundingMode := .nearest) : isNaN (cast src dst x mode) = isNaN x := by
  cases hx : isNaN x
  · exact isNaN_cast_eq_false hdst x hx mode
  · exact isNaN_cast_of_isNaN
      (by simp [FloatFormat.encoding_eq_ieee_of_isIEEE dst hdst]) hx mode

end Model
end FloatLib.Floats.Formats.BinaryInterchange
