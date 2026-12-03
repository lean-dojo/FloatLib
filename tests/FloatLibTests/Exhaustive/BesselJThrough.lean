/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.BesselThrough

/-!
# The Bessel functions `J_0` and `J_1` of the 8-bit formats, through a wider format

In E4M3, E5M2, E4M3FNUZ and E5M2FNUZ, `J_0` and `J_1` computed in a wider format and
rounded back are the real functions rounded once, at every finite nonzero argument
of magnitude at most `1024`. For each function and format Lean's kernel
evaluates `LimitRounding.throughCheckedWithin` at all the words of that range: at each of them
the wide result is certified and finite, and it passes the single-rounding check.

The wider format is binary32, except for `J_1` in E5M2 and E5M2FNUZ, where it is binary64. At a
small subnormal argument `x` of those formats `J_1 x` is next to `x / 2`, which can be halfway
between two words, and then a rounding to binary32 followed by one to the narrow format can
differ from one rounding. The word `3` of E5M2 in `Conformance.BinaryInterchange.Bessel` is such
a case.

* The eight checks, one for each order and format.
* The statements they give: the contract of one rounding of `Numerics.besselJ n q`.

This module is in the exhaustive tier of the tests (`FloatLibTests.Exhaustive`), outside the
default target. The default suite checks sixteen words of E4M3 in
`Conformance.BinaryInterchange.Bessel`.
-/

@[expose] public section

namespace FloatLibTests.Exhaustive.BesselJThrough

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open Model

/-! ## The check at every word of the range -/

/-- `J_0` through binary32 at every word of E4M3 in the range. -/
theorem besselJ0_checked_e4m3 :
    LimitRounding.throughCheckedWithin FloatFormat.e4m3 FloatFormat.binary32
      (fun y => besselJChecked 0 y) 1024 = true := by
  decide +kernel

/-- `J_0` through binary32 at every word of E5M2 in the range. -/
theorem besselJ0_checked_e5m2 :
    LimitRounding.throughCheckedWithin FloatFormat.e5m2 FloatFormat.binary32
      (fun y => besselJChecked 0 y) 1024 = true := by
  decide +kernel

/-- `J_0` through binary32 at every word of E4M3FNUZ in the range. -/
theorem besselJ0_checked_e4m3fnuz :
    LimitRounding.throughCheckedWithin FloatFormat.e4m3fnuz FloatFormat.binary32
      (fun y => besselJChecked 0 y) 1024 = true := by
  decide +kernel

/-- `J_0` through binary32 at every word of E5M2FNUZ in the range. -/
theorem besselJ0_checked_e5m2fnuz :
    LimitRounding.throughCheckedWithin FloatFormat.e5m2fnuz FloatFormat.binary32
      (fun y => besselJChecked 0 y) 1024 = true := by
  decide +kernel

/-- `J_1` through binary32 at every word of E4M3 in the range. -/
theorem besselJ1_checked_e4m3 :
    LimitRounding.throughCheckedWithin FloatFormat.e4m3 FloatFormat.binary32
      (fun y => besselJChecked 1 y) 1024 = true := by
  decide +kernel

/-- `J_1` through binary64 at every word of E5M2 in the range. -/
theorem besselJ1_checked_e5m2 :
    LimitRounding.throughCheckedWithin FloatFormat.e5m2 FloatFormat.binary64
      (fun y => besselJChecked 1 y) 1024 = true := by
  decide +kernel

/-- `J_1` through binary32 at every word of E4M3FNUZ in the range. -/
theorem besselJ1_checked_e4m3fnuz :
    LimitRounding.throughCheckedWithin FloatFormat.e4m3fnuz FloatFormat.binary32
      (fun y => besselJChecked 1 y) 1024 = true := by
  decide +kernel

/-- `J_1` through binary64 at every word of E5M2FNUZ in the range. -/
theorem besselJ1_checked_e5m2fnuz :
    LimitRounding.throughCheckedWithin FloatFormat.e5m2fnuz FloatFormat.binary64
      (fun y => besselJChecked 1 y) 1024 = true := by
  decide +kernel

/-! ## The functions of the 8-bit formats -/

/-- In E4M3, `J_0` computed in binary32 and rounded back is `J_0 q` rounded once, at
every finite nonzero argument of magnitude at most `1024`. -/
theorem besselJ0_e4m3 {x : Model FloatFormat.e4m3} {q : ℚ} (hq : toRat? x = some q)
    (hne : q ≠ 0) (hbound : |q| ≤ 1024) :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.besselJ 0 q)
      (decide (FloatLib.Numerics.besselJ 0 q < 0))
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => besselJ 0 y) x) :=
  through_besselJ_roundsTo (by decide) (by decide) (by decide) 0 hq hne
    (LimitRounding.throughChecked_of_throughCheckedWithin besselJ0_checked_e4m3 hq hne hbound)

/-- In E5M2, `J_0` computed in binary32 and rounded back is `J_0 q` rounded once, at
every finite nonzero argument of magnitude at most `1024`. -/
theorem besselJ0_e5m2 {x : Model FloatFormat.e5m2} {q : ℚ} (hq : toRat? x = some q)
    (hne : q ≠ 0) (hbound : |q| ≤ 1024) :
    RoundsTo FloatFormat.e5m2 .nearest (FloatLib.Numerics.besselJ 0 q)
      (decide (FloatLib.Numerics.besselJ 0 q < 0))
      (through FloatFormat.e5m2 FloatFormat.binary32 (fun y => besselJ 0 y) x) :=
  through_besselJ_roundsTo (by decide) (by decide) (by decide) 0 hq hne
    (LimitRounding.throughChecked_of_throughCheckedWithin besselJ0_checked_e5m2 hq hne hbound)

/-- In E4M3FNUZ, `J_0` computed in binary32 and rounded back is `J_0 q` rounded once, at
every finite nonzero argument of magnitude at most `1024`. -/
theorem besselJ0_e4m3fnuz {x : Model FloatFormat.e4m3fnuz} {q : ℚ} (hq : toRat? x = some q)
    (hne : q ≠ 0) (hbound : |q| ≤ 1024) :
    RoundsTo FloatFormat.e4m3fnuz .nearest (FloatLib.Numerics.besselJ 0 q)
      (decide (FloatLib.Numerics.besselJ 0 q < 0))
      (through FloatFormat.e4m3fnuz FloatFormat.binary32 (fun y => besselJ 0 y) x) :=
  through_besselJ_roundsTo (by decide) (by decide) (by decide) 0 hq hne
    (LimitRounding.throughChecked_of_throughCheckedWithin besselJ0_checked_e4m3fnuz hq hne hbound)

/-- In E5M2FNUZ, `J_0` computed in binary32 and rounded back is `J_0 q` rounded once, at
every finite nonzero argument of magnitude at most `1024`. -/
theorem besselJ0_e5m2fnuz {x : Model FloatFormat.e5m2fnuz} {q : ℚ} (hq : toRat? x = some q)
    (hne : q ≠ 0) (hbound : |q| ≤ 1024) :
    RoundsTo FloatFormat.e5m2fnuz .nearest (FloatLib.Numerics.besselJ 0 q)
      (decide (FloatLib.Numerics.besselJ 0 q < 0))
      (through FloatFormat.e5m2fnuz FloatFormat.binary32 (fun y => besselJ 0 y) x) :=
  through_besselJ_roundsTo (by decide) (by decide) (by decide) 0 hq hne
    (LimitRounding.throughChecked_of_throughCheckedWithin besselJ0_checked_e5m2fnuz hq hne hbound)

/-- In E4M3, `J_1` computed in binary32 and rounded back is `J_1 q` rounded once, at
every finite nonzero argument of magnitude at most `1024`. -/
theorem besselJ1_e4m3 {x : Model FloatFormat.e4m3} {q : ℚ} (hq : toRat? x = some q)
    (hne : q ≠ 0) (hbound : |q| ≤ 1024) :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.besselJ 1 q)
      (decide (FloatLib.Numerics.besselJ 1 q < 0))
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => besselJ 1 y) x) :=
  through_besselJ_roundsTo (by decide) (by decide) (by decide) 1 hq hne
    (LimitRounding.throughChecked_of_throughCheckedWithin besselJ1_checked_e4m3 hq hne hbound)

/-- In E5M2, `J_1` computed in binary64 and rounded back is `J_1 q` rounded once, at
every finite nonzero argument of magnitude at most `1024`. -/
theorem besselJ1_e5m2 {x : Model FloatFormat.e5m2} {q : ℚ} (hq : toRat? x = some q)
    (hne : q ≠ 0) (hbound : |q| ≤ 1024) :
    RoundsTo FloatFormat.e5m2 .nearest (FloatLib.Numerics.besselJ 1 q)
      (decide (FloatLib.Numerics.besselJ 1 q < 0))
      (through FloatFormat.e5m2 FloatFormat.binary64 (fun y => besselJ 1 y) x) :=
  through_besselJ_roundsTo (by decide) (by decide) (by decide) 1 hq hne
    (LimitRounding.throughChecked_of_throughCheckedWithin besselJ1_checked_e5m2 hq hne hbound)

/-- In E4M3FNUZ, `J_1` computed in binary32 and rounded back is `J_1 q` rounded once, at
every finite nonzero argument of magnitude at most `1024`. -/
theorem besselJ1_e4m3fnuz {x : Model FloatFormat.e4m3fnuz} {q : ℚ} (hq : toRat? x = some q)
    (hne : q ≠ 0) (hbound : |q| ≤ 1024) :
    RoundsTo FloatFormat.e4m3fnuz .nearest (FloatLib.Numerics.besselJ 1 q)
      (decide (FloatLib.Numerics.besselJ 1 q < 0))
      (through FloatFormat.e4m3fnuz FloatFormat.binary32 (fun y => besselJ 1 y) x) :=
  through_besselJ_roundsTo (by decide) (by decide) (by decide) 1 hq hne
    (LimitRounding.throughChecked_of_throughCheckedWithin besselJ1_checked_e4m3fnuz hq hne hbound)

/-- In E5M2FNUZ, `J_1` computed in binary64 and rounded back is `J_1 q` rounded once, at
every finite nonzero argument of magnitude at most `1024`. -/
theorem besselJ1_e5m2fnuz {x : Model FloatFormat.e5m2fnuz} {q : ℚ} (hq : toRat? x = some q)
    (hne : q ≠ 0) (hbound : |q| ≤ 1024) :
    RoundsTo FloatFormat.e5m2fnuz .nearest (FloatLib.Numerics.besselJ 1 q)
      (decide (FloatLib.Numerics.besselJ 1 q < 0))
      (through FloatFormat.e5m2fnuz FloatFormat.binary64 (fun y => besselJ 1 y) x) :=
  through_besselJ_roundsTo (by decide) (by decide) (by decide) 1 hq hne
    (LimitRounding.throughChecked_of_throughCheckedWithin besselJ1_checked_e5m2fnuz hq hne hbound)

-- The theorems rest on the three standard axioms only.
run_cmd do
  for name in [``through_besselJ_roundsTo,
      ``besselJ0_checked_e4m3, ``besselJ0_e4m3, ``besselJ0_checked_e5m2, ``besselJ0_e5m2,
      ``besselJ0_checked_e4m3fnuz, ``besselJ0_e4m3fnuz, ``besselJ0_checked_e5m2fnuz,
      ``besselJ0_e5m2fnuz, ``besselJ1_checked_e4m3, ``besselJ1_e4m3, ``besselJ1_checked_e5m2,
      ``besselJ1_e5m2, ``besselJ1_checked_e4m3fnuz, ``besselJ1_e4m3fnuz,
      ``besselJ1_checked_e5m2fnuz, ``besselJ1_e5m2fnuz] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Exhaustive.BesselJThrough
