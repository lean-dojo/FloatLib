/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.BesselThrough

/-!
# The scaled Bessel functions of the 8-bit formats, through binary32

In E4M3, E5M2, E4M3FNUZ and E5M2FNUZ, the scaled functions `exp (-|x|) I_0 x` and
`exp (-|x|) I_1 x` computed in binary32 and rounded back are the real functions rounded once,
at every finite nonzero argument of magnitude at most `128`. For each format and each of the
two orders Lean's kernel evaluates `LimitRounding.throughCheckedWithin` at all the words of that
range. The series of `I_n` has about `|x|` terms, and the kernel takes minutes for one larger
argument.

This module is in the exhaustive tier of the tests (`FloatLibTests.Exhaustive`), outside the
default target. The default suite checks sixteen words of E4M3 in
`Conformance.BinaryInterchange.BesselIe`.
-/

@[expose] public section

namespace FloatLibTests.Exhaustive.BesselIeThrough

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open Model

/-! ## The check at every word of the range -/

/-- The orders zero and one through binary32 at every word of E4M3 in the range. -/
theorem besselIe_checked_e4m3 :
    ∀ order ∈ [0, 1], LimitRounding.throughCheckedWithin FloatFormat.e4m3 FloatFormat.binary32
      (fun y => besselIeChecked order y) 128 = true := by
  decide +kernel

/-- The orders zero and one through binary32 at every word of E5M2 in the range. -/
theorem besselIe_checked_e5m2 :
    ∀ order ∈ [0, 1], LimitRounding.throughCheckedWithin FloatFormat.e5m2 FloatFormat.binary32
      (fun y => besselIeChecked order y) 128 = true := by
  decide +kernel

/-- The orders zero and one through binary32 at every word of E4M3FNUZ in the range. -/
theorem besselIe_checked_e4m3fnuz :
    ∀ order ∈ [0, 1],
      LimitRounding.throughCheckedWithin FloatFormat.e4m3fnuz FloatFormat.binary32
        (fun y => besselIeChecked order y) 128 = true := by
  decide +kernel

/-- The orders zero and one through binary32 at every word of E5M2FNUZ in the range. -/
theorem besselIe_checked_e5m2fnuz :
    ∀ order ∈ [0, 1],
      LimitRounding.throughCheckedWithin FloatFormat.e5m2fnuz FloatFormat.binary32
        (fun y => besselIeChecked order y) 128 = true := by
  decide +kernel

/-! ## The statements -/

/-- In E4M3, the scaled functions of the orders zero and one computed in binary32 and rounded
back are `exp (-|q|) I_n q` rounded once, at every finite nonzero argument of magnitude at most
`128`. -/
theorem besselIe_e4m3 {order : ℕ} (horder : order ∈ [0, 1]) {x : Model FloatFormat.e4m3}
    {q : ℚ} (hq : toRat? x = some q) (hne : q ≠ 0) (hbound : |q| ≤ 128) :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.besselIe order q)
      (decide (q < 0) && decide (order % 2 = 1))
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => besselIe order y) x) :=
  through_besselIe_roundsTo (by decide) (by decide) (by decide) order hq hne
    (LimitRounding.throughChecked_of_throughCheckedWithin (besselIe_checked_e4m3 order horder)
      hq hne hbound)

/-- In E5M2, the scaled functions of the orders zero and one computed in binary32 and rounded
back are `exp (-|q|) I_n q` rounded once, at every finite nonzero argument of magnitude at most
`128`. -/
theorem besselIe_e5m2 {order : ℕ} (horder : order ∈ [0, 1]) {x : Model FloatFormat.e5m2}
    {q : ℚ} (hq : toRat? x = some q) (hne : q ≠ 0) (hbound : |q| ≤ 128) :
    RoundsTo FloatFormat.e5m2 .nearest (FloatLib.Numerics.besselIe order q)
      (decide (q < 0) && decide (order % 2 = 1))
      (through FloatFormat.e5m2 FloatFormat.binary32 (fun y => besselIe order y) x) :=
  through_besselIe_roundsTo (by decide) (by decide) (by decide) order hq hne
    (LimitRounding.throughChecked_of_throughCheckedWithin (besselIe_checked_e5m2 order horder)
      hq hne hbound)

/-- In E4M3FNUZ, the scaled functions of the orders zero and one computed in binary32 and
rounded back are `exp (-|q|) I_n q` rounded once, at every finite nonzero argument of magnitude
at most `128`. -/
theorem besselIe_e4m3fnuz {order : ℕ} (horder : order ∈ [0, 1])
    {x : Model FloatFormat.e4m3fnuz} {q : ℚ} (hq : toRat? x = some q) (hne : q ≠ 0)
    (hbound : |q| ≤ 128) :
    RoundsTo FloatFormat.e4m3fnuz .nearest (FloatLib.Numerics.besselIe order q)
      (decide (q < 0) && decide (order % 2 = 1))
      (through FloatFormat.e4m3fnuz FloatFormat.binary32 (fun y => besselIe order y) x) :=
  through_besselIe_roundsTo (by decide) (by decide) (by decide) order hq hne
    (LimitRounding.throughChecked_of_throughCheckedWithin
      (besselIe_checked_e4m3fnuz order horder) hq hne hbound)

/-- In E5M2FNUZ, the scaled functions of the orders zero and one computed in binary32 and
rounded back are `exp (-|q|) I_n q` rounded once, at every finite nonzero argument of magnitude
at most `128`. -/
theorem besselIe_e5m2fnuz {order : ℕ} (horder : order ∈ [0, 1])
    {x : Model FloatFormat.e5m2fnuz} {q : ℚ} (hq : toRat? x = some q) (hne : q ≠ 0)
    (hbound : |q| ≤ 128) :
    RoundsTo FloatFormat.e5m2fnuz .nearest (FloatLib.Numerics.besselIe order q)
      (decide (q < 0) && decide (order % 2 = 1))
      (through FloatFormat.e5m2fnuz FloatFormat.binary32 (fun y => besselIe order y) x) :=
  through_besselIe_roundsTo (by decide) (by decide) (by decide) order hq hne
    (LimitRounding.throughChecked_of_throughCheckedWithin
      (besselIe_checked_e5m2fnuz order horder) hq hne hbound)

-- The theorems rest on the three standard axioms only.
run_cmd do
  for name in [``through_besselIe_roundsTo, ``besselIe_checked_e4m3, ``besselIe_checked_e5m2,
      ``besselIe_checked_e4m3fnuz, ``besselIe_checked_e5m2fnuz, ``besselIe_e4m3,
      ``besselIe_e5m2, ``besselIe_e4m3fnuz, ``besselIe_e5m2fnuz] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Exhaustive.BesselIeThrough
