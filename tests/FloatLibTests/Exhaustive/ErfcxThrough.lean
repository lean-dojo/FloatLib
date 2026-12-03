/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.ErfThrough

/-!
# The scaled complementary error function of the 8-bit formats

In E4M3, E5M2, E4M3FNUZ and E5M2FNUZ, `erfcx` computed in binary32 and rounded back is
`exp (x²) erfc x` rounded once, at every finite argument from `-9` on. Below `-9` the function
is above the largest binary32 number. The check is exhaustive: for each format Lean's kernel
evaluates `LimitRounding.throughCheckedWhere` at every word whose value is at least `-9`.

This module is in the exhaustive tier of the tests (`FloatLibTests.Exhaustive`), outside the
default target. The default suite checks sixteen words of E4M3 in
`Conformance.BinaryInterchange.Erfcx`.
-/

@[expose] public section

namespace FloatLibTests.Exhaustive.ErfcxThrough

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open Model

/-- The arguments of the check: from `-9` on, where `erfcx` is a binary32 number. -/
def inDomain (q : ℚ) : Bool :=
  decide (-9 ≤ q)

/-! ## The check at every word of the domain -/

/-- `erfcx` through binary32 at every word of E4M3 and of E5M2 in the domain. -/
theorem erfcx_checked :
    LimitRounding.throughCheckedWhere FloatFormat.e4m3 FloatFormat.binary32
        (fun y => erfcxChecked y) inDomain = true ∧
      LimitRounding.throughCheckedWhere FloatFormat.e5m2 FloatFormat.binary32
        (fun y => erfcxChecked y) inDomain = true := by
  decide +kernel

/-- The same at every word of E4M3FNUZ and of E5M2FNUZ in the domain. -/
theorem erfcx_checked_fnuz :
    LimitRounding.throughCheckedWhere FloatFormat.e4m3fnuz FloatFormat.binary32
        (fun y => erfcxChecked y) inDomain = true ∧
      LimitRounding.throughCheckedWhere FloatFormat.e5m2fnuz FloatFormat.binary32
        (fun y => erfcxChecked y) inDomain = true := by
  decide +kernel

/-! ## The statements -/

/-- In E4M3, `erfcx` computed in binary32 and rounded back is `erfcx q` rounded once, at every
finite argument from `-9` on. -/
theorem erfcx_e4m3 {x : Model FloatFormat.e4m3} {q : ℚ} (hq : toRat? x = some q)
    (hdomain : -9 ≤ q) :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.erfcx q) false
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => erfcx y) x) :=
  through_erfcx_roundsTo (by decide) (by decide) (by decide) hq
    (LimitRounding.throughChecked_of_throughCheckedWhere erfcx_checked.1 hq
      (decide_eq_true hdomain))

/-- In E5M2, `erfcx` computed in binary32 and rounded back is `erfcx q` rounded once, at every
finite argument from `-9` on. -/
theorem erfcx_e5m2 {x : Model FloatFormat.e5m2} {q : ℚ} (hq : toRat? x = some q)
    (hdomain : -9 ≤ q) :
    RoundsTo FloatFormat.e5m2 .nearest (FloatLib.Numerics.erfcx q) false
      (through FloatFormat.e5m2 FloatFormat.binary32 (fun y => erfcx y) x) :=
  through_erfcx_roundsTo (by decide) (by decide) (by decide) hq
    (LimitRounding.throughChecked_of_throughCheckedWhere erfcx_checked.2 hq
      (decide_eq_true hdomain))

/-- In E4M3FNUZ, `erfcx` computed in binary32 and rounded back is `erfcx q` rounded once, at
every finite argument from `-9` on. -/
theorem erfcx_e4m3fnuz {x : Model FloatFormat.e4m3fnuz} {q : ℚ} (hq : toRat? x = some q)
    (hdomain : -9 ≤ q) :
    RoundsTo FloatFormat.e4m3fnuz .nearest (FloatLib.Numerics.erfcx q) false
      (through FloatFormat.e4m3fnuz FloatFormat.binary32 (fun y => erfcx y) x) :=
  through_erfcx_roundsTo (by decide) (by decide) (by decide) hq
    (LimitRounding.throughChecked_of_throughCheckedWhere erfcx_checked_fnuz.1 hq
      (decide_eq_true hdomain))

/-- In E5M2FNUZ, `erfcx` computed in binary32 and rounded back is `erfcx q` rounded once, at
every finite argument from `-9` on. -/
theorem erfcx_e5m2fnuz {x : Model FloatFormat.e5m2fnuz} {q : ℚ} (hq : toRat? x = some q)
    (hdomain : -9 ≤ q) :
    RoundsTo FloatFormat.e5m2fnuz .nearest (FloatLib.Numerics.erfcx q) false
      (through FloatFormat.e5m2fnuz FloatFormat.binary32 (fun y => erfcx y) x) :=
  through_erfcx_roundsTo (by decide) (by decide) (by decide) hq
    (LimitRounding.throughChecked_of_throughCheckedWhere erfcx_checked_fnuz.2 hq
      (decide_eq_true hdomain))

-- The theorems rest on the three standard axioms only.
run_cmd do
  for name in [``through_erfcx_roundsTo, ``erfcx_checked, ``erfcx_checked_fnuz, ``erfcx_e4m3,
      ``erfcx_e5m2, ``erfcx_e4m3fnuz, ``erfcx_e5m2fnuz] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Exhaustive.ErfcxThrough
