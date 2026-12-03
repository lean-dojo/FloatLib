/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.ErfThrough

/-!
# The normal distribution function of the 8-bit formats, through binary32, at every word

In E4M3, E5M2, E4M3FNUZ and E5M2FNUZ, `ndtr` computed in binary32 and rounded back is
`Numerics.ndtr` rounded once, at every finite argument. For each format Lean's kernel evaluates
`Model.throughCheckedFailures` at all 256 words: the list is empty, so at each word the binary32
result has a true flag, and every finite binary32 result passes the single-rounding check. The
result of a finite argument is finite.

* The four checks.
* The statements they give: the contract of one rounding of `Numerics.ndtr q`.

This module is in the exhaustive tier of the tests (`FloatLibTests.Exhaustive`), outside the
default target. The default suite checks sixteen words of E4M3 in
`Conformance.BinaryInterchange.ErfThrough`.
-/

@[expose] public section

namespace FloatLibTests.Exhaustive.NdtrThrough

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open Model

/-! ## The check at every word -/

/-- `ndtr` through binary32 at every word of E4M3: a true flag, and every finite result passes
the single-rounding check. -/
theorem ndtr_failures_e4m3 :
    throughCheckedFailures FloatFormat.e4m3 FloatFormat.binary32
      (fun y => ndtrChecked y) = [] := by
  decide +kernel

/-- `ndtr` through binary32 at every word of E5M2: a true flag, and every finite result passes
the single-rounding check. -/
theorem ndtr_failures_e5m2 :
    throughCheckedFailures FloatFormat.e5m2 FloatFormat.binary32
      (fun y => ndtrChecked y) = [] := by
  decide +kernel

/-- `ndtr` through binary32 at every word of E4M3FNUZ: a true flag, and every finite result passes
the single-rounding check. -/
theorem ndtr_failures_e4m3fnuz :
    throughCheckedFailures FloatFormat.e4m3fnuz FloatFormat.binary32
      (fun y => ndtrChecked y) = [] := by
  decide +kernel

/-- `ndtr` through binary32 at every word of E5M2FNUZ: a true flag, and every finite result passes
the single-rounding check. -/
theorem ndtr_failures_e5m2fnuz :
    throughCheckedFailures FloatFormat.e5m2fnuz FloatFormat.binary32
      (fun y => ndtrChecked y) = [] := by
  decide +kernel

/-! ## The statements -/

/-- In E4M3, `ndtr` computed in binary32 and rounded back is `ndtr q` rounded once, at every
finite argument. -/
theorem ndtr_e4m3 {x : Model FloatFormat.e4m3} {q : ℚ} (hq : toRat? x = some q) :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.ndtr q) false
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => ndtr y) x) :=
  through_ndtr_roundsTo (by decide) (by decide) (by decide) hq
    (by rw [ndtr_failures_e4m3]; exact List.not_mem_nil)

/-- In E5M2, `ndtr` computed in binary32 and rounded back is `ndtr q` rounded once, at every
finite argument. -/
theorem ndtr_e5m2 {x : Model FloatFormat.e5m2} {q : ℚ} (hq : toRat? x = some q) :
    RoundsTo FloatFormat.e5m2 .nearest (FloatLib.Numerics.ndtr q) false
      (through FloatFormat.e5m2 FloatFormat.binary32 (fun y => ndtr y) x) :=
  through_ndtr_roundsTo (by decide) (by decide) (by decide) hq
    (by rw [ndtr_failures_e5m2]; exact List.not_mem_nil)

/-- In E4M3FNUZ, `ndtr` computed in binary32 and rounded back is `ndtr q` rounded once, at every
finite argument. -/
theorem ndtr_e4m3fnuz {x : Model FloatFormat.e4m3fnuz} {q : ℚ} (hq : toRat? x = some q) :
    RoundsTo FloatFormat.e4m3fnuz .nearest (FloatLib.Numerics.ndtr q) false
      (through FloatFormat.e4m3fnuz FloatFormat.binary32 (fun y => ndtr y) x) :=
  through_ndtr_roundsTo (by decide) (by decide) (by decide) hq
    (by rw [ndtr_failures_e4m3fnuz]; exact List.not_mem_nil)

/-- In E5M2FNUZ, `ndtr` computed in binary32 and rounded back is `ndtr q` rounded once, at every
finite argument. -/
theorem ndtr_e5m2fnuz {x : Model FloatFormat.e5m2fnuz} {q : ℚ} (hq : toRat? x = some q) :
    RoundsTo FloatFormat.e5m2fnuz .nearest (FloatLib.Numerics.ndtr q) false
      (through FloatFormat.e5m2fnuz FloatFormat.binary32 (fun y => ndtr y) x) :=
  through_ndtr_roundsTo (by decide) (by decide) (by decide) hq
    (by rw [ndtr_failures_e5m2fnuz]; exact List.not_mem_nil)

-- The theorems rest on the three standard axioms only.
run_cmd do
  for name in [``through_ndtr_roundsTo, ``ndtr_failures_e4m3, ``ndtr_failures_e5m2,
      ``ndtr_failures_e4m3fnuz, ``ndtr_failures_e5m2fnuz, ``ndtr_e4m3, ``ndtr_e5m2,
      ``ndtr_e4m3fnuz, ``ndtr_e5m2fnuz] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Exhaustive.NdtrThrough
