/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.GammaThrough

/-!
# The polygamma functions of the 8-bit formats

In E4M3, E5M2, E4M3FNUZ and E5M2FNUZ, the trigamma function `ψ'` and the tetragamma function
`ψ''` computed in binary32 and rounded back are the real functions rounded once, at every finite
argument that is not zero or a negative integer. The check is exhaustive: for each format and
each of the two orders Lean's kernel evaluates `LimitRounding.throughCheckedWhere` at every word
whose value is not a pole. The statement at one word, `through_polygamma_roundsTo`, holds at
every order.

This module is in the exhaustive tier of the tests (`FloatLibTests.Exhaustive`), outside the
default target. The default suite checks sixteen words of E4M3 in
`Conformance.BinaryInterchange.Polygamma`.
-/

@[expose] public section

namespace FloatLibTests.Exhaustive.PolygammaThrough

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open Model

/-- The arguments of the check: not zero and not a negative integer. -/
def notPole (q : ℚ) : Bool :=
  decide ¬(q ≤ 0 ∧ q.den = 1)

/-! ## The check at every word that is not a pole -/

/-- `ψ'` and `ψ''` through binary32 at every word of E4M3 that is not a pole. -/
theorem polygamma_checked_e4m3 :
    ∀ order ∈ [1, 2], LimitRounding.throughCheckedWhere FloatFormat.e4m3 FloatFormat.binary32
      (fun y => polygammaChecked order y) notPole = true := by
  decide +kernel

/-- `ψ'` and `ψ''` through binary32 at every word of E5M2 that is not a pole. -/
theorem polygamma_checked_e5m2 :
    ∀ order ∈ [1, 2], LimitRounding.throughCheckedWhere FloatFormat.e5m2 FloatFormat.binary32
      (fun y => polygammaChecked order y) notPole = true := by
  decide +kernel

/-- `ψ'` and `ψ''` through binary32 at every word of E4M3FNUZ that is not a pole. -/
theorem polygamma_checked_e4m3fnuz :
    ∀ order ∈ [1, 2],
      LimitRounding.throughCheckedWhere FloatFormat.e4m3fnuz FloatFormat.binary32
        (fun y => polygammaChecked order y) notPole = true := by
  decide +kernel

/-- `ψ'` and `ψ''` through binary32 at every word of E5M2FNUZ that is not a pole. -/
theorem polygamma_checked_e5m2fnuz :
    ∀ order ∈ [1, 2],
      LimitRounding.throughCheckedWhere FloatFormat.e5m2fnuz FloatFormat.binary32
        (fun y => polygammaChecked order y) notPole = true := by
  decide +kernel

/-! ## The statements -/

/-- In E4M3, `ψ'` and `ψ''` computed in binary32 and rounded back are `ψ⁽ⁿ⁾ q` rounded once, at
every finite argument that is not zero or a negative integer. -/
theorem polygamma_e4m3 {order : ℕ} (horder : order ∈ [1, 2]) {x : Model FloatFormat.e4m3}
    {q : ℚ} (hq : toRat? x = some q) (hpole : ∀ m : ℕ, q ≠ -(m : ℚ)) :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.polygamma order q)
      (decide (FloatLib.Numerics.polygamma order q < 0))
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => polygamma order y) x) :=
  through_polygamma_roundsTo order (by decide) (by decide) (by decide) hq hpole
    (LimitRounding.throughChecked_of_throughCheckedWhere (polygamma_checked_e4m3 order horder)
      hq (decide_eq_true (not_pole_of_ne_neg_natCast hpole)))

/-- In E5M2, `ψ'` and `ψ''` computed in binary32 and rounded back are `ψ⁽ⁿ⁾ q` rounded once, at
every finite argument that is not zero or a negative integer. -/
theorem polygamma_e5m2 {order : ℕ} (horder : order ∈ [1, 2]) {x : Model FloatFormat.e5m2}
    {q : ℚ} (hq : toRat? x = some q) (hpole : ∀ m : ℕ, q ≠ -(m : ℚ)) :
    RoundsTo FloatFormat.e5m2 .nearest (FloatLib.Numerics.polygamma order q)
      (decide (FloatLib.Numerics.polygamma order q < 0))
      (through FloatFormat.e5m2 FloatFormat.binary32 (fun y => polygamma order y) x) :=
  through_polygamma_roundsTo order (by decide) (by decide) (by decide) hq hpole
    (LimitRounding.throughChecked_of_throughCheckedWhere (polygamma_checked_e5m2 order horder)
      hq (decide_eq_true (not_pole_of_ne_neg_natCast hpole)))

/-- In E4M3FNUZ, `ψ'` and `ψ''` computed in binary32 and rounded back are `ψ⁽ⁿ⁾ q` rounded once,
at every finite argument that is not zero or a negative integer. -/
theorem polygamma_e4m3fnuz {order : ℕ} (horder : order ∈ [1, 2])
    {x : Model FloatFormat.e4m3fnuz} {q : ℚ} (hq : toRat? x = some q)
    (hpole : ∀ m : ℕ, q ≠ -(m : ℚ)) :
    RoundsTo FloatFormat.e4m3fnuz .nearest (FloatLib.Numerics.polygamma order q)
      (decide (FloatLib.Numerics.polygamma order q < 0))
      (through FloatFormat.e4m3fnuz FloatFormat.binary32 (fun y => polygamma order y) x) :=
  through_polygamma_roundsTo order (by decide) (by decide) (by decide) hq hpole
    (LimitRounding.throughChecked_of_throughCheckedWhere
      (polygamma_checked_e4m3fnuz order horder) hq
      (decide_eq_true (not_pole_of_ne_neg_natCast hpole)))

/-- In E5M2FNUZ, `ψ'` and `ψ''` computed in binary32 and rounded back are `ψ⁽ⁿ⁾ q` rounded once,
at every finite argument that is not zero or a negative integer. -/
theorem polygamma_e5m2fnuz {order : ℕ} (horder : order ∈ [1, 2])
    {x : Model FloatFormat.e5m2fnuz} {q : ℚ} (hq : toRat? x = some q)
    (hpole : ∀ m : ℕ, q ≠ -(m : ℚ)) :
    RoundsTo FloatFormat.e5m2fnuz .nearest (FloatLib.Numerics.polygamma order q)
      (decide (FloatLib.Numerics.polygamma order q < 0))
      (through FloatFormat.e5m2fnuz FloatFormat.binary32 (fun y => polygamma order y) x) :=
  through_polygamma_roundsTo order (by decide) (by decide) (by decide) hq hpole
    (LimitRounding.throughChecked_of_throughCheckedWhere
      (polygamma_checked_e5m2fnuz order horder) hq
      (decide_eq_true (not_pole_of_ne_neg_natCast hpole)))

-- The theorems rest on the three standard axioms only.
run_cmd do
  for name in [``through_polygamma_roundsTo, ``polygamma_checked_e4m3, ``polygamma_checked_e5m2,
      ``polygamma_checked_e4m3fnuz, ``polygamma_checked_e5m2fnuz, ``polygamma_e4m3,
      ``polygamma_e5m2, ``polygamma_e4m3fnuz, ``polygamma_e5m2fnuz] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Exhaustive.PolygammaThrough
