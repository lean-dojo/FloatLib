/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import Mathlib.Data.Rat.Defs

/-!
# Significant decimal digits of a rational

The digits that the messages of `interval` and the reports of `#roundoff_check` print, computed
with exact integer arithmetic, so a rational has them however large or small it is. Each caller
lays them out in its own notation.
-/

public meta section

namespace FloatLib.Util

/-- The first `digits` significant decimal digits of a nonzero rational `q`, rounded, with the
decimal exponent of the rounded value: the pair `(m, e)` with `10 ^ (digits - 1) ≤ m < 10 ^ digits`
for which `m * 10 ^ (e + 1 - digits)` is `|q|` rounded to `digits` digits. The rounding is to
nearest, with ties away from zero, or of `q` toward `-∞` for `up := some false` and toward `+∞` for
`up := some true`. For `q = 0`, `m` is `0`. -/
def significantDigits (q : ℚ) (digits : Nat) (up : Option Bool := none) : Nat × Int := Id.run do
  let magnitude := if q < 0 then -q else q
  let power (e : Int) : ℚ := if 0 ≤ e then (10 : ℚ) ^ e.toNat else 1 / (10 : ℚ) ^ (-e).toNat
  -- the decimal exponent `e` with `10 ^ e ≤ magnitude < 10 ^ (e + 1)`
  let mut e : Int := (toString magnitude.num.natAbs).length - (toString magnitude.den).length
  if magnitude < power e then e := e - 1
  -- the magnitude rounded up where `q` is rounded away from zero
  let scaled := magnitude / power (e + 1 - digits)
  let rounded := match up with
    | none => (scaled + 1 / 2).floor.toNat
    | some up => if up == decide (0 < q) then scaled.ceil.toNat else scaled.floor.toNat
  if rounded = 10 ^ digits then return (10 ^ (digits - 1), e + 1)
  return (rounded, e)

end FloatLib.Util
