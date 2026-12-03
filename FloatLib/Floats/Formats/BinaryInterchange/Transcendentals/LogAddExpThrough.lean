/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Limit.Through
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.LogAddExp

/-!
# The logarithm of a sum of two exponentials of a narrow format, through a wider one

An 8-bit format takes `logAddExp` from a wider IEEE format: convert the two arguments, apply the
function there, round the result back. `through_logAddExp_roundsTo` says that the result is
`log (exp x + exp y)` rounded once, at finite arguments that pass the check
`Model.throughChecked₂`: the wide result is certified and finite, and it passes the
single-rounding check. It is an instance of
`LimitRounding.through_binary_roundsTo_of_throughChecked₂`. A running reduction that takes each
step through the wider format rounds once at each step whose pair passes the check.
`Model.cumLogSumExp` is not such a reduction: it calls `Model.logAddExp` in its own format.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics

variable {narrow wide : FloatFormat}

/--
**`logAddExp` through a wider format is `log (exp x + exp y)` rounded once.** For an IEEE format
`wide` that extends `narrow`, a narrow format whose overflow word is not finite, and finite
arguments with the exact values `p` and `q` that pass `throughChecked₂`: `Model.logAddExp` of
`wide` at the converted arguments, rounded to `narrow`, meets the contract of one rounding of
`Numerics.logAddExp p q` to nearest even.
-/
theorem through_logAddExp_roundsTo (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide) {x y : Model narrow}
    {p q : ℚ} (hx : toRat? x = some p) (hy : toRat? y = some q)
    (hcheck : throughChecked₂ narrow wide (fun u v => logAddExpChecked u v) x y = true) :
    RoundsTo narrow .nearest (Numerics.logAddExp p q) (decide (Numerics.logAddExp p q < 0))
      (through₂ narrow wide (fun u v => logAddExp u v) x y) :=
  LimitRounding.through_binary_roundsTo_of_throughChecked₂ (rule := logAddExpRule) hwide
    hnarrow hext hx hy (fun sx sy => logAddExpRule_denotes sx sy p q)
    (Or.inr fun sx sy => zeroSign_logAddExpRule sx sy p q) hcheck

end Model
end FloatLib.Floats.Formats.BinaryInterchange
