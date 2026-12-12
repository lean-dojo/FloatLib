module

public import Mathlib.Data.Ordering.Basic
public import Mathlib.Tactic.Bound.Init
public import Mathlib.Tactic.Finiteness.Attr
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual

/-!
# Exact rational comparisons for integer roots

A positive power preserves order on nonnegative numbers. Comparing the radicand with a
power of the candidate therefore needs no approximation to the root. `Numerics.compareRoot`
exports the original posit-qualified declaration. Unfolding either spelling uses that same
definition; its equation lemmas keep their posit-qualified names. Neither binary nor posit
needs to import the other's algorithms.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Posit.Model.RootRounding

/-- Compare a nonnegative root with a rational candidate using exact integer powers.

For positive degree and nonnegative radicand the result is `cmp root candidate`, with the root
first. A negative candidate always returns `.gt`; a zero candidate returns `cmp radicand 0`
even when the degree is zero. -/
@[inline] def compareRoot (radicand : Rat) (degree : Nat) (candidate : Rat) : Ordering :=
  if candidate < 0 then .gt
  else if candidate = 0 then cmp radicand 0
  else cmp radicand (candidate ^ degree)

end FloatLib.Floats.Formats.Posit.Model.RootRounding

namespace FloatLib.Numerics

export FloatLib.Floats.Formats.Posit.Model.RootRounding (compareRoot)

end FloatLib.Numerics
