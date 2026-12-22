module

public import FloatLib.Numerics.Exact.RationalPower.Runtime
public import Mathlib.Data.Ordering.Basic
public import Mathlib.Tactic.Bound.Init
public import Mathlib.Tactic.Finiteness.Attr
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual

/-!
# Exact rational comparisons for integer roots

A positive power preserves order on nonnegative numbers. Comparing the radicand with a
power of the candidate therefore needs no approximation to the root. That power is formed while
`RationalPower.short` allows it, a bound measured against the cost of the comparison that avoids
it. A longer one, from a degree such as `2 ^ 40`, is never formed: `RationalPower.compare` places
`radicand ^ (1 / degree)` against the candidate, with an exact equality test and logarithm
enclosures. `Numerics.compareRoot` exports the posit-qualified declaration. Unfolding either
spelling uses that same definition; its equation lemmas keep their posit-qualified names.
Neither binary nor posit needs to import the other's algorithms.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Posit.Model.RootRounding

/-- Compare a nonnegative root with a rational candidate, with the root first.

For positive degree and nonnegative radicand the result is `cmp root candidate`. A negative
candidate always returns `.gt`; a zero candidate returns `cmp radicand 0` even when the degree is
zero. A positive candidate's power is formed and compared with the radicand while
`RationalPower.short` allows it, with twice the radicand's bits (`RationalPower.powerBits`) as
slack, and degree zero always takes that path. A longer power is left to `RationalPower.compare`
with the exponent `1 / degree`, which never forms it, so a huge degree builds no huge integer. -/
@[inline] def compareRoot (radicand : Rat) (degree : Nat) (candidate : Rat) : Ordering :=
  if candidate < 0 then .gt
  else if candidate = 0 then cmp radicand 0
  else if FloatLib.Numerics.RationalPower.short candidate degree
      (2 * FloatLib.Numerics.RationalPower.powerBits radicand 1) then
    cmp radicand (candidate ^ degree)
  else FloatLib.Numerics.RationalPower.compare radicand (degree : Rat)⁻¹ candidate

end FloatLib.Floats.Formats.Posit.Model.RootRounding

namespace FloatLib.Numerics

export FloatLib.Floats.Formats.Posit.Model.RootRounding (compareRoot)

end FloatLib.Numerics
