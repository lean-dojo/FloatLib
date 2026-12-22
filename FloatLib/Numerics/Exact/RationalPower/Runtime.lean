/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

/-
-- architecture: allow-proof-imports
The adaptive comparison carries an erased proof that the logarithm bounds eventually exclude zero.
-/

module

public import FloatLib.Numerics.Exact.RationalPower.Enclosure.Proof
public import FloatLib.Numerics.Exact.RationalPower.Exact.Proof
public import FloatLib.Numerics.Kernel.Log2

/-!
# Exact comparisons with rational powers

`compare base exponent target` compares the real power `base ^ exponent` with a rational target, for
a nonnegative base. A unit or zero base, a zero exponent, and a nonpositive target are decided up
front.

For an exponent `n / d` in lowest terms the power lies below the target exactly when `base ^ n`
lies below `target ^ d`. When both of these rationals are short, at most 65,536 bits by the bound
`powerBits`, `compare` forms them and compares: a square root is one squaring of the target,
and a small integer power is one power of the base. That covers `rootn`, `cbrt`, and `pow` with an
exponent such as `2`, `-1`, `1 / 2` or `3 / 2`. Up to about that size forming the two powers costs
less than one enclosure of the logarithms below, and beyond it more.

Direct exponentiation doesn't work in general, because the integers can be enormous even for small
inputs: a binary exponent with denominator `2 ^ 1074` gives a target power of that degree. So beyond
the bound the target is never raised to a power (`searchCompare`). Equality is decided from the
exact-root descriptor and capped exponentiation, where the root is raised to the exponent's
numerator only against the target's parts: no power formed that way exceeds a part of the root
times the square of the corresponding part of the target. Any other target differs from the power,
so its logarithm difference is nonzero, and the comparison searches enclosures of that difference
(`searchIntervals`): first `Enclosure.Comparison.probeLevels` binary-grid ones of doubling
precision (`logDifference`), whose series run on the grid, so a target such as `1 + x` for a tiny
`x`, or a candidate plus one, costs no series of its own length; then, for a rational power that
`short` lets us form (`exactPower?`), one enclosure from that exact power, which decides a power
that the grids cannot tell from the target, such as `2 ^ 65536` and `2 ^ 65536 + 1`; and then
exact series of doubling degree until the bound excludes zero. Latency is unbounded in principle
for an irrational power extremely close to a target, since the degree grows until the logarithm
difference is resolved, as in MPFR.

`short` is the measured bound by which a caller that forms a single power decides whether to form
it or to hand it to `compare`: `Numerics.compareRoot` for the candidate of a root, the posit
integer powers, and `exactPower?` here. Its size bound `exactBits` is also the one of the exact
integer powers of `pown`.

`compareScaled base exponent shift target` compares `base ^ exponent * 2 ^ shift` with the target
for a positive base. Its logarithm difference has the extra term `shift * log 2`, and its equality
test (`scaledPowEq`) splits the power of two off the base and the target, so a power of a base
`m * 2 ^ e` with `e` in the billions is compared as `m ^ exponent * 2 ^ (e * exponent)` without
forming either power.

Its real-number theorems are `RationalPower.compare_eq_real` and `compareScaled_eq_real`, and
`searchCompare_eq_real` and `searchScaled_eq_real` are those of the searches alone.
-/

@[expose] public section

namespace FloatLib.Numerics.RationalPower

/-- A bound on the bits of the numerator and the denominator of `value ^ exponent` together. -/
def powerBits (value : ℚ) (exponent : Nat) : Nat :=
  exponent * (Kernel.log2 value.num.natAbs + Kernel.log2 value.den + 2)

/--
The largest size, by `powerBits`, of an exact power that `short` lets a caller form whatever the
exponent: `2 ^ 20` bits. Forming one such power from a binary64 operand takes about a millisecond
in native code, about as long as the comparisons that round the power without forming it, so
`pown` forms its integer powers up to this size once and rounds them.
-/
def exactBits : Nat := 2 ^ 20

/--
Whether `value ^ exponent` is cheap enough to form: `exponent` is at most `256`, or its bound
`powerBits value exponent` is at most `slack + exactBits`. A caller that compares the power with an
operand of its own passes a bound on that operand's bits as `slack`.

Forming a power costs about its length in bits, while one comparison of `compare` that avoids it
costs about the same at every exponent. Measured natively against that comparison at the bound:
for the candidates of a root (`Numerics.compareRoot`), one power for each comparison, a formed
power costs about ten times one comparison at 60 bits, about as much at 200 bits and about an
eighth of it at 1,700 bits; and a posit integer power, formed once, costs half to about the same
as the comparisons that round it, in posit32, posit64 and posit256.
-/
@[inline] def short (value : ℚ) (exponent slack : Nat) : Bool :=
  decide (exponent ≤ 256) || decide (powerBits value exponent ≤ slack + exactBits)

/-- `base ^ exponent` for an integer exponent: a natural power of the base or of its reciprocal. -/
def intPow (base : ℚ) (exponent : Int) : ℚ :=
  if 0 ≤ exponent then base ^ exponent.toNat else base⁻¹ ^ exponent.natAbs

/--
Whether `compare` forms `base ^ exponent.num` and `target ^ exponent.den` to compare them: both
have at most 65,536 bits by the bound `powerBits`.
-/
def direct (base exponent target : ℚ) : Bool :=
  decide (max (powerBits base exponent.num.natAbs) (powerBits target exponent.den) ≤ 65536)

/--
The power `base ^ exponent` as a rational, when it is one (`exactRoot?`) and `short` lets us form
it with the bits of `target ^ 3` as slack, and `none` otherwise. A power that the binary-grid
enclosures cannot tell from the target has about the target's magnitude, and a power of two has
at most three bits of `powerBits` for each bit of its magnitude, so `2 ^ x` is formed against
`2 ^ x + 1` at every `x`.
-/
def exactPower? (base exponent target : ℚ) : Option ℚ :=
  match exactRoot? base exponent with
  | some exact =>
    if short exact.powerBase exact.numerator.natAbs (powerBits target 3) then
      some (exact.powerBase ^ exact.numerator.natAbs)
    else none
  | none => none

/--
The enclosures of `exponent * log base - log target` that `searchCompare` searches, for a positive
base and target: `logDifference` from the fewer `startBits` of the exponent and of the target, with
one change at the level `Enclosure.Comparison.probeLevels`, right after the binary-grid ones.
There, when `exactPower?` gives the power `p`, the interval is `[1 - target / p, p / target - 1]`,
which contains `log (p / target)` since `1 - 1 / u ≤ log u ≤ u - 1`, and excludes zero exactly
when `p` differs from the target.
-/
def searchIntervals (base exponent target : ℚ) : Nat → RationalInterval :=
  let difference := logDifference
    (min (Enclosure.Comparison.startBits exponent) (Enclosure.Comparison.startBits target))
    base exponent target
  RationalInterval.prefixed
    (fun level =>
      if level = Enclosure.Comparison.probeLevels then
        match exactPower? base exponent target with
        | some power => ⟨1 - target / power, power / target - 1⟩
        | none => difference level
      else difference level)
    (Enclosure.Comparison.probeLevels + 1) difference

/--
Compare a positive power with a positive target without forming a power of the target: equality
first (`powEq`), then the first interval of `searchIntervals` that excludes zero, whose levels up
to the exact power are kept (`cacheIntervals`), so that the search computes the interval it
returns once. That search only sees a nonzero difference.
-/
def searchCompare (base exponent target : ℚ) (hbase : 0 < base) (htarget : 0 < target) :
    Ordering :=
  if hequal : powEq base exponent target then .eq
  else
    let intervals := Enclosure.Comparison.cacheIntervals (searchIntervals base exponent target)
      (Enclosure.Comparison.probeLevels + 1)
    Enclosure.Comparison.compare intervals.get 0 (by
      simp only [intervals, Enclosure.Comparison.cacheIntervals_apply]
      exact exists_logDifference_separating _ base exponent target hbase htarget
        (fun hpower => hequal ((powEq_iff base exponent target hbase).mpr hpower)) _ _)

/--
Compare the real power `base ^ exponent` with a rational target.

The real interpretation requires `0 ≤ base`. Every exponent and target is allowed. Short powers
are compared directly (`direct`), and the others by `searchCompare`.
-/
def compare (base exponent target : ℚ) : Ordering :=
  if base = 1 ∨ exponent = 0 then cmp 1 target
  else if hbase : 0 < base then
    if htarget : 0 < target then
      if direct base exponent target then
        cmp (intPow base exponent.num) (target ^ exponent.den)
      else searchCompare base exponent target hbase htarget
    else .gt
  else cmp 0 target

/--
Compare `base ^ exponent * 2 ^ shift` with a target, for a positive base and target, without
forming `2 ^ shift` or the power: equality first (`scaledPowEq`), then the logarithm search on
`exponent * log base + shift * log 2 - log target`, which only sees a nonzero difference.
-/
def searchScaled (base exponent shift target : ℚ) (hbase : 0 < base) (htarget : 0 < target) :
    Ordering :=
  if hequal : scaledPowEq base exponent shift target then .eq
  else Enclosure.Comparison.compare
    (fun level => logScaledDifference base exponent shift target (2 ^ level)) 0
    (exists_logScaledDifference_separating base exponent shift target hbase htarget
      (fun hpower =>
        hequal ((scaledPowEq_iff base exponent shift target hbase htarget).mpr hpower)))

/--
Compare the real number `base ^ exponent * 2 ^ shift` with a rational target.

The real interpretation requires `0 < base`. A shift that is an integer of magnitude at most
`2 ^ 16` moves onto the target, and `compare` orders `base ^ exponent` against it, directly when
the powers are short. Every other shift goes to `searchScaled`, which forms neither `2 ^ shift`
nor the power: its cost follows the bit lengths of its four arguments and how close the two numbers
are, not the size of the power. A nonpositive target lies below the power.
-/
def compareScaled (base exponent shift target : ℚ) : Ordering :=
  if hbase : 0 < base then
    if htarget : 0 < target then
      if shift.den = 1 ∧ |shift| ≤ 65536 then compare base exponent (target * 2 ^ (-shift.num))
      else searchScaled base exponent shift target hbase htarget
    else .gt
  else cmp 0 target

end FloatLib.Numerics.RationalPower
