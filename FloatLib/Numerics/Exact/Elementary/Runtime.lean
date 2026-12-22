/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Elementary.BinaryGridRuntime
public import FloatLib.Numerics.Enclosure.Elementary.Termination
public import FloatLib.Numerics.Enclosure.Rational.Product

/-!
# Exact comparisons with natural logarithms and exponentials

To compare with a logarithm, we search the logarithm ladder (`Enclosure.logLadder`): binary-grid
enclosures from `Enclosure.Comparison.startBits` of the boundary (32 bits more than its significand
for a tiny boundary) relative to the logarithm, at `probeLevels` doubling precisions, and
after them exact rational enclosures of doubling Taylor degree, until one interval lies on one side
of the boundary. So the grid precision limits the first enclosures and never the result of the
comparison. The probes keep a long argument, such as `2 b + 1` for a boundary `b` near the top of
binary128 or `1 + 2 b` for a subnormal `b`, out of the exact series whenever the last probe, with
128 times the bits of the first, tells the two apart, and an argument near one takes the few terms
of the series that it needs (`Enclosure.BinaryGrid.logRelative`). Compilation erases the imported
termination proof.

`compareExp` uses `exp x < y ↔ x < log y` for positive `y`, which avoids materializing an enormous
exponential when the destination will saturate. `prepareExp` caches exponential enclosures for
arguments in `[-8, 8]` and uses the logarithmic comparison outside that interval. The constant
`log 2` doesn't need a comparator of its own, because `prepareLog 2` compares it with rational
boundaries and shares its enclosures across them. `prepareLog` searches the same ladder as
`compareLog`, from 64 bits whatever the boundary is.

`expLadder bits x` encloses `exp x` for the comparators that combine several exponentials. Its
first `fastLevels` levels are binary grids of `bits * 2 ^ n` bits, relative to the value where
those bits are at least the `2 ⌈-x⌉` bits that the grid adds for the tiny `exp x` of a negative
`x`, and absolute where they are fewer, so that no level works on a grid of more than about twice
its bits whatever the size of `x`. After them come the rational Taylor enclosures of degree
`2 ^ n`, whose convergence is proved (`converges_expLadder`) and whose exact squarings grow with
the size of `x`.
-/

@[expose] public section

namespace FloatLib.Numerics.ElementaryComparison

/--
Number of leading levels of a sequence of enclosures that use fast enclosures, before the ones
whose convergence is proved: of `expLadder` here, and of `ProductComparison.Trig.intervals`.
-/
def fastLevels : Nat := 12

/--
Enclosures of `exp x`: at the first `fastLevels` levels on binary grids, and the rational Taylor
enclosure of degree `2 ^ n` after them. Where `bits * 2 ^ n` is at least the `2 ⌈-x⌉` bits that
`Enclosure.BinaryGrid.expPrecision` adds for the size of the result, level `n` takes the grid of
`expPrecision`, on which the tiny `exp x` of a negative `x` keeps `bits * 2 ^ n` relative bits.
Where it is less, the grid has `bits * 2 ^ n` fractional bits and bounds the much smaller `exp x`
within about `2 ^ -(bits * 2 ^ n)`, at a cost that does not grow with `-x`.
-/
def expLadder (bits : Nat) (x : ℚ) : Nat → RationalInterval :=
  RationalInterval.prefixed (fun n => Enclosure.BinaryGrid.exp x (8 + 2 ^ n)
      (if 2 * (-x).ceil.toNat ≤ bits * 2 ^ n then
        Enclosure.BinaryGrid.expPrecision (bits * 2 ^ n) x (8 + 2 ^ n)
      else bits * 2 ^ n))
    fastLevels
    (fun n => Enclosure.exp x (2 ^ n))

/--
Compare the natural logarithm of a positive rational with a rational boundary: the first interval
of the logarithm ladder from `startBits boundary` bits (`Enclosure.logLadder`) that lies on one
side of the boundary. The probes and the first series level are kept (`cacheIntervals`), so that
the search computes the interval it returns once.
-/
def compareLog (argument boundary : ℚ) (hpositive : 0 < argument) : Ordering :=
  if hone : argument = 1 then cmp 0 boundary
  else
    let intervals := Enclosure.Comparison.cacheIntervals
      (Enclosure.logLadder (Enclosure.Comparison.startBits boundary) argument)
      (Enclosure.Comparison.probeLevels + 1)
    Enclosure.Comparison.compare intervals.get boundary (by
      simpa only [intervals, Enclosure.Comparison.cacheIntervals_apply] using
        (Enclosure.converges_logLadder _ argument hpositive).exists_separates
          ((Enclosure.irrational_log_ratCast argument hpositive hone).ne_rat boundary))

/-- Compare a rational-input exponential with any rational boundary. -/
def compareExp (argument boundary : ℚ) : Ordering :=
  if hpositive : 0 < boundary then
    (compareLog boundary argument hpositive).swap
  else .gt

/--
Prepare a logarithm comparator that shares its enclosures across boundaries: those of the logarithm
ladder from 64 bits relative to the logarithm (`Enclosure.logLadder`), the binary-grid ones and the
first `levels` of the series after them. Deeper levels are computed on demand. On the grids a long
argument, such as `1 + x` for an `x` near the top of binary128, costs no series of its own length.
-/
def prepareLog (argument : ℚ) (levels : Nat) (hpositive : 0 < argument) :
    Enclosure.Comparison.Prepared :=
  if hone : argument = 1 then .direct (fun boundary => cmp 0 boundary)
  else
    let intervals := Enclosure.Comparison.cacheIntervals (Enclosure.logLadder 64 argument)
      (Enclosure.Comparison.probeLevels + levels)
    .enclosed intervals (fun boundary => by
      simpa only [intervals, Enclosure.Comparison.cacheIntervals_apply] using
        (Enclosure.converges_logLadder _ argument hpositive).exists_separates
          ((Enclosure.irrational_log_ratCast argument hpositive hone).ne_rat boundary))

/--
Prepare an exponential comparator, sharing enclosures for arguments in `[-8, 8]`.

Repeated squaring can create large rational intermediates even when the final comparison is
easy. Outside this moderate interval the logarithm-of-boundary comparison avoids that growth.
The threshold selects an algorithm. It does not restrict the function's domain or accuracy.
-/
def prepareExp (argument : ℚ) (levels : Nat) : Enclosure.Comparison.Prepared :=
  if hzero : argument = 0 then .direct (fun boundary => cmp 1 boundary)
  else if |argument| ≤ 8 then
    let intervals := Enclosure.Comparison.cacheIntervals
      (fun n => Enclosure.exp argument (2 ^ n)) levels
    .enclosed intervals (fun boundary => by
      simpa only [intervals, Enclosure.Comparison.cacheIntervals_apply] using
        Enclosure.exists_exp_separating argument boundary hzero)
  else .direct (compareExp argument)

end FloatLib.Numerics.ElementaryComparison
