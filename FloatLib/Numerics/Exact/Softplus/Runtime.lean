/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

/-
-- architecture: allow-proof-imports
The adaptive search carries an erased proof that a separating interval exists.
-/

module

public import FloatLib.Numerics.Exact.Elementary.Runtime
public import FloatLib.Numerics.Exact.Softplus.Enclosure

/-!
# Exact Softplus comparison

Compare `log(1 + exp(argument))` with any rational boundary. The function
exceeds both zero and its argument. Above those immediate bounds, with
`u = -|argument|` and `t = boundary - max argument 0`, Softplus lies below the
boundary exactly when `exp u < exp t - 1` (`cmp_eq`). Since
`t < exp t - 1`, and `exp t - 1 < t / (1 - t)` for `t < 1`, comparing `exp u`
with `t` and with `t / (1 - t)` settles every case outside a band of relative
width about `t` (`bracket?`); `exp u ≤ 1` settles every `t ≥ 1`. Those
comparisons go through the logarithms of `t` and `t / (1 - t)`, so their cost
follows the bit lengths of the inputs.

In the band, the search compares `exp (argument - boundary) + exp (-boundary)`
with one along `ladder`. Its first `ElementaryComparison.fastLevels` levels hold
binary-grid exponentials of `64 * 2 ^ n` bits, with about `2 * boundary` and
`2 * (boundary - argument)` more bits where those fit in `64 * 2 ^ n`, so that
each keeps `64 * 2 ^ n` relative bits, and on the absolute grid of
`64 * 2 ^ n` bits where they do not. Either way a level is accurate to `2 ^ -(64 * 2 ^ n)`
against one, so a boundary within `2 ^ -k` of Softplus is decided at about the
first level with `64 * 2 ^ n > k`. Only a boundary within about `2 ^ -(64 * 2 ^ 11)` of Softplus
reaches the rational Taylor enclosures after them, whose exact squarings grow
with `|argument|`.
-/

@[expose] public section

namespace FloatLib.Numerics.Softplus

/--
The order of `exp u` and `exp t - 1` for a positive `t` when one comparison of an exponential
settles it. Since `t < exp t - 1`, and `exp t - 1 < t / (1 - t)` when `t < 1`, `exp u ≤ t` gives
`.lt` and `t / (1 - t) ≤ exp u` gives `.gt`; `none` in the band between.
-/
def bracket? (u t : ℚ) : Option Ordering :=
  if ElementaryComparison.compareExp u t ≠ .gt then some .lt
  else if t < 1 ∧ ElementaryComparison.compareExp u (t / (1 - t)) ≠ .lt then some .gt
  else none

/--
Exact comparison of Softplus with a rational boundary: the immediate bounds, then `bracket?`, then
the search along `ladder`, with unbounded refinement.
-/
def compare (argument boundary : ℚ) : Ordering :=
  if hpositive : 0 < boundary then
    if habove : argument < boundary then
      match bracket? (-|argument|) (boundary - max argument 0) with
      | some ordering => ordering
      | none =>
        Enclosure.Comparison.compare (ladder argument boundary) 1
          (exists_separating argument boundary hpositive habove)
    else .gt
  else .gt

end FloatLib.Numerics.Softplus
