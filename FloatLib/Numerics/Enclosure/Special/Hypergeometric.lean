/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Series
public import FloatLib.Numerics.SpecialFunctions.Hypergeometric

/-!
# Rational enclosures of the generalized hypergeometric function

A `RatioSeries` whose term ratios are `Numerics.hypergeometricRatio a b z` is the hypergeometric
series `pFq (a; b; z)` at rational parameters and a rational argument. Its enclosures converge
to `Numerics.hypergeometric a b z`, the function defined from Mathlib's
`Complex.regularizedHGFun` (`converges_hypergeometric`), for `p ≤ q` and lower parameters that
are not zero or negative integers.

A function that is such a series is an instance: it gives its parameters and where its ratios
are below one, for which `RatioSeries.ofFactorialDecay` and `RatioSeries.ofQuadraticDecay` take
a bound `c / (k + 1)` or `c / (k + 1) ^ 2`.
-/

@[expose] public section

namespace FloatLib.Numerics.Enclosure

open RationalInterval

/--
**The enclosures of a hypergeometric series converge to the hypergeometric function.** For at
most as many upper parameters as lower ones and lower parameters that are not zero or negative
integers, the enclosures of every series with the ratios `hypergeometricRatio a b z` contain
`Numerics.hypergeometric a b z`, and their endpoints tend to it.
-/
theorem converges_hypergeometric {a b : List ℚ} (hcard : a.length ≤ b.length)
    (hb : ∀ q ∈ b, ∀ n : ℕ, q ≠ -(n : ℚ)) (z : ℚ) {s : RatioSeries}
    (hs : s.ratio = hypergeometricRatio a b z) :
    Converges s.enclosure (Numerics.hypergeometric a b z) := by
  refine s.converges_enclosure ?_
  have h := hasSum_hypergeometric hcard hb z
  simpa only [RatioSeries.term, hs] using h

end FloatLib.Numerics.Enclosure
