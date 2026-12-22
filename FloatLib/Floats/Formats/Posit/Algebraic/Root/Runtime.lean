/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Posit.Rounding.Comparison.Runtime
public import FloatLib.Floats.Formats.Posit.Semantics.Exact.Runtime
public import FloatLib.Numerics.Exact.RationalRoot.Runtime

/-!
# Exactly rounded integer roots of posits

Even an irrational root gets rounded correctly here. For positive degree, raising a nonnegative
candidate to that degree preserves order, so `compareRoot` decides which side of each posit
rounding boundary the root lies on: by the exact power while `RationalPower.short` allows it, and
otherwise through the rational-power comparator, which never forms it, so a degree such as
`2 ^ 40` costs no huge integer. Everything else comes from the shared comparator rounder: the
bisection, saturation, and the appended-bit tie rule. A negative degree inverts the exact radicand
before the search starts.

## Reference

* [Posit Standard (2022), §§4.1, 5.1 and 5.8](https://posithub.org/docs/posit_standard-2.pdf)
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Posit.Model

namespace RootRounding

/-- Model-valued exact root rounding, with positive degree as its semantic domain. -/
@[inline] def round (format : Format) (radicand : Rat) (degree : Nat) : Model format :=
  ComparisonRounding.round format (compareRoot radicand degree)

end RootRounding

/--
Integer root, rounded once, choosing the nonnegative root for even degrees and the signed real
root for odd degrees. NaR inputs, degree zero, negative inputs with even degree, and zero inputs
with negative degree produce NaR.
-/
@[inline] def rootN {format : Format} (value : Model format) (degree : Int) : Model format :=
  match value.toRat? with
  | none => nar format
  | some q =>
    if degree = 0 then nar format
    else if q = 0 ∧ degree < 0 then nar format
    else if q < 0 ∧ degree % 2 = 0 then nar format
    else
      let radicand := if degree < 0 then |q|⁻¹ else |q|
      let root := RootRounding.round format radicand degree.natAbs
      if q < 0 then negate root else root

end FloatLib.Floats.Formats.Posit.Model
