/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Expression.Backends
public import FloatLib.Numerics.Enclosure.Elementary.BinaryGridRuntime

/-!
# Rational enclosures of closed expressions

A closed expression, with rational constants and no inputs, denotes one real number.
`Expr.gridEnclosure?` evaluates it with the binary-grid backend and returns rational endpoints,
or `none` when an operation rejects its input. The exponential, the logarithm and the hyperbolic
sine, cosine and tangent run on the binary-grid kernels of `Backend.gridElementaryBounds?`, so
their cost follows the bits of the grid and the size of the result, and the other elementary
functions on the rational enclosures of `Backend.elementaryBounds?`. `Expr.gridEnclosureWith?`
does the same for an expression whose inputs are reals known by rational enclosures.
`bitsBelowOne` counts the extra fractional bits that keep the relative accuracy of a number below
one on such a grid. `ClosedProof` proves that the endpoints enclose the real value.
-/

@[expose] public section

namespace FloatLib.Numerics

/--
The number of bits by which a nonnegative rational below one lies below one, rounded up and
possibly one more: `den.log2 + 1 - num.log2`, which lies strictly between `-log₂ x` and
`-log₂ x + 2` for `0 < x < 1`. It is `0` from one up and `1` at zero. It is the extra precision
that keeps the relative accuracy of a result of that size.
-/
def bitsBelowOne (x : Rat) : Nat :=
  if 1 ≤ x then 0 else x.den.log2 + 1 - x.num.natAbs.log2

namespace Interval

/--
Enclose the real value of an expression between rationals, evaluating on the grid of
`precision` fractional bits with elementary functions of the given `degree`: the exponential,
the logarithm and the hyperbolic functions on the binary-grid kernels, the others on rational
enclosures rounded onto the grid. The variable `i` stands for a real in the `i`th interval of
`inputs`.
-/
def Expr.gridEnclosureWith? (e : Expr) (inputs : List RationalInterval)
    (precision degree : Nat) : Option RationalInterval :=
  let config : Backend.Config := { precision := precision, degree := degree }
  (e.eval? (Backend.binaryGridWith config (Backend.gridElementaryBounds? config))
    (fun i => inputs[i]?.map (gridOfRational precision))).map
      (Enclosure.BinaryGrid.toRationalInterval precision)

/--
Enclose the real value of a closed expression between rationals, evaluating on the grid of
`precision` fractional bits with elementary functions of the given `degree`.
-/
def Expr.gridEnclosure? (e : Expr) (precision degree : Nat) : Option RationalInterval :=
  e.gridEnclosureWith? [] precision degree

end Interval

end FloatLib.Numerics
