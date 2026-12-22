/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Complex.Elementary.Tangent

/-!
# Correctly rounded complex sigmoid function

`ExecComplex.sigmoid` is the sigmoid function `1 / (1 + exp (-z))` of a complex argument. For
an IEEE descriptor and a finite argument, each part is the exact part rounded once in the
direction `mode` (`sigmoid_eq`).

The function is `(1 + tanh (z / 2)) / 2`. With `a = x / 2` and `b = y / 2` for `z = x + i y`,
its parts are

`(1 + sinh 2a / (cosh 2a + cos 2b)) / 2` and `(sin 2b / (cosh 2a + cos 2b)) / 2`.

The halving and the two affine maps are done on rationals before the rounding, so no format has
to hold `z / 2`: the exact comparators of `tanh` at `|x| / 2` and `y / 2` order each part
against every rational after an affine change of the boundary (`compareAffine`). A finite
argument is never a pole, since the denominator does not vanish at rationals.

The enclosures that answer most comparisons are those of `tanh`, mapped the same way
(`affineBounds`). For a negative real part beyond `-2` the real part `(1 - tanh) / 2` cancels.
There it is

`u (u + cos 2b) / ((1 - u)² + 4 u cos² b)` with `u = exp (-2a)`,

which `sigmoidDecay?` encloses in that form, so that a result of the size of `exp x` keeps its
relative accuracy down to the underflow threshold.

Special values follow those of `ctanh` and `cexp` (C23 G.6.3.6 and G.6.4.1):
`sigmoid (+∞ + i y) = 1 + i 0 sin y`, `sigmoid (-∞ + i y) = 0 cos y + i 0 sin y`, the limit of
`exp z`, for a finite `y`, `sigmoid (+∞ + i ∞) = 1 + 0 i`, `sigmoid (-∞ + i ∞) = 0 + 0 i`,
`sigmoid (0 + i ∞) = 1 / 2 + NaN i`, `sigmoid (NaN + 0 i) = NaN + 0 i`, and, as `ctanh` and `cexp`
give them, `sigmoid (+∞ + i NaN) = 1 ± 0 i` and `sigmoid (-∞ + i NaN) = 0 ± 0 i` with the sign of
the NaN, `sigmoid (±0 + i NaN) = 1 / 2 + NaN i`, and a NaN in both parts elsewhere. For an IEEE
descriptor the function commutes with conjugation at every argument, a NaN or an infinity
included, in a rounding direction that `mode.negate` fixes (`sigmoid_conj`).
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace ExecComplex

open FloatLib.Numerics

variable {fmt : FloatFormat}

/--
Compare `scale * t + shift` with a rational boundary from a comparator of the real `t`, for a
nonzero rational `scale`. A negative scale mirrors the comparison.
-/
def compareAffine (scale shift : Rat) (compare : Rat → Ordering) (boundary : Rat) : Ordering :=
  if 0 < scale then compare ((boundary - shift) / scale)
  else (compare ((boundary - shift) / scale)).swap

/-- The image under `t ↦ scale * t + shift` of an enclosure of `t`. -/
def affineBounds (scale shift : Rat) (interval : RationalInterval) : RationalInterval :=
  (interval.scale scale).add (RationalInterval.point shift)

/--
One enclosure of `(1 - t) / 2` for the real part `t` of `tanh (a + i b)` and a positive `a`, in
interval arithmetic on an enclosure `u` of `exp (-2a)` and on `cos b`:

`u (u + (2 cos² b - 1)) / ((1 - u)² + 4 u cos² b)`.

It keeps the relative accuracy of `u` unless `u + cos 2b` cancels, where the value itself is
next to zero. `none` when the enclosure of the denominator reaches zero.
-/
def sigmoidDecay? (u : RationalInterval) (b : Rat) (precision : Nat) :
    Option RationalInterval :=
  (ProductComparison.trigBounds? .cos ⟨b, b⟩ precision).bind fun cosine =>
    let v := (RationalInterval.point 1).sub u
    let denominator := (v.mul v).add ((u.scale 4).mul (cosine.mul cosine))
    if 0 < denominator.lo then
      some ((u.mul (u.add (((cosine.mul cosine).scale 2).sub
        (RationalInterval.point 1)))).divPositive denominator)
    else none

/--
One enclosure of the real part of the sigmoid function at `x + i y` with `x ≠ 0`, for
`a = |x| / 2` and `b = y / 2`: the enclosure of the real part `t` of `tanh (a + i b)` mapped by
`(1 + t) / 2`, or by `(1 - t) / 2` for a negative `x`, and for a negative `x` with `1 < a` the
enclosure `sigmoidDecay?`, which does not cancel.
-/
def sigmoidEnclosure? (fmt : FloatFormat) (negative : Bool) (a b : Rat) :
    Option RationalInterval :=
  if negative then
    if a ≤ 1 then (tanhEnclosure? fmt false a b).map (affineBounds (-1 / 2) (1 / 2))
    else refineTwice fmt fun precision => sigmoidDecay? (decayBounds fmt a precision) b precision
  else (tanhEnclosure? fmt false a b).map (affineBounds (1 / 2) (1 / 2))

/-- The parts of the sigmoid function at the complex rational `x + i y`, before rounding. -/
def sigmoidRat (fmt : FloatFormat) (x y : Rat) : Parts fmt :=
  if hx : x = 0 then
    let exact := Thunk.mk fun _ => TrigonometricComparison.prepareTan (y / 2) (cacheLevels fmt)
    ⟨Part.ofRat (1 / 2),
      (Part.real (compareAffine (1 / 2) 0 fun boundary => exact.get.compare boundary) false).within
        ((smallTan? fmt (y / 2) <|> refineTwice fmt (tanBounds? (y / 2))).map
          (affineBounds (1 / 2) 0))⟩
  else
    have ha : |x| / 2 ≠ 0 := div_ne_zero (abs_ne_zero.mpr hx) two_ne_zero
    let compareRe := TanhComparison.compareRe (|x| / 2) (y / 2) (cacheLevels fmt) ha
    let compareIm := TanhComparison.compareIm (|x| / 2) (y / 2) (cacheLevels fmt) ha
    ⟨(Part.real (compareAffine (if x < 0 then -1 / 2 else 1 / 2) (1 / 2) compareRe) false).within
        (sigmoidEnclosure? fmt (decide (x < 0)) (|x| / 2) (y / 2)),
      (Part.real (compareAffine (1 / 2) 0 compareIm) false).within
        ((tanhEnclosure? fmt true (|x| / 2) (y / 2)).map (affineBounds (1 / 2) 0))⟩

/-- The sigmoid function where the imaginary sign bit is clear, before rounding. -/
def sigmoidCore (z : ExecComplex fmt) : Parts fmt :=
  let nan := propagatedNaN z
  let zero := Model.zero fmt false
  match Model.toRat? z.re, Model.toRat? z.im with
  | some x, some y => sigmoidRat fmt x y
  | none, some y =>
      if Model.isNaN z.re then
        if y = 0 then ⟨.exact nan, .exact zero⟩ else ⟨.exact nan, .exact nan⟩
      else if Model.signBit z.re then cisParts zero y
      else ⟨.exact (Model.posOne fmt), .exact (Model.zero fmt (sinNegative y))⟩
  | some x, none =>
      if x = 0 then ⟨Part.ofRat (1 / 2), .exact nan⟩ else ⟨.exact nan, .exact nan⟩
  | none, none =>
      if Model.isNaN z.re then ⟨.exact nan, .exact nan⟩
      else if Model.signBit z.re then ⟨.exact zero, .exact zero⟩
      else ⟨.exact (Model.posOne fmt), .exact zero⟩

/-- The sigmoid function before rounding, on every input:
`sigmoid (conj z) = conj (sigmoid z)`. -/
def sigmoidParts : ExecComplex fmt → Parts fmt := Parts.ofUpperHalf sigmoidCore

/--
The complex sigmoid function `1 / (1 + exp (-z))`.

For an IEEE descriptor and a finite argument each part is the exact part rounded once in the
direction `mode` (`sigmoid_eq`), also where `exp (-z)` alone would overflow. The module
docstring lists the special values.
-/
def sigmoid (z : ExecComplex fmt) (mode : Model.IEEERoundingMode := .nearest) :
    ExecComplex fmt :=
  (sigmoidParts z).round mode

end ExecComplex
end FloatLib.Floats.Formats.BinaryInterchange
