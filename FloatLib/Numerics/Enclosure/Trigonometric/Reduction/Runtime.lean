/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Interval.Rounding
public import FloatLib.Numerics.Enclosure.Trigonometric.Runtime

/-!
# Rational period reduction for sine and cosine

An enclosed quarter period gives an approximate full period in `[4, 8]`, and rounding the quotient
to an integer leaves a rational Taylor argument in `[-4, 4]`. The output radius includes the
accumulated period error through the global Lipschitz bound of sine and cosine. That's why the
reduction stays valid even when the chosen integer changes as precision grows.

Series terms don't have to grow in number with the magnitude of the reduced argument. Precision in
the period does grow with the input magnitude, as you'd expect for range reduction: at Taylor
degree `n` the quarter period is enclosed at degree `trigPiDegree x n`, which adds a quarter of
the bit length of the integer part of `|x|` to `n`, so the error of the removed periods stays of
the size that degree `n` gives a small argument, and the Taylor degree that an enclosure of a
given width needs does not grow with `|x|`. The quarter period is the lower end of Machin's
enclosure rounded down to `trigQuarterBits` fractional bits, so for a dyadic input, such as any
floating-point number, the Taylor argument is a dyadic about as long as that precision, while the
rationals of Machin's enclosure are several times longer. All the arithmetic is rational, and no
machine approximation to π is used.
-/

@[expose] public section

namespace FloatLib.Numerics.Enclosure

/--
The fractional bits of the quarter period at Machin degree `degree`: `5 (degree + 1)`. Machin's
enclosure of degree `d` is more than `25 ^ -(d + 1)` wide, so rounding its lower end down to
multiples of `32 ^ -(d + 1)` moves it by less than the width of the enclosure.
-/
def trigQuarterBits (degree : Nat) : Nat :=
  5 * (degree + 1)

/-- A dyadic approximation to π/4 from below, bounded between one half and one: the lower end of
Machin's enclosure of degree `degree`, rounded down to `trigQuarterBits degree` fractional bits. -/
def trigQuarter (degree : Nat) : ℚ :=
  max (1 / 2) (min 1 (Interval.dyadicDown (trigQuarterBits degree) (piQuarter degree).lo))

/--
The degree of the enclosure of π/4 that reduces `x` at Taylor degree `degree`: `degree` plus a
quarter of the bit length of the integer part of `|x|`. Machin's enclosure of degree `d` is
about `25 ^ -d` wide, so the error of the `|x| / 2π` removed periods does not grow with `x`.
-/
def trigPiDegree (x : ℚ) (degree : Nat) : Nat :=
  degree + Nat.log2 (x.num.natAbs / x.den) / 4

/-- The nearest integer number of approximate full periods, with upward half ties. -/
def trigTurns (x : ℚ) (degree : Nat) : Int :=
  ⌊x / (8 * trigQuarter (trigPiDegree x degree)) + 1 / 2⌋

/-- The exact rational remainder after removing the approximate periods. -/
def trigReducedArgument (x : ℚ) (degree : Nat) : ℚ :=
  x - 8 * (trigTurns x degree : ℚ) * trigQuarter (trigPiDegree x degree)

/-- Error from replacing true periods by the rational approximate periods. -/
def trigReductionError (x : ℚ) (degree : Nat) : ℚ :=
  8 * |(trigTurns x degree : ℚ)| *
    ((piQuarter (trigPiDegree x degree)).hi - trigQuarter (trigPiDegree x degree))

/-- Combined Taylor and period-reduction error. -/
def trigReducedRadius (x : ℚ) (degree : Nat) : ℚ :=
  trigRadius (trigReducedArgument x degree) degree + trigReductionError x degree

/-- Evaluate `taylor` at the reduced argument, widen by `trigReducedRadius`, and clip to
`[-1, 1]`. This constructs bounds; containment for sine and cosine uses their Taylor estimates. -/
def reducedTrigBounds (taylor : ℚ → Nat → ℚ) (x : ℚ) (terms : Nat) : RationalInterval :=
  restrictUnit (RationalInterval.around
    (taylor (trigReducedArgument x terms) terms) (trigReducedRadius x terms))

/-- Compute the bounds with one period certificate, sharing the turn count and remainder
between the Taylor centre and radius. -/
def reducedTrigBounds.kernel (taylor : ℚ → Nat → ℚ) (x : ℚ) (terms : Nat) : RationalInterval :=
  let degree := terms + Nat.log2 (Kernel.Z.natAbs x.num / x.den) / 4
  let pi := piQuarter degree
  let quarter := Kernel.Q.max (Kernel.Q.divPow2 1 1)
    (Kernel.Q.min 1 (Interval.dyadicDown (trigQuarterBits degree) pi.lo))
  let turns : Int :=
    Kernel.Q.floor (Kernel.Q.add (Kernel.Q.div x (Kernel.Q.mul 8 quarter)) (Kernel.Q.divPow2 1 1))
  let arg := Kernel.Q.sub x (Kernel.Q.mul (Kernel.Q.mul 8 (turns : ℚ)) quarter)
  let radius := Kernel.Q.add (trigRadius arg terms)
    (Kernel.Q.mul (Kernel.Q.mul 8 (Kernel.Q.abs (turns : ℚ))) (Kernel.Q.sub pi.hi quarter))
  restrictUnit (RationalInterval.around (taylor arg terms) radius)

/-- The ordinary and `Kernel.Q` computations agree for every evaluator, argument and term count.
The `csimp` attribute selects the kernel form for compilation. -/
@[csimp] theorem reducedTrigBounds_eq_kernel : @reducedTrigBounds = @reducedTrigBounds.kernel := by
  funext taylor x terms
  unfold reducedTrigBounds reducedTrigBounds.kernel trigReducedRadius trigReductionError
    trigReducedArgument trigTurns trigQuarter trigPiDegree
  simp only [Kernel.Q.max_eq, Kernel.Q.min_eq, Kernel.Q.floor_eq, Kernel.Q.add_eq,
    Kernel.Q.div_eq, Kernel.Q.divPow2_eq, Kernel.Q.sub_eq, Kernel.Q.mul_eq, Kernel.Q.abs_eq,
    Kernel.Z.natAbs_eq, pow_one]

/-- A sine enclosure with a Taylor argument of magnitude at most four. -/
def sinReduced (x : ℚ) (degree : Nat) : RationalInterval :=
  reducedTrigBounds sinTaylor x degree

/-- A cosine enclosure with the same bounded rational period reduction. -/
def cosReduced (x : ℚ) (degree : Nat) : RationalInterval :=
  reducedTrigBounds cosTaylor x degree

end FloatLib.Numerics.Enclosure
