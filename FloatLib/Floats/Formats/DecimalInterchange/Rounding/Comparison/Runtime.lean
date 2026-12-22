/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.DecimalInterchange.Arithmetic.Runtime
public import FloatLib.Floats.Formats.DecimalInterchange.KernelPath.Runtime
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Comparison.Runtime
public import FloatLib.Numerics.Enclosure.Rational.Runtime
public import FloatLib.Numerics.Order.Bisection.Runtime

/-!
# Rounding a real number that exact comparisons locate, into a decimal format

An exact comparator `compare` locates a real number `r`: `compare c` is the ordering of `r` and
the rational `c`. `ComparisonRounding.round` rounds `r` into a decimal format from such a
comparator alone, in each of the five rounding directions of IEEE 754-2019 §4.3, and delivers
the value with its exception flags. The comparators are those of `Numerics.Exact`, which do not
depend on the radix, so this is the decimal counterpart of the binary
`Model.ComparisonRounding`.

The rounding has four steps. A normal magnitude is first bracketed by decades: the number of
decades above the least normal magnitude is doubled from one until the magnitude lies below
that decade or the doubling passes the quantum range (`decadeBound`). Only a magnitude that the
doubling does not bracket below the range is compared with the first power of ten beyond the
finite range, which settles overflow; a magnitude below the least normal one cannot overflow.
A bisection over the quantum exponents inside the bracket finds the decade of a normal
magnitude, and with it the quantum exponent of the grid there; a magnitude below the least
normal one is on the grid of the least quantum exponent. A bisection over the coefficients finds
the integer part of the magnitude in units of that quantum. Two more comparisons say whether the
magnitude is that grid point, and otherwise on which side of the midpoint of its cell it lies:
these are the guard and sticky bits, from which `MagnitudeRounding.increment` rounds in the
direction. So the powers of ten of the first two steps have at most about twice as many decades
as the magnitude has above the least normal one, whatever the quantum range of the format: in a
layout whose exponent field is 32 bits wide, `1` and `10` are rounded by small powers. A
magnitude billions of decades above the least normal one, an overflow of such a layout
included, forms powers of ten with billions of digits, which stops Lean.

An inexact result is delivered with the least possible quantum exponent, so its coefficient has
all the digits of the precision unless it is subnormal. An exact result, a zero included, is
delivered as the member of its cohort whose quantum exponent is closest to a preferred quantum
exponent that the caller gives, within the quantum range of the format (`preferredCohort`), as
IEEE 754-2019 §5.2 asks.

`inexact` is raised when the magnitude is not a grid point, `underflow` for an inexact result
whose exact magnitude is below the least normal one (tininess is detected before rounding, as
for the other decimal operations), and a rounded magnitude beyond the largest finite one gives
the overflow result of the direction with `overflow` and `inexact`.

`within` makes a comparator cheaper without changing its answers: it decides a comparison from
a rational enclosure of the located number wherever the enclosure decides it. `Rule.deliver`,
`unary` and `binary` apply the rule tables of `Model.ComparisonRounding` (`Rule`, `Operand`) to
decimal data, with the NaN rule of decimal arithmetic: the first NaN operand, quieted, with
`invalid` for a signaling NaN. An operand is read with `Datum.toRat?`, which gives a zero its
value without the power of ten of its quantum exponent, so a zero of any quantum exponent is as
cheap as `+0`.

`Rounding.Comparison.Proof` proves that the result is the correctly rounded value in every
direction.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange

open FloatLib.Numerics

namespace ComparisonRounding

open BinaryInterchange.Model.ComparisonRounding (Rule Operand)
open KernelPath (overflow)

/-- The first power of ten beyond every finite magnitude: `10 ^ (maxQuantum + precision)`. -/
def overflowBound (f : Format) : ℚ :=
  f.minNormal * (10 : ℚ) ^ ((f.maxQuantum - f.minQuantum).toNat + 1)

/--
The doubling search of `decadeBound` from `index`, with `fuel` steps: the first index below
`span + 1`, for the quantum span `span` of the format, at which the located magnitude lies below
`minNormal × 10 ^ index`, the index doubling at each step, and `span + 1` when the doubling
reaches it or the fuel runs out.
-/
def decadeSearch (f : Format) (compare : ℚ → Ordering) : Nat → Nat → Nat
  | 0, _ => (f.maxQuantum - f.minQuantum).toNat + 1
  | fuel + 1, index =>
      if (f.maxQuantum - f.minQuantum).toNat + 1 ≤ index then
        (f.maxQuantum - f.minQuantum).toNat + 1
      else if compare (f.minNormal * (10 : ℚ) ^ index) = .lt then index
      else decadeSearch f compare fuel (2 * index)

/--
An upper bracket, in decades above the least normal magnitude, of a located magnitude: a power of
two from one on whose decade `minNormal × 10 ^ index` lies above the magnitude, or `span + 1` for
the quantum span `span` of the format, where `minNormal × 10 ^ (span + 1)` is `overflowBound`
(`decadeSearch_spec`). The doubling stops at the first power of two above the magnitude, so the
powers of ten that it forms have at most twice the decades of the magnitude above the least
normal one.
-/
def decadeBound (f : Format) (compare : ℚ → Ordering) : Nat :=
  decadeSearch f compare ((f.maxQuantum - f.minQuantum).toNat.log2 + 1) 1

/--
The quantum exponent of the grid at a magnitude from the least normal magnitude up to
`overflowBound`, found by bisection below `decadeBound`: the least quantum exponent plus the
number of decades between the least normal magnitude and the located one.
-/
def quantum (f : Format) (compare : ℚ → Ordering) : Int :=
  let span := (f.maxQuantum - f.minQuantum).toNat
  f.minQuantum + bisect
    (fun index => decide (compare (f.minNormal * (10 : ℚ) ^ index) ≠ .lt))
    (span.log2 + 1) 0 (decadeBound f compare)

/--
The integer part of the located magnitude in units of `10 ^ quantum`, found by bisection over
the coefficients below `10 ^ precision`.
-/
def coefficient (f : Format) (compare : ℚ → Ordering) (quantum : Int) : Nat :=
  bisect (fun candidate => decide (compare ((candidate : ℚ) * (10 : ℚ) ^ quantum) ≠ .lt))
    (f.coefficientBound.log2 + 1) 0 f.coefficientBound

/-- A positive magnitude below `overflowBound`, located on the grid of a decimal format. -/
structure Located where
  /-- The quantum exponent of the grid at the magnitude. -/
  quantum : Int
  /-- The integer part of the magnitude in units of `10 ^ quantum`. -/
  coefficient : Nat
  /-- Whether the rest is at least half a unit. -/
  guard : Bool
  /-- Whether the rest is neither zero nor exactly half a unit. -/
  sticky : Bool
  /-- Whether the magnitude is below the least normal magnitude. -/
  tiny : Bool

/--
Locate a positive magnitude below `overflowBound` on the grid of the format: its quantum
exponent, the integer part of its coefficient, and the place of the rest in the cell.
-/
def locate (f : Format) (compare : ℚ → Ordering) : Located :=
  let tiny := compare f.minNormal == .lt
  let quantum := if tiny then f.minQuantum else quantum f compare
  let coefficient := coefficient f compare quantum
  let unit : ℚ := (10 : ℚ) ^ quantum
  if compare ((coefficient : ℚ) * unit) == .eq then ⟨quantum, coefficient, false, false, tiny⟩
  else
    let half := compare (((coefficient : ℚ) + 1 / 2) * unit)
    ⟨quantum, coefficient, half != .lt, half != .eq, tiny⟩

/--
The outcome of rounding a located magnitude with the sign `negative` in the direction `mode`:
the coefficient or the next one, as the direction decides from the guard and sticky bits, a
carry into the next decade when the coefficient reaches the coefficient bound, and the
overflow result when the quantum exponent then exceeds the largest one. An inexact result keeps
the quantum exponent of the grid, and an exact one is the member of its cohort whose quantum
exponent is closest to `preferred` within the range of the format (`preferredCohort`).
-/
def Located.round (f : Format) (mode : RoundingMode) (negative : Bool) (preferred : Int)
    (located : Located) : Outcome :=
  let rounded :=
    if (mode.toIEEE.magnitudeRounding negative).increment (located.coefficient % 2 == 1)
        located.guard located.sticky then located.coefficient + 1
    else located.coefficient
  let carried : Nat × Int :=
    if rounded = f.coefficientBound then (f.payloadBound, located.quantum + 1)
    else (rounded, located.quantum)
  if f.maxQuantum < carried.2 then overflow f mode negative
  else
    let inexact := located.guard || located.sticky
    { value := if inexact then .finite negative carried.1 carried.2
        else preferredCohort f negative carried.1 carried.2 preferred
      status := { inexact := inexact, underflow := located.tiny && inexact } }

/--
Rounding of a positive magnitude that `compare` locates, with the sign `negative`, in the
direction `mode`: the value with its flags, an exact one at the quantum exponent closest to
`preferred`. Only a magnitude at least the least normal one that `decadeBound` does not bracket
below the quantum range is compared with `overflowBound`.
-/
def roundMagnitude (f : Format) (mode : RoundingMode) (negative : Bool) (preferred : Int)
    (compare : ℚ → Ordering) : Outcome :=
  if compare f.minNormal ≠ .lt ∧ decadeBound f compare = (f.maxQuantum - f.minQuantum).toNat + 1 ∧
      compare (overflowBound f) ≠ .lt then overflow f mode negative
  else (locate f compare).round f mode negative preferred

/--
Rounding of the real number `r` that `compare` locates (`compare c` is the ordering of `r` and
`c`), in the direction `mode`: the value with its flags. An exact result has the quantum
exponent closest to `preferred` that its cohort has in the format: a zero is delivered as `+0`
with `preferred` brought into the quantum range of the format. A negative `r` is rounded by its
magnitude.
-/
def round (f : Format) (mode : RoundingMode) (preferred : Int) (compare : ℚ → Ordering) :
    Outcome :=
  match compare 0 with
  | .eq => { value := preferredCohort f false 0 f.minQuantum preferred }
  | .gt => roundMagnitude f mode false preferred compare
  | .lt => roundMagnitude f mode true preferred fun candidate => (compare (-candidate)).swap

/--
A comparator that answers from a rational enclosure of the located number where the enclosure
decides: a candidate below the enclosure is below the number, one above it is above, and the
comparator is asked only about a candidate inside.
-/
def within (interval : RationalInterval) (compare : ℚ → Ordering) (candidate : ℚ) : Ordering :=
  if candidate < interval.lo then .gt
  else if interval.hi < candidate then .lt
  else compare candidate

/--
The outcome of a rule in a decimal format and a rounding direction. An exact result, an exact
zero included, has the quantum exponent closest to `preferred` that its cohort has in the
format, and an inexact one the least. A rule that rounds a real number asks its comparator
through the enclosure when `enclosure` has one.
-/
def deliver (f : Format) (mode : RoundingMode) (preferred : Int)
    (enclosure : Unit → Option RationalInterval := fun _ => none) : Rule → Outcome
  | .zero negative => { value := preferredCohort f negative 0 f.minQuantum preferred }
  | .infinity negative => { value := .infinity negative }
  | .pole negative => { value := .infinity negative, status := { divideByZero := true } }
  | .invalid => Arithmetic.invalidResult
  | .real compare =>
      round f mode preferred <|
        match enclosure () with
        | some interval => within interval compare
        | none => compare

/-- The operand that a datum is, or `none` for a NaN: a finite datum with its sign and its
exact value (`Datum.toRat?`, which forms no power of ten for a zero), or an infinity. -/
def operand? : Datum → Option Operand
  | x@(.finite negative _ _) => x.toRat?.map (.finite negative)
  | .infinity negative => some (.infinite negative)
  | .nan .. => none

/--
A function of one decimal operand given by its table of rules: a NaN gives that NaN quieted,
with `invalid` when it was signaling, and every other operand the outcome of its rule, with
the enclosure of that operand and an exact result at the quantum exponent closest to
`preferred`.
-/
def unary (f : Format) (rule : Operand → Rule) (mode : RoundingMode) (preferred : Int)
    (x : Datum) (enclosure : Operand → Unit → Option RationalInterval := fun _ _ => none) :
    Outcome :=
  match x with
  | .nan negative signaling payload => Arithmetic.nanResult f negative payload signaling
  | x =>
      match operand? x with
      | some operand => deliver f mode preferred (enclosure operand) (rule operand)
      | none => Arithmetic.invalidResult

/--
A function of two decimal operands given by its table of rules: the first NaN operand quieted,
with `invalid` when an operand is a signaling NaN, and every other pair the outcome of its
rule, with the enclosure of that pair and an exact result at the quantum exponent closest to
`preferred`.
-/
def binary (f : Format) (rule : Operand → Operand → Rule) (mode : RoundingMode)
    (preferred : Int) (x y : Datum)
    (enclosure : Operand → Operand → Unit → Option RationalInterval := fun _ _ _ => none) :
    Outcome :=
  match x, y with
  | .nan negative signaling payload, y =>
      Arithmetic.nanResult f negative payload (signaling || y.isSignaling)
  | _, .nan negative signaling payload => Arithmetic.nanResult f negative payload signaling
  | x, y =>
      match operand? x, operand? y with
      | some left, some right => deliver f mode preferred (enclosure left right) (rule left right)
      | _, _ => Arithmetic.invalidResult

end ComparisonRounding

end FloatLib.Floats.Formats.DecimalInterchange
