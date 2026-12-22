/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Text.Parsing
public import FloatLib.Floats.Formats.BinaryInterchange.Model.ExactValue -- shake: keep (public reexport)
public import FloatLib.Numerics.Exact.DecimalText.Notation
import FloatLib.Floats.Formats.BinaryInterchange.Model.Packing.Special

/-!
# Shortest decimal text of binary values

A finite binary value normally prints as the shortest decimal that reads back as the same value.
Short exact values are the exception. A value whose exact decimal has at most `d` significant
digits, where `d` digits always identify a value of the format (17 for binary64, 9 for binary32,
5 for binary16, 4 for bfloat16), prints that exact decimal instead, so `65504` stays `65504` in
binary16 and `3.75` stays `3.75` in an 8-bit format.

The digits come from exact integer arithmetic on the interval of decimals that round to the value.
We find the coarsest decimal grid `10^q` meeting that interval by starting from its width and
climbing, and choose the grid point nearest to the value, ties to even. A value that every larger
magnitude also rounds to (the largest finite value in a direction that truncates overflow, or in
a format whose overflow saturates) has an interval without an upper end, and the search cuts it
at twice the upper end of the gap above the value, which keeps a decimal of one significant digit:
`2e308` is the display of the largest binary64 value toward zero. The parser's own decimal
conversion then converts the candidate in the same direction. It is printed only if that
conversion returns the value, and otherwise the exact decimal expansion is printed.
`Model.parse_format_of_isFinite` proves that the display reads back as the value for every finite
word of an IEEE descriptor in nearest-even. In the other directions and descriptors the check of
the candidate gives a display that reads back, or the exact decimal expansion of the value.

Fixed notation covers `0.0001` up to `10^d`. Smaller and larger values use one leading digit and
an `e` exponent.

The grids are exact: `step` writes `10^q` as a quotient of a power of two and a power of five, so
the first grid of a value of decimal exponent `q` forms `5^q`. In a format with a very wide
exponent field these powers are enormous: the largest finite value of `FloatFormat.ieee 36 10`
has a decimal exponent above ten billion, and its shortest display stops Lean.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model
namespace Shortest

open FloatLib.Numerics

/--
Magnitudes from `low * 2^scale` to `high * 2^scale` that read back as one finite nonzero value,
each end included when its flag is set.
-/
structure Range where
  /-- Least magnitude, as a multiple of `2^scale`. -/
  low : Nat
  /-- Greatest magnitude, as a multiple of `2^scale`. -/
  high : Nat
  /-- Whether `low` itself reads back as the value. -/
  lowIncluded : Bool
  /-- Whether `high` itself reads back as the value. -/
  highIncluded : Bool
  /-- Binary exponent of the unit. -/
  scale : Int

/--
Magnitudes that round in `mode` to the value `significand * 2^exponent`: all of them, except for
a value that every larger magnitude also rounds to (`top`), where the range stops at twice the
upper end of the gap above the value, which holds a decimal of one significant digit.

Neighbors lie one unit `2^exponent` away, except below the first value of a binade, where the
step is half as large (`binadeBottom`). Nearest-even includes both midpoints if and only if the
significand is even, and the directed modes take the half-open gap on the side they round from.
-/
def range (mode : IEEERoundingMode) (negative : Bool) (significand : Nat) (exponent : Int)
    (binadeBottom top : Bool) : Range :=
  let center := 4 * significand
  let below := if binadeBottom then 2 else 4
  let truncating : Range := ⟨center, center + 4, true, false, exponent - 2⟩
  let ceiling : Range := ⟨center - below, center, false, true, exponent - 2⟩
  let gap : Range :=
    match mode with
    | .nearest =>
        let even := significand % 2 == 0
        ⟨center - below / 2, center + 2, even, even, exponent - 2⟩
    | .nearestAway => ⟨center - below / 2, center + 2, true, false, exponent - 2⟩
    | .towardZero => truncating
    | .away => ceiling
    | .up => if negative then truncating else ceiling
    | .down => if negative then ceiling else truncating
  if top then { gap with high := 2 * gap.high, highIncluded := true } else gap

/-- `10^q / 2^scale` as a numerator and a denominator. -/
@[inline] def step (scale q : Int) : Nat × Nat :=
  let twos := q - scale
  (2 ^ twos.toNat * 5 ^ q.toNat, 2 ^ (-twos).toNat * 5 ^ (-q).toNat)

/-- The least multiple of a grid in the interval, from the floor and ceiling of its low end. -/
@[inline] def first (range : Range) (lowFloor lowCeil : Nat) : Nat :=
  if range.lowIncluded then lowCeil else lowFloor + 1

/-- The greatest multiple of a grid in the interval, from the floor and ceiling of its high end. -/
@[inline] def last (range : Range) (highFloor highCeil : Nat) : Nat :=
  if range.highIncluded then highFloor else highCeil - 1

/-- Floor and ceiling of `value * den / num`. -/
@[inline] def bounds (value num den : Nat) : Nat × Nat :=
  let scaled := value * den
  let quotient := scaled / num
  (quotient, if scaled % num = 0 then quotient else quotient + 1)

/--
From the grid `10^q = (num / den) * 2^scale`, lower `q` until the interval contains a multiple.
Returns the grid with the floors and ceilings of both interval ends in its units.
-/
def descend (range : Range) :
    Nat → Int → Nat → Nat → Option (Int × Nat × Nat × Nat × Nat × Nat × Nat)
  | 0, _, _, _ => none
  | fuel + 1, q, num, den =>
      let (lowFloor, lowCeil) := bounds range.low num den
      let (highFloor, highCeil) := bounds range.high num den
      if first range lowFloor lowCeil ≤ last range highFloor highCeil then
        some (q, num, den, lowFloor, lowCeil, highFloor, highCeil)
      else
        descend range fuel (q - 1) num (10 * den)

/--
Coarsen a grid that meets the interval tenfold while the coarser grid still meets it, counting
the steps. Floors and ceilings of the interval ends on the coarser grid are those of the finer
grid divided by ten, so this needs no further exact arithmetic on the ends. Grids that meet the
interval are closed under refinement, so the first miss leaves the coarsest one.
-/
def climb (range : Range) : Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, steps, lowFloor, lowCeil, highFloor, highCeil =>
      (steps, first range lowFloor lowCeil, last range highFloor highCeil)
  | fuel + 1, steps, lowFloor, lowCeil, highFloor, highCeil =>
      let lowFloor' := lowFloor / 10
      let lowCeil' := (lowCeil + 9) / 10
      let highFloor' := highFloor / 10
      let highCeil' := (highCeil + 9) / 10
      if first range lowFloor' lowCeil' ≤ last range highFloor' highCeil' then
        climb range fuel (steps + 1) lowFloor' lowCeil' highFloor' highCeil'
      else
        (steps, first range lowFloor lowCeil, last range highFloor highCeil)

/--
The exponent `⌊e * c⌋` of the first decimal grid of `searchWith` for the binary exponent `e`, where
`c` is `1292913986 / 2^32`, below `log₁₀ 2`, when `e ≥ 0`, and `1292913987 / 2^32`, above it, when
`e < 0`.
-/
def firstGrid (e : Int) : Int :=
  e * (if 0 ≤ e then 1292913986 else 1292913987) / 4294967296

/--
`firstGrid` as compiled code runs it: the same floor on natural numbers, with a shift, so that its
intermediate product stays a machine word for every exponent below `2 ^ 32`.
-/
def Compiled.firstGrid : Int → Int
  | .ofNat e => .ofNat ((e * 1292913986) >>> 32)
  | .negSucc e => -.ofNat (((e + 1) * 1292913987 + 4294967295) >>> 32)

/-- Compiled calls of `firstGrid` run `Compiled.firstGrid`: the two functions are equal. -/
@[csimp] theorem firstGrid_eq_compiled : @firstGrid = @Compiled.firstGrid := by
  funext e
  cases e with
  | ofNat e =>
      simp only [firstGrid, Compiled.firstGrid, Nat.shiftRight_eq_div_pow, Nat.reducePow,
        Int.ofNat_eq_natCast, Int.natCast_nonneg, ite_true]
      omega
  | negSucc e =>
      simp only [firstGrid, Compiled.firstGrid, Nat.shiftRight_eq_div_pow, Nat.reducePow,
        Int.ofNat_eq_natCast, Int.negSucc_eq]
      have hnegative : ¬(0 : Int) ≤ -((e : Int) + 1) := by omega
      simp only [hnegative, ↓reduceIte]
      omega

/--
The multiple of the coarsest decimal grid in the interval that is nearest to `target * 2^scale`,
ties to the even multiple, with the given sign.

The first grid is `10^q` with `q = ⌊e * c⌋` (`firstGrid`), where `2^e` is the interval width
rounded down to a power of two and `c` is one of the two dyadics with 32 fractional bits around
`log₁₀ 2`: `1292913986 / 2^32` below it when `e ≥ 0`, and `1292913987 / 2^32` above it when
`e < 0`. For either sign `e * c ≤ e * log₁₀ 2`, so `10^q ≤ 2^e` and the first grid is no coarser
than the width. A grid finer than the width meets the interval, and so does a grid equal to it
unless the interval is open, so descent checks at most two grids. Climbing then finds the coarsest
grid that meets the interval. For the read-back range of a value with a `p`-bit significand
(`range`) it lies above the first grid by fewer than `p * log₁₀ 2 + 2 + |e| / 2^32` decades, and
climbing works on integers of that many digits. Descent and climbing are exact, so the result does
not depend on the first grid, and both loop bounds come from the exact integers' bit lengths,
without a fixed precision or exponent limit.

The binary logarithm is the argument `log2`: `search` passes core's `Nat.log2`, and the form
that Lean's kernel evaluates passes a logarithm that the kernel computes from the bit length.
-/
@[specialize] def searchWith (log2 : Nat → Nat) (range : Range) (target : Nat)
    (negative : Bool) : Option DecimalText.Decimal :=
  let q := firstGrid ((log2 (range.high - range.low) : Int) + range.scale)
  let (num, den) := step range.scale q
  match descend range (log2 num + 2) q num den with
  | none => none
  | some (q, num, den, lowFloor, lowCeil, highFloor, highCeil) =>
      let (steps, first, last) :=
        climb range (log2 highCeil + 2) 0 lowFloor lowCeil highFloor highCeil
      let scaled := target * den
      let quotient := scaled / num
      let remainder := scaled % num
      let power := 10 ^ steps
      let n := quotient / power
      let rest := quotient % power
      let up :=
        if steps = 0 then 2 * remainder > num ∨ (2 * remainder = num ∧ n % 2 = 1)
        else 2 * rest > power ∨ (2 * rest = power ∧ (remainder ≠ 0 ∨ n % 2 = 1))
      let nearest := if up then n + 1 else n
      some { negative, significand := max first (min last nearest), exponent := q + steps }

/--
The multiple of the coarsest decimal grid in the interval that is nearest to `target * 2^scale`,
ties to the even multiple, with the given sign: `searchWith` with core's binary logarithm.
-/
def search (range : Range) (target : Nat) (negative : Bool) : Option DecimalText.Decimal :=
  searchWith Nat.log2 range target negative

/--
The number of significant decimal digits that always identify a value of the format, one more
than the digits of `2^precision`: 17 for binary64, 9 for binary32, 5 for binary16, 4 for
bfloat16 and 3 for an 8-bit format with four significant bits.
-/
def digits (fmt : FloatFormat) : Nat :=
  Nat.log 10 (2 ^ (fmt.fracWidth + 1)) + 2

/--
Whether `value` is the overflow result of the sign `negative` in `mode` (`directedOverflow`). A
finite one is the largest finite value in a direction that truncates overflow, or in a format whose
overflow saturates, which every larger magnitude reads back as too.
-/
def overflowTop {fmt : FloatFormat} (mode : IEEERoundingMode) (negative : Bool)
    (value : Model fmt) : Bool :=
  decide (directedOverflow fmt negative (mode.overflowRoundsMagnitudeUp negative) = value)

/--
`overflowTop` as compiled code runs it. Every overflow result has one of the two largest exponent
fields, unless it is the NaN of a format with an unsigned zero, so a value of another format below
those fields is answered from its exponent field without forming the overflow result.
-/
def Compiled.overflowTop {fmt : FloatFormat} (mode : IEEERoundingMode) (negative : Bool)
    (value : Model fmt) : Bool :=
  (fmt.encoding == .finiteUnsignedZero || 1 <<< fmt.expWidth ≤ expField value + 2) &&
    Shortest.overflowTop mode negative value

/-- An overflow result has one of the two largest exponent fields, or its format has an unsigned
zero. -/
private theorem overflowTop_fields (fmt : FloatFormat) (negative up : Bool) :
    (fmt.encoding == .finiteUnsignedZero ||
      1 <<< fmt.expWidth ≤ expField (directedOverflow fmt negative up) + 2) = true := by
  have hfour := fmt.four_le_two_pow_expWidth
  have hmax : expField (maxFinite fmt negative) = fmt.maxFiniteExpField := by
    rw [maxFinite, expField_ofFields, Nat.mod_eq_of_lt fmt.maxFiniteExpField_lt_two_pow]
  have hmaxField : 2 ^ fmt.expWidth ≤ fmt.maxFiniteExpField + 2 := by
    cases h : fmt.encoding <;>
      simp only [FloatFormat.maxFiniteExpField, FloatFormat.Encoding.maxFiniteExponent, h] <;>
      omega
  have hones : fmt.expAllOnesNat = 2 ^ fmt.expWidth - 1 := rfl
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.one_shiftLeft]
  unfold directedOverflow nativeOverflow
  cases up <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · right
    rw [hmax]
    exact hmaxField
  · cases h : fmt.encoding
    · right
      cases negative <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [posInf_eq_ofModel_infinity, expField_ofModel_infinity, hones]
        omega
      · rw [negInf_eq_ofModel_infinity, expField_ofModel_infinity, hones]
        omega
    · right
      simp only [propagatedNaN, h, expField_ofFields, hones]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · left
      rfl
    · right
      rw [hmax]
      exact hmaxField

/-- Compiled calls of `overflowTop` run `Compiled.overflowTop`: the two functions are equal. -/
@[csimp] theorem overflowTop_eq_compiled : @overflowTop = @Compiled.overflowTop := by
  funext fmt mode negative value
  unfold Compiled.overflowTop
  cases h : overflowTop mode negative value
  · simp
  · have hvalue : directedOverflow fmt negative (mode.overflowRoundsMagnitudeUp negative) = value :=
      of_decide_eq_true h
    rw [← hvalue, overflowTop_fields]
    rfl

/--
The shortest candidate of `search` for the finite nonzero value `value` with exact value
`exact`, kept only if the parser's value conversion in `mode` returns `value`. The exact decimal
value replaces a candidate that does not.

The value is the top of its read-back range (`range`) when it is the overflow result of its sign
in `mode` (`overflowTop`): the largest finite value in a direction that truncates overflow, or in
a format whose overflow saturates, which every larger magnitude reads back as too.
-/
def verified {fmt : FloatFormat} (mode : IEEERoundingMode) (value : Model fmt)
    (exact : Numerics.Dyadic) : DecimalText.Decimal :=
  let readBack := range mode exact.negative exact.significand exact.exponent
    (fracField value == 0 && 1 < expField value)
    (overflowTop mode exact.negative value)
  match search readBack (4 * exact.significand) exact.negative with
  | some candidate =>
      -- Decimal conversion has no error case, so it has no input text to report.
      match Internal.Value.convertText fmt mode "" (.decimal candidate) with
      | .ok restored =>
          if restored = value then candidate else (DecimalText.ofDyadic exact).compact
      | .error _ => (DecimalText.ofDyadic exact).compact
  | none => (DecimalText.ofDyadic exact).compact

/--
The decimal record displayed for the finite value `value` with exact value `exact`: zero with its
sign, the exact value when it has at most `digits fmt` significant digits, and otherwise the
`verified` shortest decimal.

An exact value with that few digits has a binary exponent within the bounds tested first, so
values far outside them go straight to the search without expanding their exact decimal.
-/
def decimal {fmt : FloatFormat} (mode : IEEERoundingMode) (value : Model fmt)
    (exact : Numerics.Dyadic) : DecimalText.Decimal :=
  if exact.significand = 0 then
    { negative := exact.negative, significand := 0, exponent := 0 }
  else
    let precision := fmt.fracWidth + 1
    let count := digits fmt
    if -((precision + 2 * count : Nat) : Int) ≤ exact.exponent ∧
        exact.exponent ≤ ((2 * precision + 4 * count : Nat) : Int) then
      let exactRecord := (DecimalText.ofDyadic exact).compact
      if exactRecord.significand < 10 ^ count then exactRecord else verified mode value exact
    else
      verified mode value exact

/--
Characters of a displayed decimal record: fixed notation when the leading digit lies between four
places after the point and `count` places before it, otherwise one leading digit and an `e`
exponent. Both read back as the value and sign of the record.
-/
def characters (count : Nat) (record : DecimalText.Decimal) : List Char :=
  let leading := (Nat.log 10 record.significand : Int) + record.exponent
  if -4 ≤ leading ∧ leading < count then record.fixedCharacters
  else record.scientificCharacters

end Shortest
end FloatLib.Floats.Formats.BinaryInterchange.Model
