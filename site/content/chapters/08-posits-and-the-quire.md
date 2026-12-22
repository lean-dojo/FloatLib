---
number: "08"
slug: posits-and-the-quire
title: Posits and the quire
summary: "Posits concentrate precision near one, and the quire accumulates their products exactly within a proved capacity."
phases: [posits]
---

The successor of $1$ in binary32 is $1+2^{-23}$. In a 32-bit posit it is $1+2^{-27}$. Both occupy four bytes. Where do the extra four bits of precision near one come from, and what do we give up farther away?

A posit uses a variable-length field called the *regime*. Near one the regime is short, leaving more bits for the fraction. We can see the tradeoff by decoding a few words. For a dot product we have another option: the *quire* holds exact products and sums until we convert the result back to a posit, provided the running sum fits [@positStandard2022].

## The posit number system

We can start with the same experiment we used for [IEEE binary formats](#/chapter/ieee-binary-formats). We choose a format by its Lean type and ask for the value of a stored word. `Posit32` is short for `ExecFloat.Posit (bits := 32)`, and FloatLib also provides `Posit8`, `Posit16` and `Posit64`. The standard takes the width as a parameter. For a finite value, `toRat?` returns its exact rational value wrapped in `some`.

```lean
open FloatLib.Floats

def x : Posit32 := 1.5
def y : Posit32 := 2.25
def z : Posit32 := x * y + (x + y)

#eval ExecFloat.Posit.toRat? z
-- some (57 / 8)

#eval ExecFloat.Posit.toRat? (.ofRat (1 / 3) : Posit8)
-- some (11 / 32)
```

The exact value of `z` is $57/8$. Every intermediate fits, so $1.5 \cdot 2.25 + (1.5 + 2.25) = 7.125 = 57/8$ comes out exactly. A literal, or `.ofRat` for any rational, rounds once from the exact value, so in eight bits the last line's one third lands on $11/32$.

## Tapered precision

`ExecFloat.Posit.next` gives the next posit up, so the gap shows how fine the grid is. Near one the regime run is a single bit and the fraction gets most of the word:

```lean
def one : Posit32 := 1

#eval ExecFloat.Posit.toRat? one
-- some 1
#eval ExecFloat.Posit.toRat? (ExecFloat.Posit.next one)
-- some (134217729 / 134217728)
```

Subtracting one from this value gives us the spacing, $2^{-27}$. Here we have 28 significand bits where binary32 has 24. At the two ends of the range, `next 0` is the smallest positive posit, and `prior nar`, one word below NaR, is the largest:

```lean
#eval ExecFloat.Posit.toRat? (ExecFloat.Posit.next (0 : Posit32))
-- some (1 / 1329227995784915872903807060280344576)
#eval ExecFloat.Posit.toRat? (ExecFloat.Posit.prior (ExecFloat.Posit.nar : Posit32))
-- some 1329227995784915872903807060280344576
```

The answers are reciprocals, $2^{\pm 120}$, and out here the regime occupies almost all the available bits. If we count up through the words one at a time, wrapping around at the end, NaR comes right after the largest positive posit, which is why `prior nar` lands on it. Binary32 reaches about $2^{128}$ and, through subnormals (its extra-small numbers near zero), $2^{-149}$.

[Figure 8.1](#/chapter/posits-and-the-quire/figure-ch14-tapered-precision) follows that trade across every binade, the stretch between two neighbouring powers of two. Near the extremes the regime leaves too few exponent bits to reach every binade, so gaps mark binades with no positive posit and isolated ticks those with just one.

![Two step lines against magnitude from 2^-150 to 2^150. The posit32 line is a tent: 28 bits from 2^-4 to 2^4, one bit less every four binades, down to 2 bits near 2^-108 and 2^108, with isolated ticks at 1 bit out to 2^-120 and 2^120. The binary32 line is flat at 24 bits from 2^-126 to 2^127 and drops through the subnormal range to 1 bit at 2^-149](assets/ch14-tapered-precision.png "Significand bits of posit32 and binary32 by magnitude. The vertical axis counts the fraction bits plus one, and the horizontal axis is logarithmic. A posit32 has 28 significand bits at 1 and 12 at 2^64, and binary32 has 24 at both. A tick marks a binade that holds exactly one posit, and a gap marks a binade that holds none.")

In 16 bits the taper, the way precision thins out away from one, shows at ordinary sizes: the posit after 4096 is 4112, a spacing of 16, or 8 fraction bits where binary16, the 16-bit IEEE float, has 10.

```lean
#eval ExecFloat.Posit.toRat? (ExecFloat.Posit.next (4096 : Posit16))
-- some 4112
```

De Dinechin, Forget, Muller, and Uguen discuss this dependence on magnitude [@deDinechinPosits2019]. It has a practical side: a change of units changes the available precision. Store 4096 meters in a `Posit16` and the spacing is 16 meters. Store the same distance as 4.096 kilometers and the regime run is back to a single bit, with 11 fraction bits and a spacing under two meters.

## Width and dynamic range

Where does the taper come from? To find out we'll read the bits, but first let's name a format. Gustafson and Yonemoto's 2017 proposal [@gustafsonYonemoto2017] wrote formats as `posit<n, es>`, with `es`, for exponent size, the maximum exponent width. The 2022 standard fixes `es` at two, so the width alone names a format. An individual word can have room for fewer than two exponent bits. Our posit descriptor [[FloatLib.Floats.Formats.Posit.Format]], the record of a format's parameters, is one natural number with a proof that it's at least 2, the smallest width where zero, one, NaR and minus one all exist. `decide` supplies the proof for a numeral, and `{ bits := 1 }` fails with `a posit format requires bits ≥ 2`. We can ask a descriptor for the rest:

```lean
example : (ExecFloat.Posit.descriptor 32).payloadBits = 31 := rfl
example : (ExecFloat.Posit.descriptor 32).exponentBits = 2 := rfl
example : (ExecFloat.Posit.descriptor 32).regimeExponentStep = 4 := rfl
example : (ExecFloat.Posit.descriptor 32).oneCodeNat = 0x40000000 := by decide
```

Everything else in the [posit descriptor](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/Formats/Posit/Descriptor.lean) follows from the width. A regime step is worth 4 in the binary exponent, so a factor of 16 in value. The posit for one is `0x40000000`: sign 0, regime `10`, exponent `00` and a zero fraction. The width picks the storage too, from a `UInt8` to two `UInt64` limbs, the pieces a wide number is split into, through 128 bits, with the exact-width model beyond.

Each format comes in two forms. The model, [[FloatLib.Floats.Formats.Posit.Model]], is a `BitVec` of the format's width that the proofs reason about, and the configured type, like `Posit32`, is the one we compute with. Every operation on every storage type is proved equal to the same model, and `#float_info Posit32` tells us which kernel, the code doing the arithmetic, ran.

## Decoding the regime, exponent and fraction

The top bit is the sign, and a negative value is stored as the two's complement of the whole word, the usual way computers store negative integers, so our [posit decoder](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/Formats/Posit/Model/Decode.lean) first gets the magnitude back:

$$
m = \begin{cases} w & \text{if the sign bit is } 0, \\ 2^n - w & \text{otherwise.} \end{cases}
$$

The low $n-1$ bits of $m$ begin with the regime. This run of identical bits ends at the first opposite bit, called the terminator, or at the end of the word. A run of $r$ ones encodes $k=r-1$, and a run of $r$ zeros encodes $k=-r$. Each increment of $k$ multiplies the value by $16$. Longer regimes leave fewer bits for the exponent and fraction. After the regime come up to two exponent bits $e$, with missing bits treated as zero, followed by an $f$-bit fraction $F$. The word denotes

$$
(-1)^s \cdot (2^{f} + F) \cdot 2^{4k + e - f},
$$

with $s$ the sign bit of $w$. `decodeExact` sorts every model word into zero, NaR, or finite with its fields. Take the 8-bit word `0x6C`. Its payload, the bits after the sign, is `1101100`: two regime ones and a terminator ($k = 1$), exponent `11` ($e = 3$) and fraction `00`. If we run

```lean
open FloatLib.Floats.Formats.Posit in
#eval (Model.ofNatBits (format := ExecFloat.Posit.descriptor 8) 0x6C).decodeExact
-- FloatLib.Floats.Formats.Posit.Model.ExactValue.finite
--   { negative := false,
--     regimeBit := true,
--     regimeRunLength := 2,
--     regimeValue := 1,
--     usedExponentBits := 2,
--     exponentField := 3,
--     fractionBits := 2,
--     fractionField := 0,
--     significand := 4,
--     scale := 5 }
```

we get each field back, and `0x6C` is $4 \cdot 2^5 = 128$. [Figure 8.2](#/chapter/posits-and-the-quire/figure-ch14-posit-layout) sets it beside one, `0x40`, and the extreme words `0x01` and `0x7F`, which are nothing but regime. Decoding those two gives the ends of the range, so an 8-bit posit runs from $2^{-24}$ to $2^{24}$. And `0x80`, the sign bit on its own, is NaR, which has no dyadic value, no integer times a power of two for `toDyadic?` to report.

![Four rows of eight bit cells. 0x01 is a sign bit 0, six regime zeros and a terminating 1, with k = −6 and the value 2^-24. 0x40 is a sign bit, one regime bit, a terminator, exponent bits 00 and fraction bits 000, the value 1. 0x6C is a sign bit, two regime ones, a terminator, exponent bits 11 and fraction bits 00, the value 4 × 2^5 = 128. 0x7F is a sign bit and seven regime ones, with k = 6 and the value 2^24](assets/ch14-posit-layout.png "Four 8-bit posit words with their fields, most significant bit on the left and smallest value at the top. With regime value k, exponent e and f fraction bits that hold F, the value is (2^f + F) × 2^(4k + e − f). The longer the regime run, the fewer bits are left for the exponent and the fraction, and the two extreme words are regime only.")

```lean
open FloatLib.Floats.Formats.Posit in
#eval (Model.ofNatBits (format := ExecFloat.Posit.descriptor 8) 0x01).toDyadic?
-- some { negative := false, significand := 1, exponent := -24 }
open FloatLib.Floats.Formats.Posit in
#eval (Model.ofNatBits (format := ExecFloat.Posit.descriptor 8) 0x7F).toDyadic?
-- some { negative := false, significand := 1, exponent := 24 }
open FloatLib.Floats.Formats.Posit in
#eval (Model.ofNatBits (format := ExecFloat.Posit.descriptor 8) 0x80).toDyadic?
-- none
```

## Text, widening and conversion

### Decimal text

A finite posit's denominator is a power of two, so its decimal expansion terminates: $3\cdot2^{-3}=375\cdot10^{-3}$ prints as `0.375`. `Model.display` and the configured `ToString` print that exact decimal, and parsing reads a decimal exactly and rounds once. We prove every word at every valid width comes back from its text, NaR included, and on the configured type for any lawful codec, any way of packing words into storage that obeys the codec laws. The text is the exact value, not the shortest string that reads back to the same word, so it can be long: minPos of an 8-bit posit, $2^{-24}$, prints as `59604644775390625e-24`. Fractional trailing zeros are dropped, and a tiny magnitude switches to a decimal exponent when that is shorter.

### Exact widening

Widening, moving to a posit with more bits, appends zeros: the 8-bit `0x6c` becomes `0x6c00` in 16 bits, which is 128 too. We prove this for every source width and every wider destination, NaR included, and for a finite source we prove it agrees with exact decoding followed by rounding. On the configured type both hold for every lawful storage codec.

### Conversion to integers

Integers come with one catch, and it isn't the rounding. Integer conversion rounds to nearest with ties to even, so $1.5$ and $2.5$ both go to 2. The standard signals failure with a sentinel, a special result word: the one with only its most significant bit set. But a signed minimum or an unsigned $2^{w-1}$ is that same word as a successful result. Our sentinel theorems describe both cases, and the word alone can't tell us whether the conversion failed. `floor`, `ceil` and `nearestInt` return representable integers with exact values proved at every width, and `nearestInt_spec` adds the half-unit error bound and the even tie rule.

## Posit rounding

A result that lands between two posits has to round, and there's one rounding mode, an odd one. Between adjacent $n$-bit posits $U$ and $W$, Section 4.1 of the standard puts the boundary at the $(n+1)$-bit posit encoded as $U$ followed by a one bit, with ties going to the even low bit. If the extra bit lands in the fraction, that's the midpoint. If it lands in the exponent field, it isn't, so [[FloatLib.Floats.Formats.Posit.Model.roundRat]] takes the boundary from `nextPrecision`, the format with one more bit, and never averages.

The two largest positive 8-bit posits show how odd it gets. Code `0x7e` is `0 111111 0`, with no room for an exponent, so its value is $2^{4\cdot5}=2^{20}$, and `0x7f` is $2^{24}$. Append a one to the lower word and read it as a 9-bit posit:

$$
\underbrace{0}_{\text{sign}}\;
\underbrace{111111}_{k=5}\;
\underbrace{0}_{\text{terminator}}\;
\underbrace{1}_{\text{exponent prefix}}
\quad\longmapsto\quad 2^{4\cdot5+2}=2^{22}.
$$

The extra one is the high exponent bit, so the threshold is $2^{22}$, not the midpoint $17\cdot2^{19}$. Now round $2^{23}$. It's above the threshold and goes to `0x7f`, though its distances to the lower and upper neighbours are $7\cdot2^{20}$ and $8\cdot2^{20}$. In this case the rounding rule selects the more distant neighbour.

**Note:** Agreeing with `roundRat` guarantees the standard's boundary rule, not nearest-value rounding, so an IEEE half-ulp argument, which bounds the error by half the gap between neighbours, doesn't carry over as is.

## The extremes of the posit range

Nothing overflows to infinity or underflows to zero: nonzero magnitudes beyond either end round to the smallest or largest positive posit. This is saturation, and we can watch it by starting from $10^{39}$:

```lean
def big : Posit32 := 1000000000000000000000000000000000000000

#eval ExecFloat.Posit.toRat? big
-- some 1329227995784915872903807060280344576
#eval ExecFloat.Posit.toRat? (big * big)
-- some 1329227995784915872903807060280344576
#eval ExecFloat.Posit.toRat? ((1 : Posit32) / big / big)
-- some (1 / 1329227995784915872903807060280344576)
```

Every answer is $2^{\pm 120}$. The literal saturates, squaring stays put, and dividing one by it twice stops at the smallest positive word, never zero.

## Not a Real (NaR)

Some results, like a division by zero, have no real value. Posits get by with two special words. The all-zero word is the only zero, and the word with only the sign bit set is NaR, "not a real". There's no negative zero, infinity, NaN payload or subnormal. NaR is the `notAReal` value of `NumericalValue Rat`, FloatLib's type for what a word means, and `toRat?` returns `none` for NaR alone:

```lean
#eval ExecFloat.Posit.toNatBits (ExecFloat.Posit.nar : Posit32)
-- 2147483648
#eval ExecFloat.Posit.toRat? (ExecFloat.Posit.nar : Posit32)
-- none
```

NaR spreads through arithmetic, and division by zero and the square root of a negative number produce it. `isNaR` tests for it:

```lean
#eval ExecFloat.Posit.isNaR (x / 0)
-- true
#eval ExecFloat.Posit.isNaR (ExecFloat.sqrt (0 - x))
-- true
#eval ExecFloat.Posit.isNaR (x + ExecFloat.Posit.nar)
-- true
```

What about an IEEE infinity or NaN coming in? Section 6.5 of the standard converts IEEE infinities and NaNs to NaR and both signed zeros to zero. Our default [conversion context](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/Formats/Posit/Configured/Conversion/Runtime.lean), the policies a conversion follows, does the same, using `toNaR` for both `InfinityPolicy` and `ExceptionalPolicy` and setting `mappedSpecial := true` whenever it maps an infinity or NaN. If we'd rather have a number for an infinity, `saturate` clamps to signed `maxPos` and sets `inexact`, `overflow`, `saturated` and `mappedSpecial`. And to make infinity or NaN fail, pass a rejection context to `cast` as its `context` option:

```lean
example : ExecFloat.Posit.Conversion.Context :=
  { infinity := .reject, exceptional := .reject }
```

## Refinement of posit arithmetic

Correct arithmetic means computing the exact result and rounding it once, and that's what our [reference definitions](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/Formats/Posit/Arithmetic/Spec.lean) do. [[FloatLib.Floats.Formats.Posit.Model.Spec.addition]] adds the operands as `Rat` and calls `roundRat`, `div` returns NaR for a zero divisor, and `fma`, the fused multiply-add, rounds the exact $a \cdot b + c$. `roundSqrtRat` compares the radicand, the number under the root, with squared posit boundaries, since a square root needn't be rational. Host `Float`, the processor's floating-point type, appears nowhere. The public theorems say the operations we run equal their specifications:

```lean
example (a b : Posit32) :
    ExecFloat.add a b = ExecFloat.Spec.add a b :=
  ExecFloat.Proof.add_eq_spec a b

example (a : Posit32) :
    ExecFloat.sqrt a = ExecFloat.Spec.sqrt a :=
  ExecFloat.Proof.sqrt_eq_spec a

example (a b c : Posit32) :
    ExecFloat.fma a b c = ExecFloat.Spec.fma a b c :=
  ExecFloat.Proof.fma_eq_spec a b c
```

Behind those three examples, [[FloatLib.Floats.ExecFloat.Proof.add_eq_spec]] and its companions tie the specifications to certified kernels that work in integers and dyadics, never `Rat`. Division uses one integer division and an exact remainder test for the sticky bit, the record of nonzero discarded bits, which [[FloatLib.Floats.Formats.Posit.Model.DirectDyadicQuotient.round_eq_reference]] proves agrees with the specification, and square root works the same way.

## Ordering and adjacent posits

Can we order two posits without decoding their regimes? If we read the words as two's-complement integers, their order already agrees with the posit order, with NaR least. The [`LinearOrder` instance](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/Formats/Posit/Comparison.lean), which tells Lean that any two posits can be compared, is defined through `signedCode`, and `compareLess_eq_true_iff` says the executable comparison agrees with that order, so NaR is ordered without a rational value. Both of these come out `true`:

```lean
#eval decide ((ExecFloat.Posit.nar : Posit32) < 0)
-- true
#eval decide (x < y)
-- true
```

`next` and `prior` step the word by one, wrapping around, and `prior_next` proves they undo each other. Words and values match one to one, so `Model format` gets a `FinEnum` instance listing all $2^n$ elements. An exhaustive round-trip check covers widths 2 through 8: every word other than NaR decodes and rounds back to itself, and NaR has its own closed theorems. In Lean they look like this:

```lean
example (a : Posit32) : ExecFloat.Posit.prior (ExecFloat.Posit.next a) = a :=
  ExecFloat.Posit.prior_next a

open FloatLib.Floats.Formats.Posit in
example : FinEnum.card (Model (ExecFloat.Posit.descriptor 8)) = 256 :=
  Model.finEnum_card _
```

## Exact accumulation in the quire

A dot product accumulated in a posit can lose precision at each step. A quire uses a fixed-point unit equal to the square of the smallest positive posit, so every posit product is an integer multiple of that unit. As long as the running sum fits, we can accumulate all the products exactly and round once when we convert the sum back to a posit.

For an $n$-bit posit the standard fixes a two's-complement word of $16n$ bits whose least significant bit is worth $2^{16 - 8n}$, 512 bits at a scale of $2^{-240}$ for `Posit32`. The most negative word is quire NaR, and the bits above the largest product in [Figure 8.3](#/chapter/posits-and-the-quire/figure-ch14-quire) are headroom for carries.

![One bar for the 512 bits of the quire, most significant bit on the left: a sign bit, 31 carry-guard bits, 240 integer bits and 240 fraction bits. Ticks mark bit 480 with weight 2^240, bit 240 with weight 1 and bit 0 with weight 2^-240](assets/ch14-quire.png "The 512-bit quire of posit32 as a fixed-point word whose bit 0 is worth 2^-240. The largest product of two posit32 values is 2^240, which lands on bit 480, the lowest of the 31 carry-guard bits. The guard takes up the carries of a sum, so starting from zero, any sum of fewer than 2^31 finite products is exact.")

```lean
open FloatLib.Floats.Formats.Posit in
example : Quire.width (ExecFloat.Posit.descriptor 32) = 512 := rfl
open FloatLib.Floats.Formats.Posit in
example : Quire.scaleExponent (ExecFloat.Posit.descriptor 32) = -240 := by decide
```

### Accumulating products

The model quire is [[FloatLib.Floats.Formats.Posit.Quire.Model]], a `FixedInt` (a signed integer of fixed width), and the configured `ExecFloat.Posit.Quire (bits := n)`, `Quire32` for `Posit32` and so on, shares the posit's width, so mixing widths is a type error. The names say what they do. `qMulAdd`, quire multiply-add, adds the exact product of two posits, and `qToP`, quire to posit, rounds back to a posit. Start from the empty quire with `x` and `y` from the first example:

```lean
def q0 : Quire32 := ExecFloat.Posit.Quire.zero
def q1 : Quire32 := ExecFloat.Posit.Quire.qMulAdd q0 x y
def rounded : Posit32 := ExecFloat.Posit.Quire.qToP q1

#eval ExecFloat.Posit.Quire.toRat? q1
-- some (27 / 8)
#eval ExecFloat.Posit.toRat? rounded
-- some (27 / 8)
```

We get $27/8$ both times. It goes in exactly and, being a posit itself, comes back unchanged.

### A dot product with cancellation

Suppose we sum the 16-bit posit products $4096 \cdot 1$, $1 \cdot \tfrac{1}{2}$, and $4096 \cdot (-1)$, which come to $\tfrac{1}{2}$. If we use posit fused multiply-adds, the partial sum $4096.5$ rounds to 4096, where the spacing is 16, so the answer is 0. In the quire nothing rounds until the end:

```lean
def a1 : Posit16 := 4096
def b1 : Posit16 := 1
def a2 : Posit16 := 1
def b2 : Posit16 := 0.5
def a3 : Posit16 := 4096
def b3 : Posit16 := -1

def naive : Posit16 := ExecFloat.fma a3 b3 (ExecFloat.fma a2 b2 (a1 * b1))
#eval ExecFloat.Posit.toRat? naive
-- some 0

def exact : Quire16 :=
  ExecFloat.Posit.Quire.qMulAdd
    (ExecFloat.Posit.Quire.qMulAdd
      (ExecFloat.Posit.Quire.qMulAdd ExecFloat.Posit.Quire.zero a1 b1) a2 b2) a3 b3
#eval ExecFloat.Posit.Quire.toRat? exact
-- some (1 / 2)
#eval ExecFloat.Posit.toRat? (ExecFloat.Posit.Quire.qToP exact : Posit16)
-- some (1 / 2)
```

To see where the two computations diverge, consider the integer coefficients in the quire. At width 16 the quire has 256 bits and scale $2^{-112}$, and dividing each product by the scale gives

$$
4096 \longmapsto 2^{124},\qquad
\tfrac12 \longmapsto 2^{111},\qquad
-4096 \longmapsto -2^{124}.
$$

After the second product the coefficient, the integer the quire stores, is $2^{124}+2^{111}$, the third cancels bit 124, and $2^{111}$ decodes to $\tfrac12$. The `Posit16` partial sum, with eight fraction bits at 4096, loses the half for good (cancelling the large products first would have saved it). The quire saves it in either order, provided the coefficient stays in range.

### Correctness of quire accumulation

Conversion into the quire is exact for every posit at every valid width, with no side conditions. [[FloatLib.Floats.Formats.Posit.Quire.Model.toRat?_pToQ]] says `(pToQ v).toRat? = v.toRat?`, and `toRat?_pToQ` says the same on the public type:

```lean
example (v : Posit32) :
    ExecFloat.Posit.Quire.toRat? (ExecFloat.Posit.Quire.pToQ v) = ExecFloat.Posit.toRat? v :=
  ExecFloat.Posit.Quire.toRat?_pToQ v
```

Adding a product is exact while the sum stays in range. Take ordinary operands and an ordinary accumulator, none of them NaR. If the new coefficient is an `OrdinaryCoefficient`, one that fits without reaching the NaR word, the quire denotes the old value plus the exact product ([[FloatLib.Floats.Formats.Posit.Quire.Model.toRat?_qMulAdd_of_ordinary]]), and if it isn't, we get quire NaR ([[FloatLib.Floats.Formats.Posit.Quire.Model.qMulAdd_eq_nar_of_not_ordinary]]). A NaR operand or accumulator gives quire NaR as well. Coming back out is one rounding: `qToP` of an ordinary quire is `roundRat` of its exact value, and quire NaR gives posit NaR ([[FloatLib.Floats.Formats.Posit.Quire.Model.qToP_eq_roundRat]]). So within range, the only rounding error in a dot product is the one at the end.

```lean
open FloatLib.Floats.Formats.Posit in
example (q : Quire.Model (ExecFloat.Posit.descriptor 32)) :
    Quire.Model.qToP q =
      match q.toRat? with
      | some rational => Model.roundRat _ rational
      | none => Model.nar _ :=
  Quire.Model.qToP_eq_roundRat q
```

### Capacity of the quire

The capacity bound follows by considering the largest possible product. The largest posit squared, $2^{240}$, sits at bit 480 of the 512-bit word, the lowest of the standard's 31 carry-guard bits, and $2^{31}$ copies of it come to $2^{16n - 1}$ units, one past the largest ordinary coefficient. So fewer than $2^{31}$ exact products fit, and that bound is tight. The standard reads two ways here, though, "at most $2^{31}$ terms" in Section 3.2 and "length less than $2^{31}$" in Section 4.2, and the proof takes the second.

For posit addends the limit is $2^{23 + 4n}$, the standard's quire sum limit, the least number of additions that can overflow, so fewer is safe. In Lean they're `productSumTermLimit` and `positSumTermLimit`, the standard's term limits, both exclusive. Our [capacity proof](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/Formats/Posit/Quire/Capacity.lean) bounds what one posit or product can contribute, and the [accumulation proof](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/Formats/Posit/Quire/Accumulation.lean) carries those bounds through a loop, giving both.

Below those limits, [[FloatLib.Floats.Formats.Posit.Quire.Model.toRat?_foldMulAdd_zero]] and `toRat?_foldAddP_zero` prove that folding from the zero quire, adding the terms one at a time, never produces NaR and denotes the exact sum. On the public type `toRat?_foldl_qMulAdd_zero` needs only the length bound and `exactProducts?` returning `some`, which says no input is NaR:

```lean
open FloatLib.Floats.Formats.Posit in
example (pairs : List (Posit32 × Posit32)) (products : List Rat)
    (hproducts : ExecFloat.Posit.Quire.exactProducts? pairs = some products)
    (hlength : pairs.length < Quire.Model.productSumTermLimit) :
    ExecFloat.Posit.Quire.toRat?
        (pairs.foldl (fun quire pair => ExecFloat.Posit.Quire.qMulAdd quire pair.1 pair.2)
          ExecFloat.Posit.Quire.zero) =
      some products.sum :=
  ExecFloat.Posit.Quire.toRat?_foldl_qMulAdd_zero pairs products hproducts hlength

open FloatLib.Floats.Formats.Posit in
example : Quire.Model.productSumTermLimit = 2 ^ 31 := rfl
```

A longer loop needs a tighter coefficient bound or an `isNaR` check on the result. Exact accumulators aren't special to posits, either. Kulisch [@kulisch2013] argued for one for IEEE formats for decades, so a benchmark that gives only one format a quire can't credit the difference to the formats alone.

## Roots and powers

Beyond the basic operations the rule is the same: keep the intermediate exact and round once. Our [algebraic API](https://github.com/lean-dojo/FloatLib/tree/main/FloatLib/Floats/Formats/Posit/Algebraic) has `rSqrt`, the reciprocal square root, `hypot`, the fused triple product `fMM`, and integer roots and powers. Take `hypot`, named for the hypotenuse it computes: it rounds neither square of $x^2+y^2$. `fMM` earns its keep at the edges of `Posit32`. With $M$ the largest positive value and $m=1/M$ the smallest, two ordinary multiplications saturate $M \cdot M$ to $M$ and then give $M \cdot m=1$, off by a factor of $2^{120}$, while `fMM` rounds the exact product once, to $M$.

Roots first, since they're the easy part. `rootN` takes positive and negative integer degrees, with the same boundary and tie rules as everything else. Degree zero gives NaR, and a negative input has a real root only for an odd degree.

Powers are trickier. `powInt` rounds the exact integer power once, and `compound` rounds $(1+x)^n$ without rounding $1+x$ first. A power too long to write out, such as $2^{(2^{40})}$, is placed against the posit boundaries without being formed, and so is a root of large degree. Integer exponent zero is the constant-one operation on every finite input, so `compound (-1) 0` and `powInt 0 0` return one, as our [integer-power theorems](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/Formats/Posit/Algebraic/Power/Proof.lean) state, and NaR propagates even then. Two-posit `pow` also takes nonintegral exponents, but a negative base needs an integral exponent, and zero with a nonpositive exponent gives NaR. Our proofs connect `pow`'s in-domain results to `Model.RealRounding.round`, the standard's rounding rule with nonzero saturation.

**Note:** `pow 0 0` is NaR while `powInt 0 0` is one, so swapping one API for the other can change a program's result.

## Exponentials and logarithms

The boundary comparisons behind `pow` also give proved $2^x$, $10^x$ and their minus-one variants. For every finite input the [rational-power theorems](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/Formats/Posit/Algebraic/RationalPower/Proof.lean) identify the result with one rounding of the exact real expression, so $2^x-1$ and $10^x-1$ subtract before rounding. We also checked all four functions on every encoding at widths 2 through 8 against [an independent posit rounder using MPFR enclosures](https://github.com/lean-dojo/FloatLib/blob/main/tests/oracles/posit_functions.py). The [base-two and base-ten logarithms](https://github.com/lean-dojo/FloatLib/tree/main/FloatLib/Floats/Formats/Posit/Logarithm) have real-rounding proofs too, `log2Plus1` and `log10Plus1` included.

The [natural-function API](https://github.com/lean-dojo/FloatLib/tree/main/FloatLib/Floats/Formats/Posit/Elementary) adds `exp`, `expMinus1`, `log` and `logPlus1`, whose [configured proofs](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/Formats/Posit/Configured/Elementary/Proof.lean) show each one equals the real function followed by posit rounding. For `x` decoding to a rational $q>-1$, `logPlus1_eq_real` says the output decodes to

$$
\operatorname{RealRounding.round}\bigl(\log(1+q)\bigr).
$$

Why not just take the logarithm of `1 + x`? At 32 bits $x=2^{-30}$ is representable, but `1 + x` rounds to one, whose logarithm is zero. `logPlus1 x` rounds the logarithm of the exact $1+2^{-30}$, which is just below $2^{-30}$ and rounds to $2^{-30}$: the addition is fused, so nothing rounds to one first. `expMinus1` likewise subtracts before rounding.

How far do the real-rounding proofs reach? Every finite input in the domain, extreme magnitudes and saturation included. `log` requires a positive input, `logPlus1` an input greater than $-1$, and invalid inputs or NaR give NaR.

### Rounding a value specified by enclosures

To round $\exp(1/2)$, FloatLib computes a rational enclosure: lower and upper bounds containing the exact value. `Numerics.Enclosure.exp` computes the bounds, and `Numerics.Enclosure.contains_exp` proves containment. At degree five, both endpoints round to the same eight-bit posit:

```lean standalone
import FloatLib.Floats.Formats.Posit.Rounding.Enclosure.Proof

open FloatLib.Numerics
open FloatLib.Floats.Formats.Posit

def format8 : Format := { bits := 8 }

#eval (Model.Enclosure.roundPositive? format8
  (Enclosure.exp (1 / 2) 5)).map Model.toNatBits
-- some 69
```

Decimal `69` is `0x45`, which decodes to $13/8 = 1.625$, the eight-bit posit nearest $\exp(1/2) \approx 1.6487$. Rounding is monotone, so the whole enclosure rounds to that word, and we prove this for any accepted exponential enclosure at any supported width. If the endpoints disagree, the check returns `none` and we need tighter bounds. The logarithm comparator doubles the degree until the boundary falls outside the enclosure, but if the value equalled a boundary, the trap would shrink around it forever.

Our [transcendence proof](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Numerics/Enclosure/Elementary/Transcendental.lean) shows that the exponential of a nonzero rational is transcendental, a root of no nonzero integer polynomial, building on Mathlib's Lindemann-Weierstrass analysis with no extra axioms. The [irrationality proofs](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Numerics/Enclosure/Elementary/Irrational.lean) derive irrationality of that exponential and of the logarithm of a positive rational other than one ($\log 1=0$ is handled on its own), the [termination proof](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Numerics/Enclosure/Elementary/Termination.lean) shows that a separating enclosure exists, and the [comparison algorithm](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Numerics/Exact/Elementary/Runtime.lean) uses it to define total comparisons.

Cached Taylor enclosures for nonzero arguments in $[-8,8]$ are proved equal to the originals by the [cache theorem](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Numerics/Enclosure/Comparison/Cache.lean). Speed is another matter. We proved that the search terminates, not that it's fast, and a hard comparison can need large rational calculations. These aren't the approximate [binary transcendental kernels](#/chapter/elementary-functions/approximations-to-transcendental-functions) that our testing chapter measures.

## Trigonometric functions

Evaluating a trigonometric function at a large argument requires subtracting whole turns $2k\pi$ to bring the angle close to zero. If the approximation $p$ to $\pi$ satisfies $|\pi-p|\leq\varepsilon$, replacing $x-2k\pi$ by $x-2kp$ can add an error as large as $2|k|\varepsilon$, so our sine and cosine enclosures carry that error into their bounds, and their convergence proofs don't assume the period count settles down.

The [trigonometric API](https://github.com/lean-dojo/FloatLib/tree/main/FloatLib/Floats/Formats/Posit/Trigonometric) gives us `sin`, `cos` and `tan` in radians and their principal inverses `arcSin`, `arcCos` and `arcTan`. Model and configured `*_eq_real` theorems identify the result with one posit rounding of the real function, and the [comparison proofs](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Numerics/Exact/Trigonometric/Proof.lean) establish which side of each rational boundary the real value lies on.

Inverse sine and cosine accept $[-1,1]$ and return NaR outside it, and before rounding their real branches range over $[-\pi/2,\pi/2]$ and $[0,\pi]$. Inverse tangent takes every finite input, and its real branch ranges over $(-\pi/2,\pi/2)$. All six propagate NaR. And tangent never meets a pole, where it blows up, because a finite posit is rational and the poles aren't.

## Angles in half-turns

Never meeting a pole has a flip side. Hand ordinary `tan` a posit near $\pi/2$ and it can't know we meant the pole. The [pi-scaled API](https://github.com/lean-dojo/FloatLib/tree/main/FloatLib/Floats/Formats/Posit/Trigonometric/Pi) measures angles in half-turns instead: `sinPi`, `cosPi`, `tanPi`, `arcSinPi`, `arcCosPi` and `arcTanPi`, with model and configured real-rounding proofs. Direct functions multiply the exact input by $\pi$ before rounding, and inverses divide the exact principal angle by $\pi$.

At $x=1/2$, `sinPi x` is one, `cosPi x` zero, and `tanPi x` NaR, because $x\pi=\pi/2$ is a pole. Inverse sine and cosine require inputs in $[-1,1]$, `tanPi` rejects every half-integer input, and like the radian versions, all six propagate NaR. The inverse tangent has a two-argument version too. `arcTan2 x y` rounds the angle of $x+iy$, which lies in $(-\pi,\pi]$, real coordinate first as in the Posit Standard, and gives NaR at the origin. The rounded angle can land just outside that interval: `arcTan2 (-1) 0` is $\pi$ rounded, $13/4$ at 8 bits and $3.1416015625$ at 16. `arcTan2Pi` divides the exact angle by pi before rounding, so `arcTan2Pi 1 1` rounds exactly one quarter, which is a posit from 4 bits on. Both have real-rounding proofs for every finite pair except the origin.

## Hyperbolic functions

The [hyperbolic API](https://github.com/lean-dojo/FloatLib/tree/main/FloatLib/Floats/Formats/Posit/Hyperbolic) has `sinH`, `cosH`, `tanH`, `arcSinH`, `arcCosH` and `arcTanH`, and for the model and the configured type alike we prove each result is one rounding of the exact real function. The first four accept every finite input, so only two need watching: `arcCosH` requires $x\geq1$ and `arcTanH` requires $-1<x<1$. NaR or an out-of-domain input gives NaR.

## Execution assumptions of the decoder

The posit decoder is the one place in the library where we swap in compiled code with `implemented_by`, which tells Lean's compiler to run another function in place of a definition. Every other kernel runs the definition Lean checked or a replacement justified by a proved `csimp` equation, a theorem that lets the compiler swap in an equal function, as [the chapter on running code and proofs](#/chapter/the-numerical-models) explains. One replacement is Lean's own and not ours: since Lean 4.36 the constructor index of an inductive type, which a derived equality test calls, is compiled as a read of the constructor's tag. No theorem can cover it, and `TRUST.md` lists it with the rest of code generation.

Every theorem about [[FloatLib.Floats.Formats.Posit.Model.toDyadic?]] uses its definition through `decodeExact`. Its compiled code is a private one-pass `Internal.toDyadic?`, and the private theorem `Internal.toDyadic?_eq` in the [posit decoder](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/Formats/Posit/Model/Decode.lean) proves the two equal on every word. But Lean's kernel never sees the substitution, and `Lean.collectAxioms`, which lists a theorem's axioms, shows no trace of it. So we trust the compiler to substitute that function and no other, which matters because this decoder runs in every posit operation and quire conversion. In return, execution gets one pass and proofs keep the transparent field decoder.

## Posit Standard operation coverage

FloatLib implements the family of the 2022 Posit Standard [@positStandard2022], which fixes `es = 2`, at every valid width. The types and the quire stay at `es = 2`. Underneath them, the operations on encodings that Lean's kernel evaluates take `es` as a parameter, and we prove every one of them for every `es`, against a specification on values: `KernelPath.add 7 0 0x40 0x40` is `0x60`, one plus one in eight bits with no exponent bit. The operations carry the standard's names, so a program written from its text reads the same in Lean. We still write `x + y` for `addition`, and the quire, which keeps an integer accumulator with the capacity and the NaR rules the standard states, is driven by `pToQ`, `qMulAdd` and `qToP`:

```lean
section PositStandard

open ExecFloat.Posit.Quire

/-- Three in posit16. -/
abbrev three : Posit16 := 3
/-- Five in posit16. -/
abbrev five : Posit16 := 5

-- `3 + 3 * 5 = 18`, accumulated exactly in the quire and rounded once
example : ExecFloat.Posit.toNatBits (qToP (qMulAdd (pToQ three) three five) : Posit16) =
    ExecFloat.Posit.toNatBits (18 : Posit16) := by
  float_decide

example : ExecFloat.Posit.compareLess (1.5 : Posit16) 2.25 = true := by float_decide

end PositStandard
```

| Clause | Operations | In FloatLib |
| --- | --- | --- |
| 3, 4 | the encoding and the rounding | `Posit.Format`, `Model.decodeFields`, `Model.roundRat` |
| 5.2 | `negate`, `abs`, `sign`, `nearestInt`, `ceil`, `floor`, `next`, `prior` | the same names under `ExecFloat.Posit` |
| 5.3 | `compareEqual`, `compareNotEqual`, `compareGreater`, `compareGreaterEqual`, `compareLess`, `compareLessEqual` | the same names under `ExecFloat.Posit` |
| 5.4 | `addition`, `subtraction`, `multiplication`, `division` | `+`, `-`, `*`, `/`, and the same names under `ExecFloat.Posit` |
| 5.5 | `sqrt`, `rSqrt`, the exponentials and logarithms with their `Minus1` and `Plus1` forms, the trigonometric functions in radians and in half-turns with their inverses, the hyperbolic functions with their inverses | the same names under `ExecFloat.Posit` |
| 5.6 | `hypot`, `pow`, `arcTan2`, `arcTan2Pi` | the same names under `ExecFloat.Posit` |
| 5.7, 5.8 | `fMM`, `compound`, `rootN` | the same names under `ExecFloat.Posit` |
| 5.11 | `pToQ`, `qNegate`, `qAbs`, `qAddP`, `qSubP`, `qAddQ`, `qSubQ`, `qMulAdd`, `qMulSub`, `qToP` | the same names under `ExecFloat.Posit.Quire` |
| 6.1 | conversion between posit widths | `ExecFloat.Posit.pₘToₙ` |
| 6.3 to 6.5 | conversions to and from text, integers and IEEE formats, for which the standard prescribes no spelling | `ExecFloat.Posit.display`, `parse`, `ofFixedInt`, `toFixedInt`, and `ExecFloat.cast` |

The [theorem index](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/THEOREMS.md#posits-and-quires) has the theorems behind each row. The [standard-operation oracle](https://github.com/lean-dojo/FloatLib/blob/main/tests/oracles/posit_standard.py) records a disagreement on `nearestInt`: for the eight-bit word 129 the oracle calls `softposit.pX2_roundToInt` and gets word 127. Word 129 already denotes the integer $-2^{24}$. The [Lean test](https://github.com/lean-dojo/FloatLib/blob/main/tests/FloatLibTests/Conformance/Posit/Standard.lean) applies [[FloatLib.Floats.ExecFloat.Posit.nearestInt_of_int]] to prove that our result is word 129 itself.

## Independent comparisons

Our proofs establish that the executable operations agree with our reading of the standard. To check that reading, we compare result words with other implementations. Before timing Stillwater's Universal library [@stillwaterUniversal], the runner checks 16 input fixtures for each format and operation and times the pairs that agree on every result word.

An arithmetic comparison with [the SoftPosit revision used by the oracle](https://github.com/lean-dojo/FloatLib/blob/main/tests/oracles/softposit.sh) [@softPosit] found 7,562 differences. They had two causes. First, SoftPosit disagreed with itself. Its generic variable-width path, pX2, and its dedicated p32 functions differed on three 32-bit boundary examples, repeated across 7,560 sampled cases, and there the dedicated functions agreed with FloatLib. The other two are 16-bit fused multiply-adds, one on each side of zero, whose exact answers sit just past a tie, such as $52800 + 2^{-56}$. SoftPosit lost the tiny addend from its sticky bit and rounded as if it were a tie.

Another 9,175,040 comparisons over widths 9 through 15 turned up two more FMA inputs, at 14 and 15 bits, with the same lost sticky bit. On all seven distinct inputs, exact rational evaluation agrees with FloatLib. [The testing chapter follows the calculation and source diagnosis](#/chapter/external-validation/differences-with-softposit), and [the benchmark guide](https://github.com/lean-dojo/FloatLib/blob/main/benchmarks/docs/Comparison.md) describes the Universal timing procedure.
