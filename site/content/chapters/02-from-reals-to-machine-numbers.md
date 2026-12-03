---
number: "02"
slug: from-reals-to-machine-numbers
title: How floating-point numbers work
summary: "Binary representations, rounding and error bounds, with executable examples and historical cases illustrating the scope of numerical verification."
phases: [numerical-models, binary-format]
---

Floating-point arithmetic gives us a wide range of magnitudes in a small amount of storage. With just 32 bits, binary32 represents positive numbers as small as $2^{-149}$ and finite numbers larger than $10^{38}$. The spacing between consecutive values changes with their magnitude, and even a sum of two exactly representable numbers may require rounding.

In this chapter we work out what a floating-point word represents, how to round an exact result, and what we can prove about the resulting computation. We follow the mathematical treatment of Muller et al. [@mullerHandbook] and use Lean to examine the stored values directly.

## Representing real numbers

In Lean, $\sqrt{2}$ denotes the exact nonnegative real number whose square is two. Its binary32 approximation is a different mathematical object, and squaring that approximation need not give two. A 32-bit word has only $2^{32}$ possible patterns, so we need both a representation and a rule for mapping exact values to it.

In binary fixed-point arithmetic we choose a number $f$ of fractional bits. The representable values lie on a uniformly spaced grid,

$$
x=k2^{-f},\qquad k\in\mathbb Z,
$$

possibly with bounds on $k$. Within the representable range, rounding to nearest introduces an absolute error of at most $2^{-f-1}$. The spacing is constant, so this bound becomes large relative to $|x|$ as $x$ approaches zero.

Floating-point arithmetic fixes the number $p$ of significant binary digits and allows the exponent to vary. A positive normal value has the form

$$
x=m2^{e-p+1},\qquad 2^{p-1}\le m<2^p.
$$

Here $m$ is the integer significand. As $m$ increases by one, $x$ advances by $2^{e-p+1}$ within the interval $[2^e,2^{e+1})$, called a *binade*. The spacing doubles from one normal binade to the next, preserving approximately constant relative precision throughout the normal range.

## Dyadic rationals

Just as $1/3$ has an infinite decimal expansion, $1/10$ has an infinite binary expansion. A rational with a finite binary expansion can be written as $F/2^n$, where $F$ is an integer and $n$ is a nonnegative integer. We call these numbers *dyadic rationals*. Every finite binary floating-point value is dyadic.

If $1/10=F/2^n$, then $10F=2^n$, so five would divide a power of two. Long division instead gives the repeating expansion

$$
  \tfrac{1}{10} = 0.0\overline{0011}_2 = 0.000110011001100110011\ldots_2.
$$

Conversely, every dyadic rational has a finite decimal expansion, since $F/2^n=5^nF/10^n$. Goldberg [@goldberg1991] gives a classic account of the numerical consequences of representing a number in different bases.

### The binary32 representation of 0.1

Binary32 has 24 bits of significand precision. We can recover the exact rational stored for the literal `0.1` with [[FloatLib.Floats.ExecFloat.Binary.toRat?]].

```lean
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

#eval ExecFloat.Binary.toRat? (0.1 : Binary32)
-- some (13421773 / 134217728)

#eval toString (0.1 : Binary32)
-- "0.1"
```

The stored value is

$$
\frac{13421773}{2^{27}}=0.100000001490116119384765625,
$$

about $1.49\times10^{-9}$ above one tenth. FloatLib prints `0.1` because it is the shortest decimal that rounds back to this word.

The type [[FloatLib.Numerics.Dyadic]] records a sign, a nonnegative integer significand and an exponent. We can construct $13421773\cdot2^{-27}$ directly or decode it from the binary32 representation.

```lean
open FloatLib.Numerics in
#eval (Dyadic.mk false 13421773 (-27)).toRat
-- 13421773 / 134217728

#eval Model.toDyadic? (ExecFloat.Binary.toModel (0.1 : Binary32))
-- some { negative := false, significand := 13421773, exponent := -27 }
```

The argument that one tenth is not dyadic also translates directly into Lean.

```lean
theorem tenth_not_dyadic (F n : ℕ) : (F : ℚ) / 2 ^ n ≠ 1 / 10 := by
  intro h
  have h10 : (F : ℚ) * 10 = 2 ^ n := by
    field_simp at h
    linarith
  have hnat : F * 10 = 2 ^ n := by exact_mod_cast h10
  have h5 : 5 ∣ 2 ^ n := ⟨F * 2, by omega⟩
  have := Nat.prime_five.dvd_of_dvd_pow h5
  omega
```

Clearing denominators gives $10F=2^n$. Since five is prime, its divisibility of $2^n$ would imply its divisibility of two, a contradiction.

## Binary floating-point representations

A binary word contains a sign bit $s$, an exponent field $E$ of width $w$, and a fraction field $F$ of width $f$. The [[FloatLib.Floats.Formats.BinaryInterchange.FloatFormat]] descriptor specifies the widths, the bias and the encoding of exceptional values. A normal IEEE binary interchange word represents

$$
x=(-1)^s\left(1+\frac F{2^f}\right)2^{E-B},\qquad B=2^{w-1}-1.
$$

The leading one is implicit, so the precision of a normal significand is $p=f+1$. In binary32, eight exponent bits give a bias of 127, and 23 fraction bits give 24 bits of precision. In binary64, eleven exponent bits give a bias of 1023.

### Examining the stored representation

For binary32, `toBits32` returns the underlying word. An integer or its hexadecimal spelling identifies the same encoding.

```lean
#eval ExecFloat.Binary.toBits32 (1 : Binary32)
-- 1065353216

#eval ExecFloat.Binary.toBits32 (2 : Binary32)
-- 1073741824

#eval ExecFloat.Binary.toBits32 (-2.5 : Binary32)
-- 3223322624

#eval FloatFormat.ieeeBias 8
-- 127
```

| Value | Encoding |
| --- | --- |
| $1$ | `0x3f800000` |
| $2$ | `0x40000000` |
| $-2.5$ | `0xc0200000` |

In the encoding of $-2.5$ in [Figure 2.1](#/chapter/from-reals-to-machine-numbers/figure-ch01-binary32-layout), the sign bit is one, $E=128$ and $F=2^{21}$. Substitution into the decoding formula gives $-(1+2^{21}/2^{23})2^{128-127}=-5/2$.

![A 32-bit strip divided into a sign bit s, an 8-bit exponent field E and a 23-bit fraction field F. Below it are the 32 bits of 0x3dcccccd, with s = 0, E = 123 and F = 5,033,165, and of 0xc0200000, with s = 1, E = 128 and F = 2,097,152](assets/ch01-binary32-layout.png "The three fields of a binary32 word, and the words that store 0.1 and −2.5. The first word holds 13421773 × 2^-27, the binary32 value nearest to 0.1, and the second holds −5/2 exactly. Both values are normal, so the leading 1 of the significand is not stored.")

We can now derive the word for one tenth. Since $2^{-4}<1/10<2^{-3}$, the spacing in its binade is $2^{-27}$. In units of this spacing, one tenth is $2^{27}/10=13421772.8$, so nearest rounding selects the significand $13421773$. The exponent field is $123$ and the fraction field is $13421773-2^{23}=5033165$, giving `0x3dcccccd`. [Chapter 05](#/chapter/ieee-binary-formats) develops the general encoding and decoding laws.

## Subnormal numbers and exceptional values

IEEE formats reserve the all-zero and all-one exponent fields for values that require a different decoding rule.

### Subnormal numbers

When $E=0$, the decoded value is

$$
x=(-1)^s\frac F{2^f}2^{1-B}.
$$

With $F>0$, these *subnormal* values extend the grid toward zero at the spacing of the smallest normal binade. In binary32 the smallest positive normal is $2^{-126}$ and the smallest positive subnormal is $2^{-149}$. Small results lose significant digits gradually as they approach zero. One consequence of this *gradual underflow* is that the difference of two numerically distinct finite values cannot round to zero merely by falling below the normal range.

```lean
#eval ExecFloat.Binary.toRat?
  (ExecFloat.Binary.nextUp (0 : Binary32))
-- some (1 / 713623846352979940529142984724747568191373312)

#eval ExecFloat.Binary.isSubnormal
  (ExecFloat.Binary.nextUp (0 : Binary32))
-- true

#eval (1e-39 : Binary32)
-- 1e-39
```

The successor of zero is exactly $2^{-149}$. The literal `1e-39` also lies below the normal range and rounds to a positive subnormal. The six-bit format in [Figure 2.2](#/chapter/from-reals-to-machine-numbers/figure-ch01-toy-grid) lets us see every grid point, including the transition from subnormal to normal. Kahan [@kahan1997] describes why retaining this part of the grid mattered in the design of IEEE 754.

![Two number lines. The upper one, from 0 to 14, marks all 28 values, with brackets over the binades from 1 to 14 that give the exponent fields 3 to 6 and the spacings 1/4, 1/2, 1 and 2. The lower one enlarges 0 to 1 and labels each value with its exponent and fraction bits: four open squares at spacing 1/16 for exponent field 0, then filled circles at spacing 1/16 up to 1/2 and at spacing 1/8 up to 1](assets/ch01-toy-grid.png "Nonnegative values of a six-bit toy format of our own, with one sign bit, three exponent bits (bias 3) and two fraction bits: (a) all 28 values, (b) the values up to 1 with their exponent and fraction fields. The spacing doubles at each power of two, and the subnormals keep the spacing 1/16 of the first normal binade down to zero. The largest value is 14, because the exponent field 7 is reserved for infinity and NaN.")

### Signed zeros

Positive and negative zero compare equal under IEEE numerical equality, but their signs affect division: $1/(+0)=+\infty$ and $1/(-0)=-\infty$. This distinction also matters for limits and for functions with complex branch cuts. FloatLib preserves the sign in [[FloatLib.Numerics.NumericalValue]] and [[FloatLib.Numerics.SignedRat]].

```lean
#eval ExecFloat.Binary.decode (-(0 : Binary32))
-- FloatLib.Numerics.NumericalValue.finite -0

#eval (1 : Binary32) / (-(0 : Binary32))
-- -inf
```

The sign of an exact zero sum depends on the operands and the rounding mode. Under round-to-nearest, ties-to-even, we obtain the following representations.

```lean
#eval ExecFloat.Binary.decode ((-(0 : Binary32)) + (-(0 : Binary32)))
-- FloatLib.Numerics.NumericalValue.finite -0

#eval ExecFloat.Binary.decode ((-(0 : Binary32)) + 0)
-- FloatLib.Numerics.NumericalValue.finite 0

#eval ExecFloat.Binary.toRat? (-(0 : Binary32))
-- some 0
```

A rational has only one zero, so `toRat?` loses a distinction that `decode` preserves. The theorem `negative_add_of_eq_zero` characterizes the sign of an exact zero sum under nearest-even rounding. [[FloatLib.Floats.ExecFloat.Binary.Conversion.run_default_negZero_value?]] describes conversion into formats with a negative zero as well as formats with a single zero, such as FNUZ.

### Infinities

An all-one exponent field with a zero fraction represents a signed infinity. In binary32 the largest finite value is $(2-2^{-23})2^{127}$. Under nearest-even rounding, the positive overflow threshold is halfway between this value and $2^{128}$, at $2^{128}-2^{103}$.

```lean
#eval (1 : Binary32) / 0
-- inf

#eval ExecFloat.Binary.toRat? (3.4028235e38 : Binary32)
-- some 340282346638528859811704183484516925440

#eval (3.5e38 : Binary32)
-- inf
```

Both the division and the final literal give positive infinity. The first arises from division of a finite nonzero value by zero, the last from overflow.

### NaNs

An all-one exponent field with a nonzero fraction represents a NaN (*Not a Number*). Invalid operations such as $0/0$, $\infty/\infty$, $0\cdot\infty$ or $\sqrt{-1}$ produce NaNs. The fraction carries a payload, and binary32 has $2(2^{23}-1)$ distinct NaN encodings.

```lean
#eval (0 : Binary32) / 0
-- nan
```

These values allow us to specify arithmetic as total operations on words. [[FloatLib.Floats.Formats.BinaryInterchange.Model.exactValue]] retains the sign of a zero or infinity and the sign, signaling class and payload of a NaN.

## Rounding

Correct rounding specifies the result we would obtain by evaluating an operation exactly and rounding once according to the selected rule. An implementation may use any intermediate computation that returns this result. IEEE 754 requires four rounding directions for binary arithmetic. [@ieee754_2019]

| Rounding direction | Rule |
| --- | --- |
| Nearest, ties to even | Choose the nearer neighbour. At a midpoint, choose the one with an even significand. |
| Toward zero | Choose the neighbour with smaller magnitude. |
| Toward positive infinity | Choose the smallest representable value at least as large as the exact result. |
| Toward negative infinity | Choose the largest representable value at most as large as the exact result. |

For an exactly representable result, all four directions select the result itself. FloatLib also supports nearest with ties away from zero and MPFR's rounding away from zero. Rounding to integers makes the midpoint rule particularly easy to see.

```lean
#eval ExecFloat.Binary.roundToIntegral (2.5 : Binary32) (mode := .nearest)
-- 2

#eval ExecFloat.Binary.roundToIntegral (3.5 : Binary32) (mode := .nearest)
-- 4

#eval ExecFloat.Binary.roundToIntegral (2.5 : Binary32) (mode := .towardZero)
-- 2

#eval ExecFloat.Binary.roundToIntegral (2.5 : Binary32) (mode := .up)
-- 3

#eval ExecFloat.Binary.roundToIntegral (-2.5 : Binary32) (mode := .down)
-- -3
```

In [Figure 2.3](#/chapter/from-reals-to-machine-numbers/figure-ch01-rounding-directions) the nearest-even rule sends $2.5$ down and $3.5$ up. In directed rounding the sign and direction determine which neighbour is selected.

![A grid of twelve short number lines, one row for each rounding direction (nearest even, toward zero, toward plus infinity, toward minus infinity) and one column for each input (−2.5, 2.5 and 3.5). On each line an open diamond marks the input halfway between two integers, and an arrow leads to a filled circle at the integer chosen](assets/ch01-rounding-directions.png "The four rounding directions on three inputs that lie halfway between two integers. Nearest even sends −2.5 to −2, 2.5 to 2 and 3.5 to 4, the even neighbour each time, and the three directed modes ignore the tie.")

The theorem [[FloatLib.Floats.Formats.BinaryInterchange.Model.toReal_roundToIntegral_nearest]] relates the floating-point operation to integer rounding for finite inputs under conventional IEEE encoding. Except for truncation, the corresponding theorems require `(fmt.fracWidth : Int) ≤ fmt.maxNormalExponent` so the rounded integer fits. The standard interchange formats satisfy this condition.

### Rounding arithmetic operations

Consider adding the binary32 approximation of $10^{-9}$ to one.

```lean
#eval ExecFloat.Binary.add (1 : Binary32) 1e-9 (mode := .nearest)
-- 1

#eval ExecFloat.Binary.add (1 : Binary32) 1e-9 (mode := .up)
-- 1.0000001

#eval ExecFloat.Binary.toRat?
  (ExecFloat.Binary.nextUp (1 : Binary32))
-- some (8388609 / 8388608)
```

The next value above one is $1+2^{-23}$, so the increment is less than half the gap. Nearest rounding returns one, while upward rounding selects its successor.

## Exact arithmetic and executable implementations

The sum and product of two finite binary values are dyadic. FloatLib's reference addition decodes the operands with `toDyadic?`, adds the dyadics exactly, and rounds once with `roundDyadic`. The same approach describes multiplication and fused multiply-add.

Division and square root need different methods because their exact results can have infinite binary expansions. For division we can decide how to round from an integer quotient and its remainder. For example, after generating $k$ fractional digits of $13/7$, we have

$$
13\cdot 2^k=7q_k+r_k,\qquad 0\le r_k<7.
$$

Doubling the remainder determines the next quotient digit.

| Digits generated | Scaled numerator | Quotient | Remainder |
| --- | ---: | ---: | ---: |
| 0 | 13 | 1 | 6 |
| 1 | 26 | 3 | 5 |
| 2 | 52 | 7 | 3 |
| 3 | 104 | 14 | 6 |

After three fractional bits the remainder is six, greater than half of seven. Nearest rounding therefore increments the integer quotient from 14 to 15, giving $15/8=1.875$ on this grid. FloatLib's [binary64 divider](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/ExecFloat/Backends/Compiled/Word/Full/Division/Proof.lean) uses this principle with `UInt64` words. Its proof maintains the identity relating quotient and remainder and establishes that the intermediate values fit. [Chapter 03](#/chapter/the-numerical-models) follows the refinement of executable arithmetic.

### A real-valued specification

[[FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt]] rounds a real number to a grid with the format's precision and subnormal spacing, without an upper exponent bound. This construction follows the grid-based approach of Flocq. [@boldoMelquiond2011]

Under the conventional IEEE encoding and bias, [[FloatLib.Floats.Formats.BinaryInterchange.Model.toReal_roundDyadic_eq_roundAt]] connects dyadic rounding to this real model whenever the computed result is finite. For addition the corresponding equation is

$$
  \operatorname{toReal}(\operatorname{add}(x, y))
  = \operatorname{roundAt}_{f}(\operatorname{toReal}(x) + \operatorname{toReal}(y))
$$

Finiteness of the computed sum rules out overflow and exceptional operands here. This hypothesis matters because `toReal` returns zero on infinities and NaNs. The word-level theorem `add_eq_spec` applies to every pair of input words, including these exceptional cases.

## Absolute and relative rounding errors

In a normal binade $2^e\le |x|<2^{e+1}$, the spacing is $\operatorname{ulp}(x)=2^{e-p+1}$. The abbreviation *ulp* stands for *unit in the last place*. Just above one, a binary32 ulp is $2^{-23}$. With nearest rounding the absolute error is at most half the spacing on the grid used for $x$.

```lean
example (x : ℝ) :
    |Model.roundAt FloatFormat.binary32 x - x| ≤
      Model.halfUlpAt FloatFormat.binary32 x :=
  Model.abs_roundAt_sub_le FloatFormat.binary32 x
```

The grid quantities `ulpAt` and `halfUlpAt` account for the subnormal spacing as well. Because `roundAt` imposes no upper exponent bound, the theorem holds for every real $x$. To apply it to a stored result we must also establish the finiteness condition above.

### Relative error

Dividing the absolute error by $|x|$ in a normal binade gives

$$
\frac{|\operatorname{roundAt}(x)-x|}{|x|}
\le \frac{2^{e-p}}{|x|}\le \frac{2^{e-p}}{2^e}=2^{-p}.
$$

Thus we can write $\operatorname{roundAt}(x)=x(1+\delta)$ with $|\delta|\le u$, where the *unit roundoff* $u=2^{-p}$ is $2^{-24}$ for binary32 and $2^{-53}$ for binary64. FloatLib proves this estimate in `relativeError_roundAt_le_of_normal`.

The midpoint $2^{-150}$ illustrates why the normal-range assumption matters. It rounds to zero in binary32 under nearest-even, giving a relative error of one, while the half-ulp absolute bound still holds. [Chapter 04](#/chapter/the-mathematics-of-rounding) develops both bounds for general formats.

## The computation of 0.1 + 0.2

We can now explain the comparison from [Chapter 01](#/chapter/using-the-library). In binary32 the computed sum equals the stored literal `0.3`. In binary64 it equals the next representable value above that literal.

```lean
#eval (0.1 : Binary64) + 0.2
-- 0.30000000000000004

#eval (0.3 : Binary64)
-- 0.3

#eval ExecFloat.Binary.nextUp (0.3 : Binary64)
-- 0.30000000000000004
```

Binary64 stores one tenth as $3602879701896397/2^{55}$ and two tenths as exactly twice that value. Their exact sum lies halfway between two consecutive binary64 numbers:

$$
\frac{5404319552844595}{2^{54}}
<\frac{10808639105689191}{2^{55}}
<\frac{5404319552844596}{2^{54}}.
$$

The lower endpoint is the stored literal `0.3`. The upper endpoint has the even significand, so addition rounds upward. Writing $\mathrm{fl}$ for rounding to binary64, we have $\mathrm{fl}(\mathrm{fl}(0.1)+\mathrm{fl}(0.2))\ne\mathrm{fl}(0.3)$. Each conversion and the addition satisfy the nearest-even rule.

## Correctness and exhaustive testing

A binary operation on $w$-bit words has $2^{2w}$ ordered pairs of inputs. As [Figure 2.4](#/chapter/from-reals-to-machine-numbers/figure-ch02-state-space) shows, moving from 16 to 32 bits multiplies the test time by $2^{32}$.

| Format width | Input pairs | Time at $10^9$ pairs per second |
| --- | --- | --- |
| 8 bits | $2^{16}$ | 66 microseconds |
| 16 bits | $2^{32}$ | 4.3 seconds |
| 32 bits | $2^{64}$ | 585 years |
| 64 bits | $2^{128}$ | $1.1\times10^{22}$ years |

![Four horizontal bars on a logarithmic axis from 1 to 2^128 input pairs. The bar for 8-bit formats reaches 2^16 and is labelled 66 microseconds, binary16 reaches 2^32 and 4.3 seconds, binary32 reaches 2^64 and 580 years, and binary64 reaches 2^128 and 1.1 × 10^22 years](assets/ch02-state-space.png "The number of ordered input pairs of one binary operation at four widths. A format of w bits has 2^(2w) pairs, drawn on a logarithmic axis. The label on each bar is the time to run every pair at one billion checks per second, an illustrative rate and not a measured test run.")

For formats of eight bits or fewer, FloatLib can construct arithmetic tables by evaluating the reference operation at every pair of inputs. [[FloatLib.Floats.Formats.BinaryInterchange.Configured.ByteTable.runBinary_eq_lift]] establishes agreement between the binary table and the configured model. Related results cover unary and ternary operations.

For binary16 and bfloat16 we checked addition, subtraction, multiplication and division in the four required IEEE directions against SoftFloat and MPFR respectively. [Chapter 15](#/chapter/external-validation) specifies precisely how values, NaNs and flags were compared. At wider precisions we combine targeted external tests with refinement theorems quantified over arbitrary input words. [@hauserSoftFloat] [@fousseMpfr2007]

### The Pentium division bug

In 1994 Thomas Nicely discovered incorrect floating-point division results on Intel's Pentium processor. Five missing entries in a division table affected only some inputs. One well-known example is $4195835/3145727$. [@coePentium1995] [@edelman1997]

```lean
#eval (4195835 : Binary64) / 3145727
-- 1.333820449136241

#eval (6006993277709123 * 10 ^ 18) / 4503599627370496
-- 1333820449136241093

#eval (4195835 * 10 ^ 18) / 3145727
-- 1333820449136241002
```

The integer calculations give the first eighteen digits after the decimal point for both the stored binary64 result and the exact quotient, so we can compare them without another floating-point conversion. This tests one input. FloatLib's `div_eq_spec` proves agreement with the reference for every pair of input words, and `toReal_div_eq_roundAt` relates the result to the rounded real quotient under its finiteness hypotheses. Those theorems concern FloatLib's division algorithm. Verifying a processor instruction requires a model of that processor.

## The algebra of floating-point arithmetic

Changing the grouping of a real sum preserves its value. In floating-point arithmetic the grouping also determines which intermediate sums must be rounded.

### Non-associativity

Consider adding $2^{-24}$ to one twice in binary32. We construct the increment from its bits so we know its value exactly.

```lean
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

def halfUlp : Binary32 :=
  ExecFloat.Binary.ofBits32 0x33800000

#eval ExecFloat.Binary.toRat? halfUlp
-- some (1 / 16777216)

#eval ((1 : Binary32) + halfUlp) + halfUlp
-- 1

#eval (1 : Binary32) + (halfUlp + halfUlp)
-- 1.0000001
```

In the first grouping, each addition reaches a midpoint and rounds back to one. In the second, the two increments first add exactly to $2^{-23}$, so the final sum is the successor of one. A parallel reduction that changes the order of summation can therefore change the answer.

### Loss of small increments

Binary32 represents all nonnegative integers through $2^{24}$. Immediately above that value the spacing is two, so adding one produces a midpoint.

```lean
#eval (16777216 : Binary32) + 1
-- 16777216

#eval (ExecFloat.Binary.add (16777216 : Binary32) 1 (status := true)).status
-- { inexact := true }
```

Nearest-even selects $2^{24}$ again. Repeating the addition leaves the accumulator at the same value. The inexact flag records that rounding occurred, but contains no estimate of the accumulated error.

### Cancellation and Sterbenz's lemma

Subtracting two nearby quantities can amplify an earlier relative error even when the subtraction itself is exact. Consider $(1+10^{-6})-1$.

```lean
#eval ((1 : Binary32) + 1e-6) - 1
-- 9.536743e-7
```

The mathematical answer is $10^{-6}$. The stored difference is $2^{-20}$, approximately $9.536743\times10^{-7}$, a relative error of about 4.6 percent. The addition rounded to the binary32 grid near one. Subtracting one preserved the absolute error while substantially reducing the magnitude of the result.

Sterbenz's lemma states that positive floating-point numbers satisfying $y/2\le x\le 2y$ have an exactly representable difference under the usual format hypotheses. FloatLib proves a corresponding same-sign result. [@sterbenz1974]

```lean
example (x y : Model FloatFormat.binary32)
    (hx : Model.isFinite x = true) (hy : Model.isFinite y = true)
    (hsign : 0 ≤ Model.toReal x * Model.toReal y)
    (hxy : |Model.toReal x| ≤ 2 * |Model.toReal y|)
    (hyx : |Model.toReal y| ≤ 2 * |Model.toReal x|) :
    Model.toReal (Model.sub x y) = Model.toReal x - Model.toReal y :=
  Model.toReal_sub_eq_of_sterbenz_of_same_sign (by decide) hx hy hsign hxy hyx
```

Here the finiteness, sign and magnitude hypotheses concern the stored operands. Any error incurred while constructing them still contributes to the accuracy of the final result. [Chapter 04](#/chapter/the-mathematics-of-rounding) gives the underlying grid theorem, `genericRepresentable_flx_sterbenz`.

## Accumulation of rounding errors

In January 1982 the Vancouver Stock Exchange introduced an index at 1000.000. Twenty-two months later its reported value was 524.811. Recalculation gave 1098.892. Each update had truncated the index to three decimal places, so small errors of the same sign accumulated over thousands of updates. [@lilley1983] [@quinn1983]

Nearest rounding permits either sign of error. To see why cancellation is still not guaranteed, consider adding the stored binary32 value of $0.1$ ten thousand times.

```lean
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics
open FloatLib.Numerics.Representations

#eval ExecFloat.Binary.toRat? (0.1 : Binary32)
-- some (13421773 / 134217728)

#eval 10000 * (13421773 / 134217728 : Rat)
-- 8388608125 / 8388608

def accumulate (steps : Nat) (step : Binary32)
    (rounding : Model.IEEERoundingMode) : Binary32 :=
  (List.range steps).foldl
    (fun total _ => ExecFloat.Binary.add total step (mode := rounding)) 0

#eval accumulate 10000 0.1 .nearest
-- 999.9029

#eval accumulate 10000 0.1 .towardZero
-- 999.8049

#eval (ExecFloat.Binary.add (1000 : Binary32) 0.1 (mode := .towardZero) (status := true)).status
-- { inexact := true }
```

The exact sum of the stored increments is $10000(13421773/2^{27})\approx1000.0000149$. Both floating-point sums fall below 1000.

| Rounding direction | Stored sum |
| --- | --- |
| Nearest-even | 999.90289306640625 |
| Toward zero | 999.80487060546875 |

Within one binade the spacing is constant. Away from ties and binade boundaries, repeatedly adding the same increment can therefore introduce the same error at each step. As the sum passes a power of two the spacing doubles, producing the changes of slope in [Figure 2.5](#/chapter/from-reals-to-machine-numbers/figure-ch03-binary32-accumulation).

![Two lines over 10,000 additions. Under nearest even the running total minus k/10 stays near zero, rises to about 0.02 where the total reaches 512, and then falls to about −0.10. Under toward zero it falls throughout, to about −0.20. Dotted vertical lines mark where the total reaches 64, 128, 256 and 512, and both lines bend there](assets/ch03-binary32-accumulation.png "The error that builds up when the binary32 value nearest to 0.1 is added 10,000 times. The vertical axis is the running total minus the exact decimal total k/10. Dotted lines mark where the total reaches a power of two: the spacing doubles there, so the error of each addition changes. The final totals are 999.90289306640625 under nearest even and 999.80487060546875 toward zero.")

The final example reports `inexact` for one addition. Combining flags using [[FloatLib.Numerics.IEEEStatus.union]] records whether an exception occurred at least once. Bounding the total error requires an analysis of the sum.

### Accumulated error in time conversion

The 1991 Patriot incident at Dhahran illustrates how the error in a conversion factor can grow with elapsed time. Skeel's analysis uses the approximation obtained by truncating one tenth to 23 binary fractional bits. [@gaoPatriot1992] [@skeel1992]

$$
\frac{1}{10}-\frac{838860}{2^{23}}=\frac{1}{10485760}.
$$

We can reconstruct this numerical grid using the fixed-point family. At ten ticks per second, 100 hours corresponds to $3{,}600{,}000$ ticks.

```lean
/-- Binary fixed point with 23 fractional bits: the grid of the Patriot's clock conversion. -/
abbrev ClockGrid := ExecFloat.FixedPoint binaryRadix 23

/-- The first 23 fraction bits of one tenth, with everything after them discarded. -/
def choppedTenth : ClockGrid :=
  ExecFloat.FixedPoint.ofCoefficient (2 ^ 23 / 10)

#eval ExecFloat.FixedPoint.coefficient choppedTenth
-- 838860

#eval (1 / 10 : Rat) - ExecFloat.FixedPoint.toRat choppedTenth
-- 1 / 10485760

#eval (3600000 : Rat) * ((1 / 10 : Rat) - ExecFloat.FixedPoint.toRat choppedTenth)
-- 5625 / 16384

#eval ExecFloat.FixedPoint.coefficient (0.1 : ClockGrid)
-- 838861
```

Multiplying the per-tick error by the count gives $5625/16384=0.34332275390625$ seconds. Nearest rounding would select the coefficient 838861. The example isolates the conversion error on this grid. Understanding the system failure also requires knowing how the program combined time readings computed with different approximations.

## Double rounding

Rounding first to an intermediate precision can change the result at the destination precision. In decimal, $1.46$ rounds to $1.5$ at one decimal place, and $1.5$ rounds to the even integer two. Rounding $1.46$ directly to an integer gives one.

For a binary example, take $x=1+2^{-24}+2^{-53}$, just above the binary32 midpoint $1+2^{-24}$. Rounding directly to binary32 gives $1+2^{-23}$. Rounding first to binary64 gives the midpoint itself, which then rounds to one. [Figure 2.6](#/chapter/from-reals-to-machine-numbers/figure-ch02-double-rounding) illustrates the same midpoint effect on a smaller grid. For the binary32 example,

$$
\operatorname{rnd}_{32}(\operatorname{rnd}_{64}(x))=1
\ne 1+2^{-23}=\operatorname{rnd}_{32}(x).
$$

![Two number lines from 1 to 1.5. On the upper line, with five binary digits, x = 1 + 2^-3 + 2^-5 lies halfway between 1.125 and 1.1875, and a dashed arrow takes it to 1.125. A dotted line carries 1.125 down to the lower line, with three binary digits, where it is the midpoint of 1 and 1.25, and a second dashed arrow takes it to 1. A solid arrow takes x straight to 1.25](assets/ch02-double-rounding.png "Double rounding on grids small enough to draw, with five binary digits in the role of binary64 and three in the role of binary32. Rounded once to three digits, x lies just above a midpoint and goes up to 1.25. Rounded first to five digits, it is a tie that goes to the even neighbour 1.125, which is exactly a midpoint of the three-digit grid, and the second tie goes to the even neighbour 1.")

The `roundDyadic` interface takes the exact dyadic input and a quantization policy. Its entropy argument is used for stochastic rounding. Here nearest-even is deterministic, so we supply zero.

```lean
open FloatLib.Numerics (QuantizationPolicy)

def justAboveMidpoint : FloatLib.Numerics.Dyadic :=
  { negative := false, significand := 2^53 + 2^29 + 1, exponent := -53 }

def direct32 : Model FloatFormat.binary32 :=
  Model.Policy.roundDyadic FloatFormat.binary32
    QuantizationPolicy.nearest 0 justAboveMidpoint

def via64 : Model FloatFormat.binary64 :=
  Model.Policy.roundDyadic FloatFormat.binary64
    QuantizationPolicy.nearest 0 justAboveMidpoint

#eval Model.toDyadic? direct32
-- some { negative := false, significand := 8388609, exponent := -23 }

#eval Model.toDyadic? via64
-- some { negative := false, significand := 4503599895805952, exponent := -52 }

#eval Model.toDyadic?
  (Model.cast FloatFormat.binary64 FloatFormat.binary32 via64)
-- some { negative := false, significand := 8388608, exponent := -23 }
```

The two binary32 results differ by one ulp. Extended-precision intermediates on x87 hardware could introduce this extra rounding when stored to a narrower format. [Chapter 04](#/chapter/the-mathematics-of-rounding) gives conditions for safe double rounding, including directed rounding and round-to-odd followed by nearest-even on fixed grids.

### Fused multiply-add

For an expression $ab+c$, separate multiplication and addition produce $\mathrm{fl}(\mathrm{fl}(ab)+c)$. A fused multiply-add computes $\mathrm{fl}(ab+c)$ with a single rounding. Take $a=1+2^{-12}$, for which $a^2-1=2^{-11}+2^{-24}$.

```lean
def a : Binary32 :=
  ExecFloat.Binary.ofBits32 0x3f800800

#eval ExecFloat.Binary.toRat? a
-- some (4097 / 4096)

#eval ExecFloat.Binary.toRat? (ExecFloat.fma a a (-1))
-- some (8193 / 16777216)

#eval ExecFloat.Binary.toRat? (a * a - 1)
-- some (1 / 2048)
```

The fused result is exact. The intermediate product in the separate calculation needs 25 significant bits. It rounds to $1+2^{-11}$ in binary32, and subtracting one gives $2^{-11}$. Contracting a multiplication and an addition into an FMA can therefore change the numerical result. The theorem `toReal_fma_eq_roundAt` specifies the fused operation by one rounding.

## Arithmetic with exceptional values

An infinity remains unchanged when we add a finite value to it. A NaN compares unequal even to itself under IEEE numerical equality. In Lean we can examine both numerical equality and equality of stored representations.

```lean
#eval ((0 : Binary32) / 0) == ((0 : Binary32) / 0)
-- false

#eval ((0 : Binary32) / 0) = ((0 : Binary32) / 0)
-- true
```

Two implementations can thus return the same NaN word, a fact expressible with `=`. The expression using `==` asks a different question about that value.

```lean
def nan32 : Binary32 := (0 : Binary32) / 0
def inf32 : Binary32 := (1 : Binary32) / 0

#eval nan32 < 1
-- false

#eval (1 : Binary32) < nan32
-- false

#eval if nan32 < 1 then nan32 else (1 : Binary32)
-- 1

#eval inf32 + (-1000000) == inf32
-- true

#eval (ExecFloat.Binary.sub inf32 inf32 (status := true)).status
-- { invalid := true }

#eval (2 : Binary32) * (nan32 + 1)
-- nan

#eval (ExecFloat.Binary.add nan32 1 (status := true)).status
-- {}
```

Both ordered comparisons with `nan32` return false, so the conditional selects the finite bound. Subtracting two positive infinities raises `invalid`. Propagating a quiet NaN through a later addition can give an empty status, which explains why the last operation's flags alone cannot identify all earlier exceptions.

### Exception conditions

Division of a finite nonzero value by zero and division of zero by zero have distinct IEEE exception conditions.

```lean
#eval (ExecFloat.Binary.div (1 : Binary32) 0 (status := true)).status
-- { divideByZero := true }

#eval (ExecFloat.Binary.div (0 : Binary32) 0 (status := true)).status
-- { invalid := true }
```

The theorem [[FloatLib.Floats.Formats.BinaryInterchange.Model.div_divideByZero]] characterizes the first condition. `div_invalid` covers signaling NaNs, zero divided by zero, and infinity divided by infinity. These statements describe the status returned alongside the value.

## Range restrictions and conversions

E4M3FN has four exponent bits, three fraction bits and a largest finite value of 448. Since it has no infinity representation, the quantization policy matters when an exact input lies outside that range. Consider converting 500.

```lean
def exact500 : FloatLib.Numerics.Dyadic :=
  { negative := false, significand := 500, exponent := 0 }

#eval Model.toNatBits <| Model.Policy.roundDyadic FloatFormat.e4m3
  QuantizationPolicy.nearest 0 exact500
-- 127

#eval Model.toNatBits <| Model.Policy.roundDyadic FloatFormat.e4m3
  QuantizationPolicy.saturating 0 exact500
-- 126
```

The nearest policy returns the NaN encoding `0x7f`. The saturating policy returns `0x7e`, representing 448. The destination format is the same in both computations, so a theorem about the result must specify the conversion policy. [Chapter 07](#/chapter/low-precision-formats-for-machine-learning) develops these policies.

### Conversion to bounded integer representations

The inquiry into the 1996 failure of Ariane 5 traced the loss of guidance to a conversion from a 64-bit floating-point value to a 16-bit signed integer. The quantity exceeded 32767, the largest representable destination value. A range assumption inherited from Ariane 4 no longer held in the new application. [@lions1996]

In FloatLib, [[FloatLib.Numerics.Representations.FixedInt.InRange]] expresses this range condition. We can illustrate the possible outcomes using 40000 as a hypothetical input.

```lean
#eval decide (FixedInt.InRange 16 40000)
-- false

#eval (FixedInt.ofInt 40000 : FixedInt 16).toInt
-- -25536

/-- Sixteen-bit two's complement integers, seen as a fixed-point grid with no fraction digits. -/
abbrev Int16Grid := ExecFloat.BoundedFixedPoint binaryRadix 0 16

open FloatLib.Floats.ExecFloat.BoundedFixedPoint (OverflowPolicy)

def horizontalBias : Binary64 := 40000

#eval ExecFloat.cast (target := Int16Grid) horizontalBias
-- .failure .outOfRange

#eval horizontalBias.cast (target := Int16Grid) (context := OverflowPolicy.wrap)
-- .success (-25536) { inexact := true, overflow := true, wrapped := true }

#eval horizontalBias.cast (target := Int16Grid) (context := OverflowPolicy.saturate)
-- .success 32767 { inexact := true, overflow := true, saturated := true }
```

The default cast reports an out-of-range failure. Wrapping gives $-25536$ and saturation gives $32767$, each with its corresponding status. The hypothesis of the round-trip theorem tells us precisely when conversion preserves the value.

```lean
example (value : Int) (h : FixedInt.InRange 16 value) :
    (FixedInt.ofInt value : FixedInt 16).toInt = value :=
  FixedInt.toInt_ofInt_eq_self h
```

An application using the theorem must establish that its own inputs satisfy `InRange`. For the guidance calculation, such a proof would require bounds on the physical quantity being converted.

## Error bounds and correct rounding

Under the usual range assumptions we can express the relative error of a basic operation as

$$
\operatorname{fl}(x\circ y)=(x\circ y)(1+\delta),\qquad |\delta|\le u.
$$

This model lets us analyse algorithms without following every individual bit. [@goldberg1991] [@higham2002]

Consider the binary32 midpoint $1+2^{-24}$. The neighbours $1$ and $1+2^{-23}$ each satisfy the half-ulp error bound, yet only one has an even significand. An error estimate alone cannot determine the correctly rounded word.

FloatLib's word-level specifications determine the stored result, including ties and exceptional values, together with flags where applicable. Its real-valued theorems connect decoded finite results to mathematical rounding and to absolute or relative error bounds. In [Chapter 03](#/chapter/the-numerical-models) we apply both kinds of theorem to addition.

## What numerical verification establishes

The preceding examples distinguish five questions. What operation does the mathematical specification describe? Does the implementation satisfy it? Does the execution environment preserve those semantics? How accurate is the algorithm composed from the operations? Finally, how well does the algorithm model the problem we intended to solve?

### Execution semantics

Where its execution rules permit, a compiler may fuse a multiplication and addition, retain extended precision, or reassociate a sum. Hardware modes can also change the rounding direction or flush subnormals to zero. Each of these choices can change a program's numerical result. [@monniaux2008]

FloatLib verifies software arithmetic expressed in Lean. Running the compiled definitions relies on Lean's compiler and runtime and on the integer and bit-vector operations they execute. For a proof by kernel reduction, the kernel checks the computation directly. [Chapter 03](#/chapter/the-numerical-models) distinguishes these execution assumptions from the logical dependencies reported by `#print axioms`. [Chapter 14](#/chapter/lean-native-floats) treats optional host operations such as `Unchecked.add32`.

### Correctness of the reference specification

A refinement theorem proves agreement with a formal reference. If the reference and its implementation share a mistaken interpretation of IEEE 754, their agreement can still be proved. Independent comparisons with TestFloat, MPFR, Flocq and host arithmetic provide evidence about this separate question. [Chapter 15](#/chapter/external-validation) gives the inputs, observations and limits of each comparison.

### Correctness of the numerical model

In 1991 the concrete base of the Sleipner A platform sank after a finite element analysis substantially underestimated shear stresses in part of the structure. The loss was estimated at about 700 million dollars. Establishing the accuracy of the discretization required evidence about the model of the structure. A proof of correctly rounded arithmetic could address only one part of that calculation. [@jakobsenRosendahl1994] [@selbyVecchioCollins1997] [@arnoldDisasters]

![A table with five rows in order of date: Vancouver index, 1982/83; Patriot, 1991; Sleipner A, 1991; Pentium FDIV, 1994; Ariane 5, 1996. Each row names the mechanism of the failure and, after an arrow, its consequence](assets/ch03-incident-timeline.png "Five failures and the mechanism behind each, in order of date. An arrow leads from a mechanism to its consequence, not from one incident to the next. The causes run from arithmetic and conversion errors to an inadequate physical model, so correct rounding alone would not have prevented all five.")

The cases in [Figure 2.7](#/chapter/from-reals-to-machine-numbers/figure-ch03-incident-timeline) range from an error in a division table to an error in a structural model. In scientific computing, an application-level argument may need bounds on discretization, truncation and accumulated roundoff, as well as information about conditioning and uncertain model parameters. Each historical case in the figure concerns a different assumption in such an argument.

## A brief history of floating-point arithmetic

Before IEEE 754, the same numerical program could produce different results on a VAX, an IBM System/360 and a CDC machine. Representations, rounding rules and exceptional values varied across architectures.

Special values are older than any standard. In Raúl Rojas's [reconstruction based on Zuse's 1941 patent application](https://www.inf.fu-berlin.de/inst/ag-ki/rojas_home/documents/1996/Konrad_Zuses_Legacy.pdf), Konrad Zuse's Z3 encodes zero and infinity in the exponent and stops on $0/0$ with an exception lamp. Later, the IBM System/360 normalized its [hexadecimal formats](https://bitsavers.org/pdf/ibm/360/princOps/A22-6821-6_360PrincOpsJan67.pdf) four bits at a time (so a 32-bit float could keep as few as 21 significant binary digits), the CDC 6600 had [separate rounded and unrounded instructions](https://bitsavers.org/pdf/cdc/cyber/cyber_70/60045000_6600_Computer_System_RefMan_Aug63.pdf), DEC's VAX had no infinity or NaN, only [reserved operands](https://bitsavers.org/pdf/dec/vax/archSpec/EY-3459E-DP_VAX_Architecture_Reference_Manual_1987.pdf) that fault, and the Cray-1 [flushed vector underflow to zero](https://bitsavers.org/pdf/cray/CRAY-1/HR-0004-CRAY_1_Hardware_Reference_Manual-PRELIMINARY-1975.OCR.pdf).

### IEEE 754

William Kahan helped develop a common specification for floating-point representations, rounding and exceptional values. Intel's 8087 coprocessor, introduced in 1980, already supported subnormals, infinities, NaNs and extended precision. IEEE 754-1985 followed several years of debate, including over gradual underflow. Kahan received the Turing Award in 1989. [@ieee754_1985] [@kahan1997]

The 8087 stored its leading significand bit explicitly. FloatLib's conventional `FloatFormat` assumes an implicit leading bit, so choosing the same exponent and fraction widths does not reproduce the original hardware encoding.

IEEE 854 described arithmetic in radix two or ten. The 2008 revision of IEEE 754 incorporated decimal formats, required fused multiply-add, and recommended correctly rounded elementary functions. For some inputs a function value lies so close to a rounding midpoint that determining the correct side requires substantial additional precision. We return to this *table maker's dilemma* in [Chapter 10](#/chapter/elementary-functions). [@ieee854_1987] [@ieee754_2008] [@deDinechinLog2007]

### Formal verification of floating-point arithmetic

Early machine-checked developments include Moore, Lynch and Kaufmann's ACL2 proof of the AMD5K86 division microcode, Russinoff's verification of AMD-K7 multiplication, division and square root, and Harrison's formalization of floating-point arithmetic in HOL Light. [@mooreLynchKaufmann1998] [@russinoff1998] [@harrison1999]

Boldo and Melquiond's Flocq library describes floating-point numbers by mathematical grids parameterized by a radix and an exponent function. FloatLib follows that approach for rounded real arithmetic and connects the grid to executable formats in Lean. [Chapter 15](#/chapter/external-validation) compares the results with an implementation extracted from Flocq at matching precisions and exponent bounds. [@boldoMelquiond2011]

### Low-precision arithmetic

Mixed-precision training popularized binary16, while Google's TPUs adopted bfloat16. The two formats occupy the same space but allocate different numbers of bits to the exponent and significand. More recent designs include E4M3 and E5M2 in OCP's OFP8 specification, the FNUZ variants in ONNX, and OCP's block-scaled Microscaling formats. [@micikevicius2018mixed] [@micikevicius2022fp8] [@ocpOfp8] [@onnxFloat8] [@ocpMx]

Posits vary the precision with magnitude, and their quire permits exact accumulation of products within its range. Which trade-off is useful depends on the distribution of values and the required accuracy of the calculation. The last milestone in [Figure 2.8](#/chapter/from-reals-to-machine-numbers/figure-ch04-standards-timeline) is the IEEE P3109 working group's interim report, which describes a parameterized family of low-precision formats. FloatLib's P3109 implementation follows that report. [@gustafsonYonemoto2017] [@positStandard2022] [@deDinechinPosits2019] [@p3109InterimReport]

![Five marks on a line: 1941, the Z3, binary floating point, drawn as a triangle for a machine; 1985, IEEE 754, shared binary rules; 2008, IEEE 754, decimal formats and a required FMA; 2023, OCP, OFP8 and microscaling, these three drawn as filled squares for standards; and 2026, P3109, interim report 4.1, drawn as an open square](assets/ch04-standards-timeline.png "Five milestones in floating-point hardware, standards and proposals. They are in order of date, but the distances between them are not to scale. The open marker is the P3109 interim report, a working-group draft and not an approved standard.")

[Chapter 07](#/chapter/low-precision-formats-for-machine-learning) develops low-precision formats and quantization policies, and [Chapter 08](#/chapter/posits-and-the-quire) studies tapered precision and the quire.

## Further reading

Goldberg's *What Every Computer Scientist Should Know About Floating-Point Arithmetic* [@goldberg1991] is a short introduction to representation and rounding. For a fuller account of arithmetic and its implementation, see Muller et al., *Handbook of Floating-Point Arithmetic* [@mullerHandbook], Kahan's lecture notes [@kahan1997], and Sterbenz's *Floating-Point Computation* [@sterbenz1974].

Higham's *Accuracy and Stability of Numerical Algorithms* [@higham2002] develops the error analysis of numerical algorithms. For a formal treatment of the underlying grids, see Boldo and Melquiond's work on Flocq [@boldoMelquiond2011].

In [Chapter 03](#/chapter/the-numerical-models) we follow one executable addition, prove that it agrees with its reference specification, and connect that proof to the real-valued theory developed here.
