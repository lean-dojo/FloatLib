---
number: "01"
slug: using-the-library
title: "Getting started"
summary: "We use binary32 arithmetic to study representation, rounding, exception flags and a first proof in Lean."
phases: [planner-and-configured, ieee-formats, binary-arithmetic]
---

FloatLib is a Lean library for verified floating-point arithmetic. It provides executable implementations of numerical formats, together with formal specifications and proofs of their correctness.

In this chapter, we use a few examples in binary32 arithmetic to see how floating-point numbers are represented, how arithmetic operations are rounded, and how we can reason about the results directly in Lean.

## What is a floating-point number?

A floating-point format can represent only finitely many real numbers. In a binary format, every finite value can be written in the form

$$
x = (-1)^s m 2^e,
$$

where $s$ is a sign bit, $m$ is a nonnegative integer significand, and $e$ is an integer exponent. The format determines the precision of the significand and the range of exponents.

Two widely used formats are binary32 and binary64, the 32-bit and 64-bit binary formats of the IEEE 754 standard [@ieee754_2019]. Most real numbers cannot be represented exactly in either format. When a number falls between two representable values, rounding determines which one we use.

Consider a familiar example:

```lean standalone
import FloatLib

open FloatLib.Floats

#eval ((0.1 : Binary32) + 0.2) == 0.3
-- true
#eval ((0.1 : Binary64) + 0.2) == 0.3
-- false
```

Why does the comparison change when we change the format? We will return to this example once we can inspect the value stored for the sum.

## Installation

To use FloatLib in an existing Lean project, add the following dependency to your `lakefile.lean`:

```text
require floatlib from git
  "https://github.com/lean-dojo/FloatLib.git" @ "main"
```

Use the Lean and Mathlib versions specified in FloatLib's [toolchain](https://github.com/lean-dojo/FloatLib/blob/main/lean-toolchain) and [Lake configuration](https://github.com/lean-dojo/FloatLib/blob/main/lakefile.lean). Then run:

```bash
lake update
lake exe cache get
lake build
```

You can now import the library in a Lean file:

```lean standalone
import FloatLib

open FloatLib.Floats
```

This import provides the numerical formats, arithmetic operations, inspection commands and proof automation used in this chapter. To run the examples in a file named `Main.lean`, use `lake env lean Main.lean`.

In the FloatLib checkout, the [standalone examples](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Examples/BasicOperations.lean) can be built with:

```bash
lake build FloatLib.Examples
```

For projects that require only certain parts of the library, we describe the [individual imports](#/chapter/using-the-library/imports) at the end of this chapter.

## A first computation

In FloatLib, each numerical format is a Lean type, so we can select binary32 arithmetic simply by giving `x` and `y` the type `Binary32`.

```lean
open FloatLib.Floats

def x : Binary32 := 1.5
def y : Binary32 := 2.25

#eval x + y
-- 3.75
#eval ExecFloat.sqrt y
-- 1.5
#eval x / 3
-- 0.5
#eval ExecFloat.Binary.div x 3 (mode := .up) (status := true)
-- { value := 0.5, status := {}, ternary := Ordering.eq }
```

All of these computations take place in binary32 arithmetic, including the conversion of numerical literals. To perform the same computations in binary64, we only need to change the types of `x` and `y`.

By default, arithmetic operations use round-to-nearest, ties-to-even. When an exact result lies halfway between two adjacent representable values, this rule selects the one whose significand has an even least significant digit.

In the last example we specify the rounding direction with `mode := .up` (toward positive infinity) and request the exception flags and rounding information with `status := true`. The operands and results in this example are exactly representable in binary32, so none of the operations raises an exception flag.

For readers new to Lean, `def` introduces a definition, `#eval` evaluates an expression, and `#check` displays its type [@leanReference].

## Numerical formats

FloatLib provides the binary formats `Binary16`, `BFloat16`, `Binary32`, `Binary64`, `Binary128` and `Binary256`. The library also supports other families of numerical representations, including decimal arithmetic, posits, fixed-point and logarithmic formats.

The binary formats are parameterized by their exponent and fraction widths. For example, we can check the definition of `Binary32` directly:

```lean
example : Binary32 = ExecFloat.Binary (exponentBits := 8) (fractionBits := 23) := rfl
```

Together with the sign bit, this gives a 32-bit representation. Normal binary32 values have 24 bits of significand precision, since their leading bit is implicit.

We can define a binary format with different exponent and fraction widths using the same [[FloatLib.Floats.ExecFloat.Binary]] constructor. Because the arithmetic implementations, backend selection and associated theorems apply across these configurations, we can vary the precision of an algorithm while using the same arithmetic interface.

## Floating-point values and their exact representations

The values $1.5$ and $2.25$ used earlier have finite binary expansions, whereas the expansions of $0.1$ and $0.2$ repeat indefinitely. When we write either decimal literal as a binary32 value, its exact rational value is rounded to the format.

```lean
#eval (0.1 : Binary32) + 0.2
-- 0.3
#eval ((0.1 : Binary32) + 0.2) == 0.3
-- true
#eval ExecFloat.Binary.toRat? ((0.1 : Binary32) + 0.2)
-- some (5033165 / 16777216)
```

The exact value represented by the computed sum is

$$
\frac{5033165}{16777216} = 0.300000011920928955078125.
$$

This value is slightly larger than $3/10$, yet it is also the nearest binary32 value to $3/10$. The comparison returns `true` because the literal `0.3` rounds to the same value as the computed sum.

The function [[FloatLib.Floats.ExecFloat.Binary.toRat?]] exposes the exact rational represented by a finite floating-point value. For infinities and NaNs, it returns `none`.

There are two notions of equality in these examples:

- `==` implements IEEE numerical equality. Positive and negative zero compare equal, while NaN compares unequal to every value, including itself.
- `=` denotes equality of the underlying representations. It distinguishes positive and negative zero, and every representation is equal to itself.

The second notion is useful when proving properties of floating-point implementations, where we want to reason about the precise representation of a computed result.

### Printing floating-point values

Why does Lean print `0.3` for the sum? By default, FloatLib prints the shortest decimal representation that rounds back to the stored value. The longer expansion above and the shorter decimal `0.3` both round to the same binary32 number.

The formatter works directly from the stored representation without converting through the host machine's floating-point type. [Chapter 02](#/chapter/from-reals-to-machine-numbers) develops the mathematical representation in more detail and explains why the corresponding binary64 comparison returns `false`.

## Rounding modes

When the exact result of an operation is not representable, a rounding mode determines which floating-point value is returned. Ordinary arithmetic uses round-to-nearest, ties-to-even by default, and we can choose a different rounding direction with the `mode` argument.

Consider the computation of $1/3$ in binary32:

```lean standalone
import FloatLib

open FloatLib.Floats

#eval ExecFloat.Binary.div (1 : Binary32) 3 (mode := .nearest)
-- 0.33333334
#eval ExecFloat.Binary.div (1 : Binary32) 3 (mode := .up)
-- 0.33333334
#eval ExecFloat.Binary.div (1 : Binary32) 3 (mode := .down)
-- 0.3333333
#eval ExecFloat.Binary.div (1 : Binary32) 3 (mode := .towardZero)
-- 0.3333333
```

The two adjacent binary32 values surrounding $1/3$ are

$$
\frac{5592405}{2^{24}} < \frac{1}{3} < \frac{11184811}{2^{25}}.
$$

Round-to-nearest selects the upper value, since it is closer to the exact quotient. Rounding downward and rounding toward zero select the lower value, since the quotient is positive.

Rounding the quotient in both directions gives us rigorous lower and upper bounds on $1/3$. Later in the chapter we will use these bounds in an interval computation.

Binary arithmetic operations such as [[FloatLib.Floats.ExecFloat.Binary.div]] take their rounding direction from [[FloatLib.Floats.Formats.BinaryInterchange.Model.IEEERoundingMode]], while [conversions between formats](#/chapter/ieee-binary-formats/mixed-format-arithmetic) use `Numerics.RoundingMode`. The usual Lean notation, such as `mode := .down`, works with both interfaces.

## Exception flags

IEEE 754 defines five floating-point exception conditions: invalid operation, division by zero, overflow, underflow and inexact. These conditions provide information about a computation and need not cause execution to stop.

In FloatLib, requesting `status := true` returns three fields:

- `value` is the computed floating-point value.
- `status` contains the [[FloatLib.Numerics.IEEEStatus]] flags raised by the operation.
- `ternary` records the relation between the rounded result and the exact result, where applicable.

The ternary convention follows that of MPFR. Requesting this additional information leaves the computed value unchanged, as [[FloatLib.Floats.Formats.BinaryInterchange.Model.value_add]] states for addition.

```lean standalone
import FloatLib

open FloatLib.Floats

#eval ExecFloat.Binary.div (1 : Binary32) 3 (mode := .down) (status := true)
-- { value := 0.3333333, status := { inexact := true }, ternary := Ordering.lt }
#eval ExecFloat.Binary.div (1 : Binary32) 0 (status := true)
-- { value := inf, status := { divideByZero := true }, ternary := Ordering.eq }
#eval ExecFloat.Binary.mul (1e30 : Binary32) 1e30 (status := true)
-- { value := inf, status := { overflow := true, inexact := true }, ternary := Ordering.gt }
#eval ExecFloat.Binary.mul (1e-30 : Binary32) 1e-30 (status := true)
-- { value := 0, status := { underflow := true, inexact := true }, ternary := Ordering.lt }
```

The first computation raises the inexact flag because $1/3$ cannot be represented exactly. The second returns positive infinity and raises the division-by-zero flag. In the third computation the exact product exceeds the largest finite binary32 value. In the fourth it is positive but smaller than half the smallest positive subnormal, so nearest-even rounding gives zero.

Because FloatLib returns the flags as ordinary data, we can combine the statuses of the two divisions using [[FloatLib.Numerics.IEEEStatus.union]]:

```lean
def thirdDown := ExecFloat.Binary.div (1 : Binary32) 3 (mode := .down) (status := true)
def oneOverZero := ExecFloat.Binary.div (1 : Binary32) 0 (status := true)

#eval FloatLib.Numerics.IEEEStatus.union thirdDown.status oneOverZero.status
-- { divideByZero := true, inexact := true }
```

Each status describes the operation on its stored operands. It does not account for earlier rounding errors, including those introduced when constructing the operands from numerical literals. The formal properties of these flags are developed in [Chapter 05](#/chapter/ieee-binary-formats).

## From computation to proof

So far, we have used `#eval` to inspect the results of floating-point computations. Returning to our first example, we can establish that the sum of `x` and `y` is exactly the binary32 representation of `3.75`:

```lean
example : x + y = 3.75 := by float_decide
```

The `float_decide` tactic establishes this equality through computation in Lean's kernel.

Why does addition give the specified result for *any* pair of inputs? To answer that question, we use a refinement theorem relating executable addition to its formal specification.

```lean
example (a b : Binary32) : a + b = ExecFloat.Spec.add a b :=
  ExecFloat.Proof.add_eq_spec a b
```

The theorem [[FloatLib.Floats.ExecFloat.Proof.add_eq_spec]] establishes equality between the executable result and the [[FloatLib.Floats.ExecFloat.Spec.add]] reference specification for every pair of binary32 inputs, including exceptional values. The library can select a certified implementation according to the format and execution policy while retaining a common specification.

For rewriting expressions involving the usual arithmetic notation, we also provide `ExecFloat.Proof.add_notation_eq_spec`. These theorems concern the floating-point representation itself. When interpreting the result as a real number, we may need additional assumptions, for example to exclude infinities and NaNs. [Chapter 03](#/chapter/the-numerical-models/a-real-valued-specification-of-addition) develops this real-valued specification.

## Organization of the library

The source is organized into three main layers:

- [**Numerics**](https://github.com/lean-dojo/FloatLib/tree/main/FloatLib/Numerics) contains exact numerical representations, rounding theory, mathematical specifications and error bounds.
- [**Kernels**](https://github.com/lean-dojo/FloatLib/tree/main/FloatLib/Kernels) contains executable arithmetic algorithms and their refinement proofs.
- [**Floats**](https://github.com/lean-dojo/FloatLib/tree/main/FloatLib/Floats) provides numerical formats, stored representations and the public arithmetic interface.

[Figure 1.1](#/chapter/using-the-library/figure-ch19-layers) traces a binary32 addition from the public interface to the integer arithmetic kernel that computes the sum. The proof of the kernel's correctness uses the definitions and rounding properties developed in `Numerics`.

![Three stacked boxes: Floats (formats and stored values) with the expression x + y : Binary 8 23, Kernels (integer algorithms) with align, add, round, and Numerics (exact values and contracts) with dyadics and rounding laws. A solid arrow labelled calls runs from Floats to Kernels, and a dotted arrow labelled proved using runs from Kernels to Numerics](assets/ch19-layers.png "The relationship between numerical formats, executable arithmetic kernels and their mathematical specifications. The solid arrow denotes an execution dependency, and the dotted arrow denotes a proof dependency.")

This separation allows us to develop new numerical formats and arithmetic implementations while reusing the underlying mathematical theory. [Chapter 03](#/chapter/the-numerical-models) examines these layers through the implementation and verification of floating-point addition.

## Interval arithmetic

One application of directed rounding is the construction of rigorous numerical enclosures. Although $1/3$ is not representable in binary32, rounding the division downward and upward gives an interval containing it:

$$
\operatorname{rnd}_{\downarrow}(1/3) \leq \frac{1}{3} \leq \operatorname{rnd}_{\uparrow}(1/3).
$$

To see how the bounds propagate through addition, we enclose $1/3$ and $2/3$ separately and add the two intervals.

```lean
open ExecFloat.Binary (Interval)

def enclose (lo hi : Binary32) := Interval.ofBounds lo hi

def oneThird := enclose (ExecFloat.Binary.div 1 3 (mode := .down))
  (ExecFloat.Binary.div 1 3 (mode := .up))
def twoThirds := enclose (ExecFloat.Binary.div 2 3 (mode := .down))
  (ExecFloat.Binary.div 2 3 (mode := .up))

def total := Interval.add oneThird twoThirds

#eval (oneThird.lo, oneThird.hi)
-- (0.3333333, 0.33333334)
#eval (twoThirds.lo, twoThirds.hi)
-- (0.6666666, 0.6666667)
#eval (total.lo, total.hi)
-- (0.99999994, 1.0000001)
```

The endpoints are themselves binary32 values. Interval addition computes the lower endpoint using downward rounding and the upper endpoint using upward rounding. If the supplied bounds are out of order or contain a NaN, this binary `Interval.ofBounds` returns the whole range. The exact rational intervals in [chapter 11](#/chapter/proving-numerical-bounds) instead keep the two supplied endpoints: reversed endpoints describe the empty set.

The resulting interval contains the exact sum, even though neither input rational is representable in binary32. The lower endpoints add exactly to $1-2^{-24}$. The upper endpoints sum to $1+2^{-25}$, which rounds upward to $1+2^{-23}$. The final enclosure is therefore

$$
\left[1-2^{-24},\,1+2^{-23}\right].
$$

The enclosure is asymmetric because the spacing between consecutive binary32 values changes at $1$.

### Proving the enclosure

To prove that the intervals contain the intended values, we first check that their endpoints are finite and correctly ordered.

```lean
theorem oneThird_valid : Interval.Valid oneThird := by decide +kernel
theorem twoThirds_valid : Interval.Valid twoThirds := by decide +kernel
theorem total_valid : Interval.Valid total := by decide +kernel
```

Validity is decidable, so these proofs can be established by evaluating the corresponding conditions in Lean's kernel. Next, we relate the floating-point endpoints to their exact rational representations:

```lean
theorem oneThird_mem : Interval.RealMem oneThird (1 / 3) := by
  rw [Interval.realMem_iff,
    ExecFloat.Binary.toReal_of_toRat?_eq_some (q := 5592405 / 2 ^ 24) (by decide +kernel),
    ExecFloat.Binary.toReal_of_toRat?_eq_some (q := 11184811 / 2 ^ 25) (by decide +kernel)]
  norm_num

theorem twoThirds_mem : Interval.RealMem twoThirds (2 / 3) := by
  rw [Interval.realMem_iff,
    ExecFloat.Binary.toReal_of_toRat?_eq_some (q := 5592405 / 2 ^ 23) (by decide +kernel),
    ExecFloat.Binary.toReal_of_toRat?_eq_some (q := 11184811 / 2 ^ 24) (by decide +kernel)]
  norm_num
```

These proofs reduce interval membership to inequalities between exact rational numbers, which Mathlib's `norm_num` tactic can establish.

Finally, we can prove that `total` contains $1$ directly from the soundness theorem for interval addition:

```lean
theorem total_mem : Interval.RealMem total 1 := by
  have h := Interval.add_sound oneThird twoThirds oneThird_valid twoThirds_valid oneThird_mem
    twoThirds_mem
  rw [show (1 / 3 + 2 / 3 : ℝ) = 1 by norm_num] at h
  exact (Interval.eRealMem_coe_iff_of_valid total_valid 1).mp h
```

The theorem [[FloatLib.Floats.ExecFloat.Binary.Interval.add_sound]] guarantees that if two valid intervals contain real numbers $x$ and $y$, their interval sum contains $x+y$. Its conclusion is expressed over the extended reals to accommodate possible overflow. Since we have also proved that `total` is valid, we can recover the corresponding statement over the real numbers.

In a longer computation we can use the same argument at each addition, provided we check the validity of the intervals we pass to the next operation. This condition matters when a soundness theorem allows an infinite endpoint and the next operation requires finite inputs. [Chapter 11](#/chapter/proving-numerical-bounds) develops interval arithmetic and roundoff error analysis in greater detail.

## Inspecting numerical formats

FloatLib provides inspection commands for understanding the numerical properties and implementation of a format.

```lean
#float_info Binary32
#float_info [errors] Binary32
```

For binary32, the report includes:

| Property | Description |
| --- | --- |
| Storage | `UInt32` |
| Fraction width | 23 bits |
| Significand precision | 24 bits for normal values |
| Arithmetic implementation | Fixed-format word kernels under the balanced execution policy |
| Absolute error | A half-ulp bound for round-to-nearest, under the relevant assumptions |
| Relative error | A bound of $2^{-24}$ in the nonzero normal range |

The report also includes the numerical constants associated with the format:

| Constant | Binary32 value |
| --- | --- |
| Largest finite value | $(2-2^{-23})2^{127}$ |
| Machine epsilon | $2^{-23}$ |
| Smallest positive normal | $2^{-126}$ |
| Smallest positive subnormal | $2^{-149}$ |

These constants are available directly through `ExecFloat.Binary.maxFinite`, `epsilon`, `minNormal` and `minSubnormal`. The function `ExecFloat.Binary.ulp` gives the unit in the last place associated with a floating-point value.

For more detailed information, use:

```lean
#float_info! Binary32
#float_info! [errors] Binary32
#float_help
```

The extended reports include backend cost estimates and the theorem statements associated with the reported error bounds. These commands are also useful for custom formats, where the precision, range and selected arithmetic implementations may not be immediately apparent.

## Imports

Most of the functionality introduced in this chapter is available through:

```lean standalone
import FloatLib
```

Elementary and transcendental functions for configured binary formats require an additional import:

```lean standalone
import FloatLib.Floats.Formats.BinaryInterchange.Configured.Transcendentals
```

This provides the `MathFunctions` instances for the executable and mathematical model types, together with floating-point exponentiation on model values.

The library also provides two interfaces for correctly rounded transcendental functions. The functions in `ExecFloat.Binary.Certified` perform certified searches and return either a correctly rounded result or information about why certification was unsuccessful. The functions in `ExecFloat.Binary.CorrectlyRounded` provide correctly rounded implementations of `exp`, `log`, `expm1`, `logp1` and weighted exponentials on IEEE formats.

Opening the `FloatLib.Floats.Formats.BinaryInterchange.CorrectlyRoundedMath` scope selects the correctly rounded implementations of `exp` and `log` in generic `MathFunctions` code.

For the `roundoff` tactic introduced in [Chapter 11](#/chapter/proving-numerical-bounds/roundoff-error-in-a-floating-point-program), use:

```lean standalone
import FloatLib.Tactic.Roundoff
```

Depending on the application, it may be preferable to import only the relevant part of the library.

| Import | Functionality |
| --- | --- |
| `FloatLib.Floats.ExecFloat` | Executable arithmetic, conversions and refinement theorems |
| `FloatLib.Floats.Formats.BinaryInterchange.Configured` | Configured binary formats and arithmetic |
| `FloatLib.Floats.Formats.BinaryInterchange.Semantics` | Real-valued specifications and theorems |
| `FloatLib.Floats.Formats.Posit` | Posit arithmetic |
| `FloatLib.Numerics` | Representation-independent numerical theory |
| `FloatLib.Floats.ExecFloat.Runtime` | Certified executable arithmetic without proof automation and inspection commands |

The test workspace contains a separate [Arb adapter](https://github.com/lean-dojo/FloatLib/blob/main/tests/FloatLibTests/Arb/ModelTranscendentals.lean) that calls Arb through `python-flint`.

## Further examples

The examples in the repository extend the material introduced in this chapter to several other settings:

- [Interval arithmetic with decimal and posit endpoints](#/chapter/proving-numerical-bounds/choice-of-endpoint-format).
- [Exact accumulation of sums and dot products followed by a single rounding](#/chapter/the-mathematics-of-rounding/exact-accumulation-with-one-final-rounding).
- [Real-valued correctness proofs for floating-point arithmetic](#/chapter/the-numerical-models/applying-the-specification-to-binary32).
- [Mixed-precision computations and conversions between formats](#/chapter/ieee-binary-formats/mixed-format-arithmetic).
- [Complex arithmetic and its rounding semantics](#/chapter/ieee-binary-formats/complex-arithmetic).
- [The development of new numerical formats and arithmetic backends](#/chapter/the-numerical-models/extending-the-library).

In [Chapter 02, *How floating-point numbers work*](#/chapter/from-reals-to-machine-numbers), we develop the mathematical foundations of floating-point arithmetic, beginning with the representation of finite values and the relationship between precision and rounding error.
