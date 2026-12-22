---
number: "10"
slug: elementary-functions
title: "Elementary functions"
summary: "Approximating elementary functions, certifying a rounding decision and computing a correctly rounded result."
phases: [binary-arithmetic, status-and-directed, elementary-functions]
---

Even an approximation to sine accurate to eight decimal digits can round to the wrong binary32 value. Near a midpoint we need to know which side contains the exact answer.

For square roots we can settle the midpoint question exactly: square the midpoint and compare it with the input. For exponentials and logarithms we can instead enclose the answer between two rationals. If both endpoints round to the same word, we know which word to return.

## Levels of accuracy for elementary functions

A *correctly rounded* result is the exact real answer rounded once in the selected direction. In nearest-even mode a midpoint goes to the neighbour with an even last bit. The following binary interfaces differ in both their return types and their proofs.

| Kind | Namespace | Functions | Result |
| --- | --- | --- | --- |
| Approximate | `ExecFloat.Binary` | `exp`, `log`, `sin`, `cos`, `sinCos`, `sinh`, `cosh`, `tanh`, `pow` | A value, with no general accuracy proof for all but `pow`. On an IEEE descriptor every finite result of `pow` at a finite positive base and a finite exponent is proved to be the nearest-even rounding of the real power, and on the other descriptors every power of a finite positive base by a finite non-integral exponent. We test all but `sinCos` against MPFR. |
| Certified | `ExecFloat.Binary.Certified` | `exp`, `log`, `pow`, `expm1`, `logp1` | `.ok` with a value proved finite and nearest-even rounded, or `.error` with the reason. A call can fail on a valid input. |
| Correctly rounded, value only | `ExecFloat.Binary.CorrectlyRounded` | `exp`, `log`, `expm1`, `logp1`, `expMul` | A value every time. On an IEEE descriptor, for a finite input in the domain, it's proved to be the nearest-even rounding of the exact result, or the signed infinity once that result reaches the overflow threshold. |
| Correctly rounded, with status | `ExecFloat.Binary.CorrectlyRounded` | `sin`, `cos`, `log2`, `powr`, `atan2`, `pow` and other IEEE 754-2019 §9.2 operations | Returns the value, exception flags and a ternary comparison with the exact result, in the rounding direction we choose. For finite unary inputs in the domain with nonzero real result, [[FloatLib.Floats.Formats.BinaryInterchange.Model.Transcendentals.CorrectlyRounded.UnaryFunction.apply_roundsTo]] gives the rounded value, including directed overflow. If the real result is zero, [[FloatLib.Floats.Formats.BinaryInterchange.Model.Transcendentals.CorrectlyRounded.UnaryFunction.isZero_apply]] proves the result is a zero, and [[FloatLib.Floats.Formats.BinaryInterchange.Model.Transcendentals.CorrectlyRounded.Function.cosPi_apply_of_den_eq_two]] that `cosPi` at a half-integer is `+0` with no flag. Separate theorems give the unary status flags and the rounding guarantees for the two-argument functions, each under its own domain conditions. |

For example, `ExecFloat.Binary.sin x` gives a value-only approximation. With the `FloatLib.Floats.Formats.BinaryInterchange.Configured.CorrectlyRounded` import, `ExecFloat.Binary.CorrectlyRounded.sin x` gives the sine together with its status. The [IEEE function table](#/chapter/ieee-binary-formats/correctly-rounded-mathematical-functions) covers the other rounding directions and the hypotheses for the two-argument functions.

## Squares, roots and the hypotenuse

Suppose we want the hypotenuse of a right triangle with both legs near $10^{20}$. Binary32, IEEE's 32-bit format, can store the sides and the long side, but not the square of either one, so the textbook formula `sqrt (x * x + y * y)` overflows before it ever reaches the square root. FloatLib's `hypot`, short for hypotenuse, forms the exact sum of squares and rounds only the root, so for these sides its answer stays finite.

`hypot` and its relatives, the [algebraic operations](https://github.com/lean-dojo/FloatLib/tree/main/FloatLib/Floats/Formats/BinaryInterchange/Algebraic), built from arithmetic and roots alone, use the same [binary descriptors and storage choices](#/chapter/ieee-binary-formats/custom-exponent-and-fraction-widths) as ordinary arithmetic. We've proved that on an IEEE descriptor, a finite result from finite inputs is the exact answer, rounded once to nearest-even. Here's the exact expression for each operation:

| Operation | Exact expression before nearest-even rounding |
| --- | --- |
| `square x` | $x^2$ |
| `rSqrt x` | $1/\sqrt{x}$ |
| `hypot x y` | $\sqrt{x^2+y^2}$ |
| `pown x n` | $x^n$, with an integer exponent |
| `rootn x n` | The signed $n$th root, or its reciprocal for a negative degree |

If we start with small whole numbers, `toRat?` shows each result as an exact fraction:

```lean standalone
import FloatLib

open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

#eval ExecFloat.Binary.toRat? (ExecFloat.Binary.square (3 : Binary32))
-- some 9
#eval ExecFloat.Binary.toRat? (ExecFloat.Binary.hypot (3 : Binary32) 4)
-- some 5
#eval ExecFloat.Binary.toRat? (ExecFloat.Binary.rSqrt (4 : Binary32))
-- some (1 / 2)
#eval ExecFloat.Binary.toRat? (ExecFloat.Binary.pown (2 : Binary32) (-3))
-- some (1 / 8)
#eval ExecFloat.Binary.toRat? (ExecFloat.Binary.rootn (-8 : Binary32) 3)
-- some (-2)

def largeForHypot : Binary32 := 100000000000000000000
#eval Model.isInfinite (ExecFloat.Binary.toModel (largeForHypot * largeForHypot))
-- true
#eval ExecFloat.Binary.isFinite (ExecFloat.Binary.hypot largeForHypot largeForHypot)
-- true
```

In the last example, direct multiplication overflows while `hypot` returns a finite result. Its computation uses the integer significands and exponents to form the exact sum of squares before rounding the root. More generally, a root computation scales the radicand to a rational $a/b$. The integer-root kernel computes a significand $c$ satisfying $c^n b\le a<(c+1)^n b$, and an exact midpoint comparison determines the nearest-even result. The [integer-root theorem](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Kernels/IntegerRoot/Proof.lean) proves agreement with Mathlib's `Nat.nthRoot` for every input and degree. Precision and exponent range are descriptor parameters, so the proofs also apply to custom widths.

### Arithmetic specifications

The [real-valued specifications](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/Formats/BinaryInterchange/Configured/Algebraic/Proof.lean), such as [[FloatLib.Floats.Formats.BinaryInterchange.Model.toReal_hypot_eq_roundAt]] and [[FloatLib.Floats.Formats.BinaryInterchange.Model.toReal_rootn_eq_roundAt]], identify a finite result with the rounding of the real expression. They assume a conventional IEEE descriptor and a finite result, which rules out the invalid cases and the poles (where the exact answer is infinite), so `hypot` needs nothing more. `pown` and `rootn` need a finite base (zero included), and `rSqrt` needs a finite input, since its finite result already rules out zero and negative inputs. The configured versions, on the types we compute with, cover the calls above as written, and `square_eq_mul` proves that squaring gives the complete encoded multiplication result.

### Exceptional inputs

A root of degree zero, or an even-degree root of a negative nonzero value, is NaN (not a number). Negative degrees give reciprocal roots, including the signed infinities at zero. And in `hypot` an infinity beats a quiet NaN, the ordinary kind, while a signaling NaN, one meant to raise an alarm when used, is quieted and propagated.

## Approximations to transcendental functions

For transcendental functions such as the exponential and logarithm, we begin with an approximation and then examine what is needed to certify its rounding. Import the optional [binary transcendental module](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/Formats/BinaryInterchange/Configured/Transcendentals.lean) and every `ExecFloat.Binary` type gets value-only approximations (a number, with no claim about its accuracy) of `exp`, `log`, `sin`, `cos`, `sinCos`, `sinh`, `cosh` and `tanh`. It also gets a `pow` that lifts `Model.pow` (`Model` is FloatLib's bit-level reference for a format), and `MathFunctions` instances, which let generic code call them.

These kernels always round to nearest-even, take no rounding direction and return no status flags, IEEE's record of events such as overflow. They need the named import, because `import FloatLib` on its own gives us the `MathFunctions` class and its host `Float` instance but not these binary functions. Let's ask binary32 for $e$:

```lean standalone
import FloatLib
import FloatLib.Floats.Formats.BinaryInterchange.Configured.Transcendentals

open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

#eval ExecFloat.Binary.exp (1 : Binary32)
-- 2.7182817
#eval ExecFloat.Binary.toBits32 (ExecFloat.Binary.exp (1 : Binary32))
-- 1076754516
#eval ExecFloat.Binary.log (ExecFloat.Binary.exp (1 : Binary32))
-- 0.99999994
#eval ExecFloat.Binary.exp (100 : Binary32)
-- inf

example (x : Binary32) :
    ExecFloat.Binary.toModel (ExecFloat.Binary.exp x) = Model.exp (ExecFloat.Binary.toModel x) :=
  ExecFloat.Binary.toModel_exp x
```

We get `2.7182817`, which is $2850325 \cdot 2^{-20} = 2.71828174591\ldots$, the binary32 value nearest to $e$, and `toBits32` shows its *word* (the raw bits read as a whole number), 1076754516 or `0x402df854`. Take the logarithm of that value and we get $1 - 2^{-24}$ instead of $1$. That happens to be correctly rounded. The logarithm of $2850325 \cdot 2^{-20}$ is about $0.99999996963214$, which lies between the binary32 midpoints $1 - 3 \cdot 2^{-25}$ and $1 - 2^{-25}$, so it rounds to $1 - 2^{-24}$. And $e^{100}$ is too big for binary32, so it prints `inf`.

The `example` at the end uses `toModel_exp`, which says the configured call decodes to `Model.exp` of the decoded input. Every function has this lemma, so model proofs carry over, but it relates two implementations, the configured call and the model, and says nothing about the real exponential. For that guarantee we use the [correctly rounded functions](#/chapter/elementary-functions/total-correctly-rounded-functions) below or our [posit functions](#/chapter/posits-and-the-quire/exponentials-and-logarithms), which come with proved real-rounding equations.

**Note:** Inside `open scoped FloatLib.Floats.Formats.BinaryInterchange.CorrectlyRoundedMath`, the `exp` and `log` of the `MathFunctions` instances on an IEEE descriptor are the [correctly rounded functions](#/chapter/elementary-functions/total-correctly-rounded-functions), not the approximations.

### Exponentiation

`pow x y` computes $x^y$. We haven't proved a general accuracy bound for the approximation kernels, with one exception: `pow` is correctly rounded on an IEEE descriptor whenever its result is finite, at a finite base and a finite exponent with the base positive or the exponent integral, and on the other descriptors at a finite positive base and a finite non-integral exponent. With a finite base, a finite integral exponent and a finite result, [[FloatLib.Floats.Formats.BinaryInterchange.Model.Power.toReal_pow_of_eq_intCast]] proves that `Model.pow` on an IEEE descriptor is the nearest-even rounding of the exact power.

For a finite positive base and any other finite exponent, `pow` first runs the certified search [[FloatLib.Floats.Formats.BinaryInterchange.Model.Transcendentals.Certified.pow]], which we come back to below. Whenever it settles, [[FloatLib.Floats.Formats.BinaryInterchange.Model.Power.pow_spec_of_certified]] proves the result finite and correctly rounded, and a certified range failure gives positive infinity. On a descriptor other than IEEE, where the search doesn't run, the `pow` of IEEE 754-2019 §9.2 in the `CorrectlyRounded` namespace decides the rounding by exact comparisons. On an IEEE descriptor, an exact result on a rounding boundary (a midpoint between two neighbours) and a search that runs out of attempts go to [[FloatLib.Floats.Formats.BinaryInterchange.Model.Power.scaledPow]], which makes the same kind of exact comparisons with the powers of two kept apart: it rounds the power divided by a power of two near it, in the format with the bias moved by that power, and compares $s^y 2^{y e - k}$ for the base $s 2^e$ with each candidate ([[FloatLib.Numerics.RationalPower.compareScaled]]). So in a format with a 42-bit exponent field this route builds neither the base nor the result as a rational. On an IEEE descriptor every finite result at a finite positive base and a finite exponent is the nearest-even rounding of the real power ([[FloatLib.Floats.Formats.BinaryInterchange.Model.Power.toReal_pow_of_pos]]), and on the other descriptors, OCP E4M3 among them, a finite positive base and a finite non-integral exponent give the nearest rounding of the real power ([[FloatLib.Floats.Formats.BinaryInterchange.Model.Power.pow_roundsTo_of_not_isIEEE]]). To inspect a failed attempt, `ExecFloat.Binary.Certified.pow x y` runs the search alone and returns it instead.

### Argument reduction for trigonometric functions

For sine and cosine, we can subtract any whole number of turns without changing the answer. So our kernels first take away whole quarter turns, multiples of $\pi/2$, a step called argument reduction. They use the method of Payne and Hanek, multiplying the significand $m$ of $x = m \cdot 2^e$ by a window of $2/\pi$ from a cache of proved bounds. For a significand of $k$ bits the first window has $2k + 53$ bits plus the fraction width of the format, at most 211 in binary64. Arguments below $3/4$ are their own reduced argument and need no window. [[FloatLib.Numerics.Enclosure.ArgumentReduction.reduceWindow_spec]] bounds the error of the remainder by $2m$ units of its last place, and [[FloatLib.Numerics.Enclosure.ArgumentReduction.QuarterTurns.Reduces.exists_sin_cos_eq_rotate]] recovers the sine and cosine of $x$ from the reduced argument and the quadrant.

Does a wide enough window always exist? For nonzero dyadic $x$, a number $m \cdot 2^e$ like every finite float, it does, because $2x/\pi$ is irrational ([[FloatLib.Numerics.Enclosure.ArgumentReduction.exists_accepting_window]]), but we haven't proved that one of the permitted windows is accepted. For an argument of at least $3/4$, each call tries the first window if it fits within $2^{21}$ bits of $2/\pi$, then at most four doublings that still fit, stopping at the first that passes, and gives the format's invalid result if none passes. In a format with at most 524,258 fraction bits, the first window fits for every finite argument below $2^{2^{20}}$. That covers every exponent field of at most 21 bits with the conventional bias, and in wider fields the largest arguments give the invalid result. Below that limit the runtime check has accepted a window at every input we tried, including every finite sine and cosine argument in the MPFR gate below and each format's two hard-case inputs closest to a multiple of $\pi/2$. For binary64 that's $6381956970095103 \cdot 2^{797}$, only $2^{-60.9}$ away, and it's accepted at its first window.

The cache isn't only for sine and cosine. It also holds $\log 2$ for the exponential and the logarithm, and every constant in it is proved within two units of its last place at every precision ([[FloatLib.Numerics.Enclosure.Constants.piLevel_twoOverPi_spec]], `piLevel_halfPi_spec` and [[FloatLib.Numerics.Enclosure.Constants.ln2Fixed_spec]]). [[FloatLib.Floats.Formats.BinaryInterchange.Model.pi]] rounds an *enclosure* from the cache, a pair of bounds that trap the true value, and [[FloatLib.Floats.Formats.BinaryInterchange.Model.toReal_pi_eq_roundAt]] proves it correctly rounded in every IEEE format.

### Validation of the approximations

The approximation kernels themselves have no general accuracy proof, so we measure them. Our [MPFR gate](#/chapter/external-validation/elementary-function-comparisons), a test suite, compares `exp`, `log`, `sin`, `cos`, `sinh`, `cosh`, `tanh`, `pow` and `pi` with MPFR's correctly rounded results in six formats, and every case in its three tiers matches, with an empty list of known failures.

## Certifying exponentials and logarithms

The functions `ExecFloat.Binary.Certified.exp`, `log`, `pow`, `expm1` and `logp1` refine rational enclosures until both endpoints round to the same finite encoding. A successful call returns `.ok result`. The success theorems prove that this result is finite and equals nearest-even rounding of the real function. If the search does not establish the condition, the call returns `.error` with a reason. A valid input can therefore produce an error when the search budget is insufficient. These functions do not return an uncertified approximation on failure.

Inside, a [containment proof](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Numerics/Enclosure/Elementary/BinaryGridProof.lean) combines Mathlib's series bounds with polynomial evaluation on a binary grid, rounded outward so the true value stays inside, at every working width, and a failed check retries with a higher degree or a wider grid. The logarithm's series uses *rectangular splitting*, a method that reduces the number of expensive multiplications in a long series, from [Johansson's account of elementary-function implementation](https://arxiv.org/abs/1410.7176). Watch the budget in these calls: it allows the first call twelve enclosure attempts and the third none.

```lean standalone
import FloatLib
import FloatLib.Floats.Formats.BinaryInterchange.Configured.Transcendentals

open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

#eval (ExecFloat.Binary.Certified.exp (1 : Binary32)
  (budget := { initialDegree := 8, maxAttempts := 12 })).map ExecFloat.Binary.toBits32
-- Except.ok 1076754516

#eval (ExecFloat.Binary.Certified.log (2 : Binary32)).map ExecFloat.Binary.toBits32
-- Except.ok 1060205080

#eval (ExecFloat.Binary.Certified.exp (1 : Binary32)
  (budget := { maxAttempts := 0 })).map ExecFloat.Binary.toBits32
-- Except.error .inconclusive

#eval (ExecFloat.Binary.Certified.log (-1 : Binary32)).map ExecFloat.Binary.toBits32
-- Except.error .domain

example (x y : Binary32) (budget : Certified.Budget)
    (h : ExecFloat.Binary.Certified.exp x (budget := budget) = Except.ok y) :
    ExecFloat.Binary.toReal y =
      Model.roundAt FloatFormat.binary32 (Real.exp (ExecFloat.Binary.toReal x)) :=
  ExecFloat.Binary.Certified.toReal_of_exp_eq_ok h
```

The first call returns 1076754516, the same word the approximation gave for $e$, and this time it comes with a proof. In the third, even the valid input 1 comes back `inconclusive`, because its budget permits no enclosure attempts. The fourth fails with `domain`, and the `example` is the success theorem for `exp`.

### The search budget

By default the Taylor polynomial (a truncated power series) has degree 8, with at most 16 direct enclosure attempts, counting retries at higher working precision. `Certified.Budget` bounds those attempts, **not total work or running time**, because the exponential's preliminary underflow and overflow comparisons aren't counted and each retry works at a higher degree or precision than the one before. Custom widths work if they use conventional IEEE encoding and bias.

### Unsuccessful certification

A failed call says why. We get `unsupportedFormat` for another encoding, `nonfiniteInput` for a NaN or an infinity, `domain` for a nonpositive logarithm argument or power base, and `range` for an exponential or power whose exact result reaches the overflow threshold, the largest finite value plus half an ulp (a unit in the last place, the gap between neighbouring floats there). For a power the first enclosure decides that when it lies above the logarithm of the threshold, and an exact comparison with the threshold decides it after a search that didn't settle. `inconclusive` means the search didn't settle within its budget, with no claim about whether more refinement would succeed, and we don't promise success on every valid input. A successful call certifies a finite rounded value and returns no IEEE status flags.

<details>
<summary>What the transcendental certificates state</summary>

A `StableEnclosure` records that the bounds $l\le f(x)\le u$ of a `RealEnclosure` round to the same destination value, and `CertifiedRoundedResult.toReal_value_eq_roundAt` proves the accepted stored result correctly rounded. Our [contract module](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/Formats/BinaryInterchange/Transcendentals/Contract.lean) supplies enclosure constructors and theorems for combining them. An `ApproximationCertificate` claims that a kernel returns, on every finite input, a finite value within a given absolute error, and `ApproximationCertificateOn` restricts the claim to a stated domain. `CorrectlyRoundedCertificateOn` asks for correct rounding throughout its domain. These types state proof obligations. We don't supply a certificate for the value-only approximation kernels, so `#float_info` reports that framework as conditional, and a generic accuracy theorem needs that kernel certificate first.

</details>

## Accuracy near zero

The functions `expm1` and `logp1` compute $e^x - 1$ and $\log(1 + x)$, and near zero, writing either one as two floating-point operations can lose the whole answer. We can see the loss with the binary32 input $x = 2^{-26}$, called `tiny` below. The rounded sum $1 + x$ is already $1$, whose logarithm is $0$, so every bit of the answer is gone. `expm1` subtracts one from the rational enclosure before rounding, and `logp1` forms `1 + x` exactly before enclosing its logarithm, and both round to $x$:

```lean standalone
import FloatLib
import FloatLib.Floats.Formats.BinaryInterchange.Configured.Transcendentals

open FloatLib.Floats
def tiny : Binary32 := 1 / 67108864

#eval (1 : Binary32) + tiny == 1
-- true
#eval (ExecFloat.Binary.Certified.expm1 tiny).map (· == tiny)
-- Except.ok true
#eval (ExecFloat.Binary.Certified.logp1 tiny).map (· == tiny)
-- Except.ok true
```

Both certified calls come back `.ok` with `tiny` itself. The success theorems `Certified.toReal_of_expm1_eq_ok` and `Certified.toReal_of_logp1_eq_ok` connect these results to `Real.exp x - 1` and `Real.log (1 + x)`. The two operations keep the sign of a zero input, and `logp1` requires $x > -1$ and fails with `domain` otherwise. `Certified.expm1` and `Certified.logp1` have no approximate counterpart, and their total versions, which always return a value, are among the [correctly rounded functions](#/chapter/elementary-functions/total-correctly-rounded-functions).

## Total correctly rounded functions

A bounded certified search can return an error even for a valid input. `ExecFloat.Binary.CorrectlyRounded.exp`, `log`, `expm1`, `logp1` and `expMul`, where `expMul x w`, exp then multiply, rounds $e^x w$ once, are total operations. They live in the [correctly rounded module](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/Formats/BinaryInterchange/Configured/CorrectlyRounded.lean), which the transcendental module also imports. Each first runs an enclosure search within its `budget` (for `exp` and `expm1`, the certified search). If that doesn't settle, exact comparisons of the real result with rational rounding candidates decide, as they do for `Model.pi` and the [posit functions](#/chapter/posits-and-the-quire/exponentials-and-logarithms). This fallback uses exact comparisons to determine the rounded result when the bounded enclosure search is inconclusive.

If we start with no enclosure attempts at all, we can watch the exact comparisons take over:

```lean standalone
import FloatLib
import FloatLib.Floats.Formats.BinaryInterchange.Configured.CorrectlyRounded

open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

#eval ExecFloat.Binary.toBits32
  (ExecFloat.Binary.CorrectlyRounded.exp (1 : Binary32) (budget := { maxAttempts := 0 }))
-- 1076754516

#eval ExecFloat.Binary.CorrectlyRounded.exp (100 : Binary32) * 1e-10
-- inf
#eval ExecFloat.Binary.CorrectlyRounded.expMul (100 : Binary32) 1e-10
-- 2.6881172e33

example (x : Binary32) (hx : ExecFloat.Binary.isFinite x = true)
    (hrange : Real.exp (ExecFloat.Binary.toReal x) <
      Model.Transcendentals.Certified.overflowThreshold FloatFormat.binary32) :
    ExecFloat.Binary.toReal (ExecFloat.Binary.CorrectlyRounded.exp x) =
      Model.roundAt FloatFormat.binary32 (Real.exp (ExecFloat.Binary.toReal x)) :=
  ExecFloat.Binary.CorrectlyRounded.toReal_exp_eq_roundAt hx hrange
```

With the setting that made the certified call come back `inconclusive`, we now get 1076754516, the binary32 word nearest to $e$, because the exact comparisons decide. The next two calls are the `hypot` problem with an exponential in it. Since $e^{100} \approx 2.69 \cdot 10^{43}$ is beyond binary32's largest finite value, rounding the exponential first leaves an infinity that multiplying by the binary32 value nearest $10^{-10}$ can't bring back. `expMul` rounds the product once and gets a finite $2.69 \cdot 10^{33}$.

### The correct-rounding theorem

The final example states the real-valued specification. The theorem `toReal_exp_eq_roundAt`, says the result is the nearest-even rounding of $e^x$ below `Certified.overflowThreshold`, the largest finite value plus half its ulp. At or beyond it, `toModel_exp_eq_nativeOverflow` gives $+\infty$. `expm1`, `log`, `logp1` and `expMul` have the same two cases. For `log`, `logp1` and `expMul` the threshold applies to the magnitude of the exact result, beyond which we get the infinity of its sign. All of these theorems need an IEEE descriptor and a finite input in the domain. NaNs, infinities, zeros and arguments outside the domain get their IEEE 754 results, and a finite logarithm can only come from a positive input (`toReal_pos_of_isFinite_log`). If we need another rounding direction or the flags, `Model.Transcendentals.Directed.exp`, `expm1`, `log` and `logp1` take the direction and return the whole outcome, and their theorems hold for every format descriptor, the eight-bit formats included ([the IEEE function table](#/chapter/ieee-binary-formats/correctly-rounded-mathematical-functions) has an example).

### Termination of the search

To compare an exponential with a positive boundary $b$, we compare the argument with $\log b$ and refine logarithm enclosures until one excludes the candidate. That terminates because the logarithm of a positive rational other than one is irrational ($\log 1 = 0$ is decided on its own). So the budget only decides how long the search runs, and no correctness theorem has a premise on it. We proved termination, but the proof bounds neither the number of refinements nor the size of the rationals.

## Enclosures for the error function

What can we prove if the two endpoints round differently? For a finite IEEE binary input $x$, we enclose the real value $\operatorname{erf}(x)$ between two rationals. If both ends round to the same word, that word is the correctly rounded result. Even a narrow enclosure can straddle a rounding boundary. Even then, `Model.erf_finite_rounding` gives a finite result with absolute error at most $u|\operatorname{erf}(x)| + 2\eta$, where $u$ and $\eta$ are the unit roundoff and underflow allowance for the chosen direction.

[Chapter 11](#/chapter/proving-numerical-bounds/bounds-for-special-and-transcendental-functions) gives the corresponding bounds for the Gaussian, gamma, beta, zeta and Bessel families and derives a certified approximation from rational endpoints.

## Elementary functions in decimal arithmetic

The decimal formats use the same binary-grid enclosures through the `Transcendentals.Certified` API, whose optional import gives us `expm1` and `logp1` on the [decoded decimal data](#/chapter/decimal-arithmetic/binary-encodings-of-decimal-values). On the decimal32 input $10^{-9}$ both keep the increment that would vanish if $1+x$ were rounded on its own:

```lean standalone
import FloatLib
import FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.Certified.Proof
open FloatLib.Floats.Formats.DecimalInterchange

def tiny : Datum := 1e-9
#eval (Transcendentals.Certified.expm1 Format.decimal32 tiny).bind Datum.toRat?
-- some (1 / 1000000000)
#eval (Transcendentals.Certified.logp1 Format.decimal32 tiny).bind Datum.toRat?
-- some (1 / 1000000000)
#eval (Transcendentals.Certified.logp1 Format.decimal32 (-1)).bind Datum.toRat?
-- none

example (x y : Datum) (budget : FloatLib.Floats.Certified.Budget)
    (h : Transcendentals.Certified.logp1 Format.decimal32 x (budget := budget) = some y) :
    Transcendentals.toReal y = Transcendentals.roundAt Format.decimal32
      (Real.log (1 + Transcendentals.toReal x)) :=
  Transcendentals.Certified.toReal_of_logp1_eq_some h
```

When a call succeeds, [[FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.Certified.applyUnary_spec]] proves that its result is valid, finite and nearest-even rounded, for these two functions and the other 28 unary members. At a valid zero both functions return the zero of its sign at quantum exponent $0$, the stored exponent that tells $1.20$ from $1.2$, or at the nearest quantum exponent that the format has: the exponent that C23 prefers for these functions. Their success theorems work for arbitrary decimal layouts, including quantum ranges that exclude zero. Invalid or nonfinite datums return `none`, and so do `logp1` inputs at or below $-1$ (the third call above), overflow, and refinement that doesn't settle. As on the binary side, `Certified.Budget` limits enclosure attempts, not the exact exponential comparisons that settle the tail and overflow cases, and success gives us no IEEE status flags.

The same import has the other functions that IEEE 754-2019 recommends in clause 9.2, under their names in the standard: `exp`, `log`, `exp2`, `exp10`, `log2`, `log10` with their `m1` and `p1` forms, the trigonometric functions in radians and in half-turns with their inverses, the hyperbolic functions with their inverses, `powr` and `compound`. Apart from the signed-zero shortcut, these other functions use an expression certificate rather than the budgeted search above. They enclose an expression on a binary grid and return a finite datum when the bounds certify its rounding:

```lean standalone
import FloatLib
import FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.Certified.Proof
open FloatLib.Floats.Formats.DecimalInterchange

def half : Datum := 0.5
#eval Transcendentals.Certified.exp2 Format.decimal64 half ==
  some (.finite false 1414213562373095 (-15))
-- true
#eval Transcendentals.Certified.sin Format.decimal64 half ==
  some (.finite false 4794255386042030 (-16))
-- true
#eval (Transcendentals.Certified.log10 Format.decimal64 (-1)).isSome
-- false

example (f : Format) (x y : Datum) (h : Transcendentals.Certified.sin f x = some y) :
    Transcendentals.toReal y =
      Transcendentals.roundAt f (Real.sin (Transcendentals.toReal x)) :=
  Transcendentals.Certified.toReal_of_apply_eq_some (function := .sin) h
```

If the call returns `some y`, the real value of `y` is the nearest-even rounding of the exact result ([[FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.Certified.toReal_of_apply_eq_some]]). A valid input can still return `none`. For example, the decimal sine skips argument reduction when $|x| > 2^{64}$. Within that range it can also return `none` if the two ends of the enclosure round to different datums. These calls return nearest-even results without exception flags. For a result every time, in any of the five rounding directions and with its flags, use the functions of `Transcendentals.CorrectlyRounded` from [the decimal chapter](#/chapter/decimal-arithmetic/powers-and-roots). In a comparison with high-precision mpmath on 1,680 decimal inputs, 1,676 calls returned a value and every one matched. The other 4 returned `none`. [Decimal function comparisons](https://github.com/lean-dojo/FloatLib/blob/main/tests/EXTERNAL.md#ieee-754-2019-additions)
