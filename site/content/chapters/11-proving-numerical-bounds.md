---
number: "11"
slug: proving-numerical-bounds
title: "Intervals and roundoff bounds"
summary: "Interval enclosures for real expressions and forward and backward error bounds for floating-point programs."
phases: [status-and-directed, planner-and-configured, ieee-formats, binary-arithmetic]
---

Over $[0,1]$, the real expression $x(1-x)$ is at most $1/4$. A binary32 program that evaluates the same formula rounds both the subtraction and the multiplication. How can we account for those steps in a proof?

In this chapter, we first use `interval` to bound a real expression on an entire input interval. We then use `roundoff` to relate a floating-point program to its real counterpart. Along the way we work through two bounds for special functions, an enclosure for the digamma function and a binary32 error bound for the error function.

## An interval proof of an inequality

We begin with the looser bound $x(1-x)\le 1/3$. All we have to give `interval` is the expression and a hypothesis on $x$. In Lean, `Set.Icc 0 1` denotes the closed interval $[0,1]$.

```lean
example (x : ℝ) (hx : x ∈ Set.Icc 0 1) : x * (1 - x) ≤ 1 / 3 := by
  interval (depth := 4)
```

This proof applies to every real $x$ satisfying `hx`; the value of $x$ need not be known when
Lean checks it. An *enclosure* is an interval containing the expression's value at every point
of the input intervals. The tactic computes an enclosure for $x(1-x)$ and, if necessary,
subdivides the input interval until the bound holds on every part. Its soundness theorem turns
the successful check into a proof of the goal. The same procedure supports division and
elementary functions:

```lean
example (x : ℝ) (hx : x ∈ Set.Icc 0 1) : Real.exp x * Real.cos x < 3 := by
  interval (degree := 12)

example (x y : ℝ) (hx : x ∈ Set.Icc (-1) 1) (hy : y ∈ Set.Icc 2 3) :
    |x| ^ 3 / y ≤ 1 / 2 := by
  interval
```

For a floating-point implementation, [`roundoff`](#/chapter/proving-numerical-bounds/roundoff-error-in-a-floating-point-program) applies the [rounding and reduction bounds](#/chapter/the-mathematics-of-rounding) of each operation. We can use `interval` on the resulting real inequalities.

## Subdivision of the input interval

Why does subdivision help? If we use just one interval for the whole calculation, both $x$ and $1-x$ lie in
$[0,1]$, and multiplying the two ranges gives $[0,1]$, whose upper endpoint is far too big for our
claim. The two factors reach their maxima at opposite endpoints. Multiplying their interval bounds independently loses that dependence. Interval arithmetic
is known for losing that dependency [@moore1966] [@rump2010].

Smaller pieces tell us more. On $[0,1/2]$, for example, the factors lie in $[0,1/2]$ and $[1/2,1]$,
so their product is at most $1/2$. With exact rational endpoints, a uniform partition, where every
piece is cut at its midpoint, gives these largest upper endpoints:

| Midpoint splits along each branch | Number of input intervals | Upper bound for $x(1-x)$ |
| --- | --- | --- |
| 0 | 1 | $1$ |
| 1 | 2 | $1/2$ |
| 2 | 4 | $3/8$ |
| 3 | 8 | $5/16$ |

Since $5/16<1/3$, three rounds of splitting are enough. The tactic only splits where it has to,
though. It accepts an interval as soon as its bound proves the goal. Otherwise it cuts the widest
input coordinate, the variable whose interval is widest, in half, and both halves, which share their
midpoint, have to pass.

## Tightening an enclosure

Cutting the input into pieces is called *subdivision*, and it isn't the only way to get a tighter
enclosure. `interval` has three knobs, and our first two examples set `depth` and `degree` below the
defaults shown next. Writing `interval` with no options is the same as writing:

```lean
example (x : ℝ) (hx : x ∈ Set.Icc 1 2) : Real.log x + Real.sqrt x < 5 / 2 := by
  interval (precision := 64) (degree := 16) (depth := 8)
```

- `precision` is the number of **fractional bits** in the endpoint grid. With precision $p$, an
  integer $z$ of any size represents $z\,2^{-p}$. The grid has fixed absolute spacing $2^{-p}$
  and no bound on the integer part. This parameter differs from a floating-point significand
  width. Lower endpoints round down and upper endpoints round up.
- `degree` controls the rational Taylor approximations for elementary functions. These are
  polynomials that stand in for `exp` and its relatives, and their remainder bounds go into the
  enclosure.
- `depth` caps the midpoint splits along any branch, and zero means no splits.

`precision` has no fixed ceiling, but more grid bits can't make up for a large Taylor remainder or a
wide input box, and that's when to raise `degree` or `depth`. Precision and subdivision fight
different sources of width. More precision wouldn't rescue the first row of the table above, whose
endpoints are already exact, and no partition brings back digits that a coarse endpoint grid threw
away.

For algebraic goals, the ones without elementary functions, the tactic first tries exact rational
endpoints without subdivision. That keeps intact a bound the expression reaches, even a non-dyadic
one, with no power of two as its denominator. Here the bound is exactly one third, which no binary
grid can hold:

```lean
example (x : ℝ) (hx : x ∈ Set.Icc 0 (1 / 3 : ℝ)) : x ≤ 1 / 3 := by
  interval
```

Every successful goal needs a certificate checked by the kernel, the small core of Lean that checks
every proof. Each attempt gets its own `maxHeartbeats := 20000`, in thousands of heartbeats, even
when the surrounding declaration sets `maxHeartbeats` to zero. `interval (maxHeartbeats := 40000)`
asks for more, and every failure restores the original goal.

## Supported expressions

Expressions can use:

- the four arithmetic operations, negation, absolute value, minimum, maximum and multiply-add,
- natural powers whose exponent reduces to a numeral,
- `exp`, `log`, `sqrt`, `sin`, `cos`, `tan`, `arcsin`, `arccos`, `arctan`, `sinh`, `cosh`, `tanh`,
  `arsinh`, `arcosh` and `artanh`,
- real powers `x ^ (y : ℝ)` and `Real.logb b x`, variable exponents and bases included.

Bounds come from hypotheses: weak or strict inequalities, equalities, conjunctions and `Set.Icc`
membership. Strict ones are widened to closed intervals, and when several bounds land on one term,
the strongest wins. Unknown real subexpressions are fine too, as long as something bounds them. Here
`interval` treats `f x` as one more bounded input and never unfolds `f` to look inside it:

```lean
example (f : ℝ → ℝ) (x : ℝ) (hx : f x ∈ Set.Icc 0 1) : 2 * f x ≤ 2 := by
  interval
```

## Domains of interval operations

The domain of each operation determines which input intervals it accepts. In the interval backend (the code that computes the
endpoints), division and reciprocal need a denominator interval that excludes zero, logarithm a
positive lower endpoint, square root a nonnegative one, and inverse sine and cosine an input inside
$[-1,1]$, endpoints included. Tangent needs a cosine enclosure that excludes zero. Subdivision or a
higher degree can pull a coarse one away from zero, but nothing certifies a bound across an actual
pole, a point where the function blows up, and for the same reason $x\in[-1,1]$ isn't enough to
enclose $1/x$.

Real powers need a strictly positive base interval, though negative and zero exponents are fine.
`Real.logb b x` needs positive base and argument intervals and an enclosure of `log b` that excludes
zero. So a base interval reaching one is rejected, while bases below one are accepted and a base
near one may need a higher degree. Inverse hyperbolic cosine needs inputs of at least one, and
inverse hyperbolic tangent an interval strictly inside $(-1,1)$:

```lean
example (x y : ℝ) (hx : x ∈ Set.Icc 1 2) (hy : y ∈ Set.Icc (-2) 2) :
    x ^ y < 5 := by
  interval (depth := 0)

example (x : ℝ) (hx : x ∈ Set.Icc 1 100) : Real.logb 10 x < 21 / 10 := by
  interval (degree := 24) (depth := 0)

example (x : ℝ) (hx : x ∈ Set.Icc (-1 / 2) (1 / 2)) : |Real.artanh x| < 3 / 5 := by
  interval (depth := 0)
```

## Nonmonotone functions

Functions that aren't monotone, rising in some places and falling in others, need a little care.
Hyperbolic cosine has its minimum at zero, where endpoint values would miss it, so we take the range
of the absolute value first:

```lean
example (x : ℝ) (hx : x ∈ Set.Icc (-1) 1) : 1 ≤ Real.cosh x := by
  interval (depth := 0)
```

For example, on $[-1/2,1/2]$ the largest $|\arcsin x|$ is
$\pi/6\approx0.524$, so a bound of two thirds goes through:

```lean
example (x : ℝ) (hx : x ∈ Set.Icc (-1 / 2) (1 / 2)) :
    |Real.arcsin x| < 2 / 3 := by
  interval
```

## Extending interval evaluation

To extend interval evaluation to a new constant or function, we supply a proved enclosure.
For a constant, that takes rational lower and upper bounds and a proof that the constant lies
between them. They go together in a `ConstantBounds` definition, and we register it with the
`@[interval_extension]` attribute, a tag written above the definition. Let's look at fixed bounds
for a named square root of two:

```lean
open FloatLib.Numerics.Interval

noncomputable def sqrtTwo : ℝ := Real.sqrt 2

@[interval_extension]
def sqrtTwoBounds : ConstantBounds sqrtTwo where
  bounds _ := ⟨1.4, 1.5⟩
  valid _ := by
    have hsquare := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hnonneg := Real.sqrt_nonneg (2 : ℝ)
    norm_num [sqrtTwo]
    constructor <;> nlinarith

example : sqrtTwo < (1.6 : ℝ) := by interval
example : Real.logb 2 sqrtTwo < (1 : ℝ) := by interval
```

`bounds` returns the two endpoints and `valid` proves `lower ≤ constant` and `constant ≤ upper`.
Both take the requested precision as `_`. Fixed bounds ignore it, and a provider, whoever registers
the bounds, can use it for narrower ones. A fixed rational enclosure also works for Catalan's constant once we prove it. To obtain tighter
bounds as precision increases, supply an executable approximation with a proved error bound. Importing the provider's module brings its registration along, and
executable certificate definitions exported from a Lean module need `@[expose]`. A later applicable
registration replaces an earlier one.

Functions go through the more general `Extension` interface, and we register a theorem `E.Sound f`
with the same attribute. `Extension.unary` and `Extension.binary` adapt a procedure you already
have, with `unary_sound` and `binary_sound` lifting containment proofs that cover every real member
of the input intervals. Other arities (numbers of arguments) need an `Extension` record and your own
proof of `Extension.Sound`, and parameters of other types can be fixed in named wrappers.

Registered constants and functions work in a goal that is one inequality, on the box as a whole and
on its subdivisions. The search behind the other goals, a conjunction, a membership, a negation, a
disequality or a call with `(boxes := n)`, runs as compiled code and knows only the functions that
FloatLib registers itself, so on a constraint with one of ours `interval` stops with a message that
says so. There we prove each inequality by itself and combine them, or give the bounds of the new
term to `interval` as hypotheses about a variable.

## Bounds for special and transcendental functions

Suppose a calculation uses the digamma function $\psi$, the logarithmic derivative of the gamma function. At a rational argument $x$ away from its poles, FloatLib computes rational endpoints satisfying

$$
L_n\leq\psi(x)\leq U_n,\qquad U_n-L_n\leq 10\,2^{-n}.
$$

This gives a way to choose the precision before evaluating the function. For an approximation within $10^{-3}$, take $n=13$ and use the midpoint. Its error is at most $5/8192$. For a concrete value, we can round the computed endpoints outward to hundredths. At $x=1$ and $n=8$ they give $-0.58\leq\psi(1)\leq-0.57$. The midpoint theorem applies at any precision, including for negative noninteger arguments.

```lean standalone
import FloatLib.Numerics.Enclosure.Special.Digamma

open FloatLib.Numerics

#eval let i := Enclosure.digamma 1 8
      (⌊100 * i.lo⌋, ⌈100 * i.hi⌉)
-- (-58, -57)

example (x : ℚ) (hx : ∀ m : ℕ, x ≠ -(m : ℚ)) (n : ℕ) :
    let i := Enclosure.digamma x n
    |((i.lo : ℝ) + i.hi) / 2 - digamma x| ≤ 5 / 2 ^ n := by
  obtain ⟨⟨hlo, hhi⟩, hw⟩ := Enclosure.digamma_spec hx n
  rw [show (10 : ℝ) / 2 ^ n = 2 * (5 / 2 ^ n) by ring] at hw
  dsimp only
  rw [abs_le]
  constructor <;> linarith
```

Related width theorems give $11\,2^{-n}$ for $\log|\Gamma(x)|$ off its poles and $9\,2^{-n}$ for the Hurwitz zeta function $\zeta(s,q)$ at $s>1$, $q>0$. For the generalized hypergeometric series ${}_pF_q$, FloatLib proves convergence of rational enclosures when $p\leq q$, the lower parameters avoid the nonpositive integers, and the series has the prescribed term ratios. The Bessel functions below use the case ${}_0F_1$. [Log gamma](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Numerics/Enclosure/Special/Gamma.lean) · [Hurwitz zeta](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Numerics/Enclosure/Special/Zeta.lean) · [Hypergeometric series](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Numerics/Enclosure/Special/Hypergeometric.lean)

### Error in a stored result

Returning a floating-point word introduces another error. Let $v$ be the mathematical function evaluated at the exact values of the stored operands and $y$ the decoded output. The binary model provides a `*_finite_rounding` theorem for each function in the table. Under its format, domain and range hypotheses, the result is finite and

$$
|y-v|\leq u_m|v|+2\eta_m,
$$

where $u_m$ and $\eta_m$ are the unit roundoff and underflow allowance for rounding direction $m$. The additive term matters near zero. For functions such as log gamma, the theorem also requires headroom below the largest finite value. For the error function, the bound $|\operatorname{erf}(x)|<1$ already supplies the necessary range control.

| Family | Binary model functions | Domain of the finite-input bounds |
| --- | --- | --- |
| Gaussian error and tails | `erf`, `erfc`, `erfcx`, `erfInv` | All finite real arguments for the first three. The inverse requires $-1<x<1$. The scaled tail is $e^{x^2}\operatorname{erfc}(x)$. |
| Normal distribution | `ndtr`, `ndtri` | The cumulative distribution accepts any finite $x$. Its inverse requires $0<p<1$. |
| Gamma and its logarithmic derivatives | `lgamma`, `digamma`, `polygamma` | Exclude zero and the negative integers. Polygamma order is a natural number, with order zero equal to digamma. |
| Regularized incomplete gamma and its derivatives | `igamma`, `igammac`, `igammaGradA`, `randomGammaGrad` | $a>0$, $x\geq0$. The first two give the lower and upper tails. The last two give the shape derivative of the lower tail and the corresponding gamma-sample derivative. |
| Regularized incomplete beta | `betainc` | $a,b>0$, $0\leq x\leq1$. At whole-number $a$ and $b$ the value is a polynomial in $x$; while $x^{a+b-1}$ has at most $2^{16}$ bits, its exact rational value is rounded once, with a certificate. $I_{1/2}(a,a)=1/2$ at every $a>0$, by the reflection $I_x(a,b)+I_{1-x}(b,a)=1$, and it is rounded once with a certificate too. |
| Hurwitz zeta | `zeta` | $s>1$, $q>0$. At $q=1$ this is the Riemann zeta function on this domain. |
| Bessel functions | `besselJ`, `besselI`, `besselIe` | Natural order and finite $x$. The scaled function is $e^{-\lvert x\rvert}I_n(x)$. |
| Logarithm of a sum of exponentials | `logAddExp` | Finite $x,y$. The enclosure uses $\max(x,y)+\log(1+e^{-\lvert x-y\rvert})$. |

For example, we can specialize the nearest-even theorem to a binary32 word. The input may be any finite word, so the proof also covers subnormal arguments and both zeros.

```lean standalone
import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Erf

open FloatLib.Numerics
open FloatLib.Floats.Formats.BinaryInterchange

example (x : Model FloatFormat.binary32) (hx : Model.isFinite x = true) :
    |Model.toReal (Model.erf x) - erf (Model.toReal x)| ≤
      Model.unitRoundoffAt FloatFormat.binary32 * |erf (Model.toReal x)| +
        2 * Model.underflowErrorAt FloatFormat.binary32 :=
  Model.abs_toReal_erf_sub_le x (by decide) hx
```

When an enclosure decides the output word, the function can also return a rounding certificate. Its `*_roundsTo` theorem identifies the word selected by the rounding mode under the stated hypotheses. An enclosure that straddles a midpoint can still give the error bound above. The [theorem index](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/THEOREMS.md#functions-known-by-convergent-enclosures) gives the certificate and range conditions for each function.

### Elementary functions

A proof of *correct rounding* gives a more direct route to an error bound. If a finite nearest-even result is the rounding of $v$ and does not overflow, its absolute error is at most half a local ulp; a format in which every encoding is finite delivers its largest finite value, with the sign of $v$, for an overflow, and that error has no such bound. A finite result rounded up is at least $v$ and one rounded down is at most $v$, again without overflow: in every direction a fully finite format delivers its largest finite value for a positive overflow and the negative of that value for a negative one. The table lists rounding theorems in the binary descriptor model. Their domain conditions differ. For example, the unary theorem identifies the rounded value for finite inputs in the domain with nonzero real result, including overflow; when the real result is zero, a separate theorem proves that the word represents a zero.

| Family | Functions |
| --- | --- |
| Exponential and logarithmic | `exp`, `exp2`, `exp10`, `expm1`, `exp2m1`, `exp10m1`, `log`, `log2`, `log10`, `logp1`, `log2p1`, `log10p1` |
| Circular and inverse circular | `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2`, and their `Pi` variants with angles in half-turns |
| Hyperbolic and inverse hyperbolic | `sinh`, `cosh`, `tanh`, `asinh`, `acosh`, `atanh` |
| Powers, roots and norms | `pow`, `powr`, `pown`, `compound`, `sqrt`, `rSqrt`, `cbrt`, `rootn`, `hypot` |

The real sigmoid, weighted exponential (`expMul`) and exponential remainder (`expm1x`) also have rounding theorems. Chapter 10 distinguishes these correctly rounded interfaces from the approximation kernels. [Elementary functions](#/chapter/elementary-functions/total-correctly-rounded-functions) · [IEEE operation index](#/chapter/ieee-binary-formats/ieee-754-2019-operation-coverage) · [Exponential remainder](#/chapter/proving-numerical-bounds/evaluating-the-exponential-remainder)

For complex elementary functions the rounding statement concerns each component. The complex power theorem requires a successful certificate for a finite nonzero base and finite exponent. [Complex arithmetic](#/chapter/ieee-binary-formats/complex-arithmetic)

## Finite sums and matrices

We can also state a goal about a whole vector or matrix. Concrete finite sums, dot products and matrix
entries, whose sizes are known numbers, expand into the same scalar operations. A pointwise
hypothesis, one statement about all the entries at once, bounds every entry the expression uses.
That's enough for a sum of four squares and a bound on a matrix-vector product:

```lean
open scoped BigOperators

example (x : Fin 4 → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-1) 1) :
    ∑ i, (x i) ^ 2 ≤ 4 := by
  interval (depth := 0)

example (A : Matrix (Fin 2) (Fin 3) ℝ) (x : Fin 3 → ℝ)
    (hA : ∀ i j, A i j ∈ Set.Icc (-1) 1) (hx : ∀ i, x i ∈ Set.Icc (-1) 1) :
    ‖A.mulVec x‖ ≤ 3 := by
  interval (depth := 0)
```

In the second example the norm, the size of the output vector, is its largest absolute entry, and
each entry sums three products bounded by one. The tactic also expands `WithLp`'s $\ell^1$ norm and,
for matrices, the elementwise maximum and the maximum row sum, whichever norm instance the goal
selects. Dimensions have to reduce to concrete numbers (symbolic ones need a general sum or norm
lemma first), and sums over a finite range or a listed set can use guarded hypotheses such as
`∀ i ∈ Finset.range 4, x i ∈ Set.Icc 0 1`.

## Infeasible constraints

Often the statement isn't one inequality. A region of attraction, a safety argument or one case of a larger proof says that a set of constraints is empty: no point satisfies all of them. `interval` proves that too. We can state the goal as `False` with the constraints as hypotheses, a negated existential, or an implication to `False` under binders, and the constraints can be any combination by `∧`, `∨`, `¬` and `→` of `≤`, `<`, `=` and `≠` between the expressions of the sections above. Let's start with a disc and a half-plane that don't meet:

```lean
example (x y : ℝ) (hx : -2 ≤ x) (hx' : x ≤ 2) (hy : -2 ≤ y) (hy' : y ≤ 2)
    (h1 : x ^ 2 + y ^ 2 ≤ 1) (h2 : x + y ≥ 3 / 2) : False := by
  interval

example : ¬ ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ x * (1 - x) > 13 / 50 := by
  interval

example (x : ℝ) (h : (0 ≤ x ∧ x ≤ 1) ∨ (2 ≤ x ∧ x ≤ 3)) (hx : -1 ≤ x) (hx' : x ≤ 4)
    (h' : (x - 3 / 2) ^ 2 < 1 / 5) : False := by
  interval
```

Any other goal that isn't one inequality is proved by refuting its negation, so a conjunction, a membership, an equality or an inclusion of sets works as well:

```lean
example (x : ℝ) (hx : x ∈ Set.Icc (1 : ℝ) 2) : x ^ 2 ∈ Set.Icc (1 : ℝ) 4 := by
  interval

example : {x : ℝ | 0 ≤ x ∧ x ≤ 1} ⊆ {x : ℝ | x ^ 2 ≤ 1} := by
  interval
```

The coordinates can be plain variables, the entries of a vector `Fin n → ℝ`, the fields of a structure, or any real terms that hypotheses bound. A hypothesis `∀ i, P (x i)` over the indices of such a vector is read for each entry. Membership in a named set is unfolded, and so is a definition whose value has no bound of its own.

### Working with a system of constraints

It plays a game of elimination on boxes. It reads a box from the bounds among the constraints and then searches, with compiled code, for a tree of smaller boxes. On each box every comparison has one of three values: it fails at every point, it holds at every point, or the enclosure can't tell. A box where one comparison of a conjunction fails, or every case of a disjunction, is done. A box that is undecided is cut in half, and the search goes on in both halves. What comes out is a certificate, a [[FloatLib.Numerics.Interval.Refutation]]: the tree of cuts, and for each leaf the comparison that fails there.

Then the kernel checks the certificate in one evaluation of [[FloatLib.Numerics.Interval.Constraint.refutes]], which evaluates only the comparison that each leaf names, and [[FloatLib.Numerics.Interval.Constraint.refutes_sound]] turns the answer into the proof. Nothing from the search is trusted, so the search is free to guess.

### Constraints with zero margin

What if the expression vanishes at an excluded point, but the allowed points come arbitrarily close? A closed box containing that point cannot give a strict sign there, however often we cut it. The standard case is an equilibrium: a Lyapunov function whose derivative along the flow is negative everywhere except at the origin, where it is zero. Here is the claim that it is never nonnegative away from the origin:

```lean
example (x y : ℝ) (hx : -1 ≤ x) (hx' : x ≤ 1) (hy : -1 ≤ y) (hy' : y ≤ 1)
    (h0 : x ^ 2 + y ^ 2 > 0)
    (h : 2 * x * (-x + y / 2 - x * y ^ 2 / 10) + 2 * y * (-x / 2 - y) ≥ 0) : False := by
  interval
```

When the search stops at a small box, `interval` writes each undecided comparison $a \le b$ as a quadratic form around a rational point $c$ near that box,

$$a - b = \sum_k M_{kk}(x)\,d_k^2 + 2\sum_{k<l} M_{kl}(x)\,d_k d_l,\qquad d_k = x_k - c_k,$$

where the entries of the matrix $M(x)$ are whatever is left of each term: numbers, other variables, function values. `ring` proves the identity. If $M(x)$ is positive definite for every $x$ in a box around $c$, the form is positive there except at $c$, so $a \le b$ leaves only the point $c$, and the other constraints are checked at that point. The kernel checks definiteness with intervals, in any dimension, by eliminating one coordinate at a time ([[FloatLib.Numerics.Interval.Form.definiteOn]], with [[FloatLib.Numerics.Interval.Form.vanishes_of_definiteOn]] as the theorem behind it). In the example the matrix has the entries $2 + y^2/5$, $0$ and $2$.

Which point is $c$? Where a comparison holds with equality, the search gets close to the point but never reaches it, so the box where it stops is near the point, not at it. So the tactic takes boxes around the stop that are twice, four times, eight times as wide, and so on up to the box the search started from, and tries each of them, the largest first, with the form around its simplest rational point, the one with the least denominator. The first box on which the matrix is definite wins. Boxes next to each other often have the same simplest point, and then its form is tried on each of them in turn, because the intervals lose less on a smaller box. Take $x^3 - 3x \ge -2$ on $[0, 2]$. The two sides meet at $x = 1$, where $x^3 - 3x + 2 = (x - 1)^2 (x + 2)$, and the simplest point of $[0, 2]$ is $0$. But a box around the stop that reaches $1$ and not $0$ has $1$ as its simplest point, and around $1$ the matrix is $x + 2$, positive on the whole box.

The same idea decides a strict comparison whose form is only semidefinite, a sum of nonnegative terms that a comparison bounds by zero, two comparisons that touch at a point when one combination $a - b + \mu\,(c - d)$ with a rational $\mu > 0$ is definite, a quotient whose comparison holds with equality at a point, and values of the sine, the cosine, the hyperbolic tangent and the arctangent that vanish at the point. When a level is given with $\pi$, as for a disc of radius $\pi/4$ against a half-plane, the multiplier is a rational times $\pi$: the tactic then multiplies the comparisons by $\pi$ and takes $\pi$ for one more coordinate, so the matrix is rational again. It doesn't decide two sets that touch when the multiplier is irrational in another way, as for the unit disc and the half-plane $x + y > \sqrt 2$, a comparison that holds with equality at an irrational point, as $x^4 - 4x^2 + 4 \ge 0$, which is $(x^2 - 2)^2 \ge 0$ multiplied out, does at $\sqrt 2$, a zero margin that needs three or more constraints at once unless products of pairs decide it, or one where an exponential, a logarithm or a square root vanishes with the form.

An inequality goal still goes to the boxes of the first section. When they don't prove it, the tactic tries the constraint that the inequality fails, which is how $x(1-x) \le 1/4$ on $[0,1]$ is proved: the bound is attained at $x = 1/2$, and the form $(x - 1/2)^2$ decides it. The cubic above goes the same way.

```lean
example (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x * (1 - x) ≤ 1 / 4 := by
  interval

example (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 2) : -2 ≤ x ^ 3 - 3 * x := by
  interval
```

### Constraints without a bounding box

A variable needs bounds, and when the hypotheses don't state them the tactic derives them, with proof. An ellipsoid bounds its variables:

```lean
example (x y : ℝ) (h : 3 / 2 * x ^ 2 - x * y + y ^ 2 ≤ 3 / 20)
    (h' : x < -6 / 5 ∨ x > 6 / 5 ∨ y < -6 / 5 ∨ y > 6 / 5 ∨ x ^ 2 + y ^ 2 > 36 / 25) : False := by
  interval
```

Bounds also come from `|t| ≤ r`, `max` and `min`, from comparisons that are affine in the variable, and from a comparison with an expression in bounded variables, such as $y \le e^x$. A variable with a bound on one side only still has a range, one with an infinite end, and the enclosures work on such ranges: $e^{-x}$ is in $[0, 1]$ for every $x \ge 0$. When the constraints fail on the whole range, the goal is closed. When they fail on a tail, the variable gets the bound that it lacked. Below, the left side is under $2$ for every $x \ge 2$, so the tactic proves $x < 2$ and goes on with the box $[0, 2]$:

```lean
example (x : ℝ) (hx : 0 ≤ x) :
    -(173 / 250) * Real.exp (-(13 / 10) * x) + 319 / 100 - x - Real.exp (-(11 / 10) * x) < 2 := by
  interval
```

The search never cuts a range with an infinite end, so a comparison whose two sides grow together, such as $x e^{-x} \le 1$, isn't decided this way, and a variable that still has no bounds is an error that names it. What is left for a set that is unbounded in a variable is arithmetic on the comparisons, through `linarith`, products of the linear comparisons and `nlinarith`, which is enough for polynomial comparisons such as this one:

```lean
example {x y : ℝ} (hx : x ≤ -2) (hy : 3 ≤ y) : 16 ≤ x ^ 4 ∧ x ^ 3 ≤ -8 ∧ 6 ≤ -x * y := by
  interval
```

### Equality at an endpoint

When the two sides of an inequality agree at an endpoint, bounds on their ranges need not separate them there: $1 + x \le e^x$ holds with equality at $0$, and so does every bound that was made to be sharp there. What decides such a comparison is a derivative. The difference of the two sides is zero at the end, and if its derivative is nonnegative beyond, the difference is nonnegative too. So when everything above has failed and the goal is one comparison in one variable, with bounds that have no variables, the tactic differentiates the difference by the rules for the elementary functions, proves its sign at the end of the range, and hands the sign of the derivative to itself as a new goal. That goal may need the next derivative in the same way, up to five in a row, and the goals of one call together have one and a half times the heartbeats of `maxHeartbeats`, so a larger `(maxHeartbeats := 80000)` lets a long chain end.

```lean
example (x : ℝ) (hx : 0 ≤ x) : (x + 4) ^ 4 / 256 ≤ Real.exp x := by
  interval

example (x : ℝ) (hx : 0 ≤ x) : 2 * x / (2 + x) ≤ Real.log (1 + x) := by
  interval
```

The first takes three derivatives: the difference and its first derivative are zero at $0$, the second is $1/4$ there, and the third, $e^x - 3(x+4)/32$, is positive for every $x \ge 0$ by the tangent of the exponential. In the second the derivative is a quotient of polynomials, and the arithmetic steps prove its sign. A derivative may keep its sign only near the end. So the tactic evaluates it at four points of the range first, and where the sign turns it cuts the range before that point: the derivative decides the part at the end, and boxes the rest, where the two sides are apart.

```lean
example (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 4) : x * Real.cos x ≤ Real.sin x := by
  interval
```

Here the derivative of the difference is $x \sin x$, which is negative beyond $\pi$. The tactic cuts the range at $2$.

Both ends of a range are tried, the lower one first, and a bound $|a| \le b$ is taken as the two comparisons of $a$ and of $-a$ with $b$. This doesn't prove a comparison in two variables, or one whose sides meet inside the range, as $\log x \le x/e$ does at $x = e$. The theorems are [[FloatLib.Numerics.Interval.le_of_deriv_nonneg]] and [[FloatLib.Numerics.Interval.lt_of_deriv_pos]], with [[FloatLib.Numerics.Interval.le_of_deriv_nonpos]] and [[FloatLib.Numerics.Interval.lt_of_deriv_neg]] from an upper end.

### Existential goals

The negation of $\exists x,\ P(x)$ says something about every $x$, and that isn't a set of constraints. So for such a goal the tactic looks for a witness. It tries the real variables in sight, also shifted by one, and then rational values, the simplest first: zero, the powers of two from $2^{-20}$ to $2^{20}$ with both signs, and the numbers that the statement itself names, each with its two neighbours at distance one and the mean of each two. So $5 < x \land x < 7$ finds $6$. It proves $P$ at the first value where its enclosures find it true. There's one limit. At a value above $2^{10}$ in size, a statement that takes the exponential of a number that large is passed over, because that enclosure is long.

```lean
example : ∃ x : ℝ, Real.cosh x > 2000000 := by
  interval

example : ∃ x y : ℝ, y + Real.log x < Real.log y := by
  interval
```

The first witness is $16$, and the second is the pair $(1/4, 1)$. A statement whose witnesses all lie outside the list, such as $\tan x > 651800$, isn't proved this way. With two or more variables the search goes through the tuples of these values, and it stops after 10,000 values, or earlier when less than an eighth of the declaration's heartbeats is left. The error then says how many values were tried. We can supply a witness and let `interval` prove the rest.

### Hints for the solver

Every hint is checked by the kernel like the rest, so a wrong one never proves a false statement. A cut or a ball that does not help costs time and can also prevent a proof: a `cut` sends an inequality straight to the constraint search, without the first route above, and with a `ball`, a `form` or a `box` the step by the sign of a derivative is not tried. A `form` that is not the matrix of the goal or a `box` that does not follow from the constraints is an error, also for a goal that `interval` proves without the hint. `(cut := [(x, 0), (y, 1 / 2)])` cuts the box at these points first. `(ball := [(x, 0, 1 / 4)])` names a box around a point, which is decided by the forms around its center, and `(form := …)` states the upper triangle of the matrix explicitly. `(box := [(x, -2, 2)])` states bounds that follow from the constraints, and `(facts := [sq_nonneg (x - y)])` gives terms to every step that calls `linarith` or `nlinarith`. `(depth := 60)` and `(boxes := 100000)` raise the limits of the search, which are 40 cuts along a branch and 20000 boxes, and `(maxHeartbeats := 400000)` the limit of the kernel check, which is 20000 and 200 more for each box of the certificate.

```lean
example (x y : ℝ) (hx : -1 ≤ x) (hx' : x ≤ 1) (hy : -1 ≤ y) (hy' : y ≤ 1)
    (h0 : x ^ 2 + y ^ 2 > 0) (h : x ^ 2 * Real.exp (2 * y) + y ^ 2 ≤ 0) : False := by
  interval (ball := [(x, 0, 1 / 2), (y, 0, 1 / 2)]) (form := [[Real.exp (2 * y), 0], [1]])

example (x y : ℝ) (h : x ^ 2 + y ^ 2 + Real.cos x ≤ 2) (h' : x * y > 4) : False := by
  interval (box := [(x, -2, 2), (y, -2, 2)]) (facts := [sq_nonneg x, sq_nonneg y])
```

When the tactic fails, the message names the box where the search stopped, the constraints that are undecided there with the enclosures that fail to exclude them, and the limit that stopped it. We get the same report when the declaration is about to run out of heartbeats: the tactic stops while there is still time to say where it stands. If every constraint holds on a whole box, it says so and prints that box with exact endpoints. It calls the goal false only when it read every hypothesis in full (it doesn't read one hidden as an implementation detail, so such a hypothesis rules the verdict out), read no value of a function as a variable of its own, and finds a `Nonempty` instance, without the local instances, for the type of every variable that isn't a proof, hidden ones included. Each atom must be a real variable that is no local definition and that no other such variable's type mentions, or a closed term such as $\pi$ whose enclosure needs no hypothesis and lies wholly in the box. The declaration being defined, which the context holds for recursive calls, isn't a hypothesis. Otherwise the message says that the constraints as read have a common point and why that need not be a counterexample, for instance when a cast `(n : ℝ)` of a natural number or a value such as `Real.Gamma 1` is read as a real of its own, and it lists the hypotheses that weren't read as constraints. A message shows at most eight coordinates of a box, four unread hypotheses, six undecided comparisons and three undecided quadratic forms. The other boxes and enclosures in a message are rounded outward to six significant digits, lower ends down and upper ends up, so the printed interval contains the computed one. A failed call leaves the goal as it was, and `set_option trace.interval.constraints true` lists the steps it took.

### Counting discharged goals

On November 16, 2026, using Lean 4.35.0, `interval` closed 46 of 52 FloatLib tests and 60 of 61 external goals. Each goal had its own file and one tactic call.

| Corpus | Goals | `interval` | Mathlib `dyadic_interval` |
| --- | ---: | ---: | ---: |
| FloatLib tests of `interval` | 52 | 46 | 1 |
| Mathlib tests of `dyadic_interval` | 56 | 55 | 56 |
| IEANTN floors | 5 | 5 | 0 |
| all | 113 | 106 | 57 |

A count for a corpus says what an engine did on that corpus, not what it does on all goals. The one external goal `interval` missed had a hypothesis in a different interval type. Six FloatLib tests needed definitions from their test module, so neither tactic closed those six as single files. The median time for `interval` to close a goal was 3.4 seconds, imports included.

## Roundoff error in a floating-point program

In a binary32 program, each arithmetic operation introduces a possible rounding, so
its result drifts from the real expression it was written from, and `roundoff` proves by how much.
It reads the computation as written on configured values, FloatLib's executable float types,
`Binary32` among them. For each operation it takes the rounding theorem of the capability behind it,
the implementation FloatLib picked for that operation. For `+` that theorem is
`ExecFloat.Binary.add_rounding`.

The tactic combines these local errors into a bound against a *reference*: the corresponding
computation in exact real arithmetic on the decoded inputs, with the exceptions described below.
Each operation contributes a local rounding error and propagates errors from its operands.
The composition theorems bound the resulting error of the complete expression.

The bound compares the computed value with the reference. It's absolute, $|x-x_0|\le\beta$, or
mixed, where `MixedError x x₀ r a` means $|x-x_0|\le r|x_0|+a$, a relative part plus an absolute
part. Finiteness (no infinity or NaN), exact decoded values and signs are proved the same way. The
tactic needs its own import, `FloatLib.Tactic.Roundoff`, as in
this example from the library's tests:

```lean standalone
import FloatLib
import FloatLib.Tactic.Roundoff

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

variable {format : FloatFormat} {plan : Configured.StoragePlan format} {code : Type}
  [ExecFloat.ModelCodec plan (Model format) code]
  [ExecFloat.Backend.PolicyFor (Configured.Family format code plan)]

local notation "Value" => ExecFloat (Configured.Family format code plan)

/-- A finite fused multiply-add of the descriptor model rounds once. -/
theorem fma_error (x y z : Model format) (hformat : format.isIEEE = true)
    (hresult : Model.isFinite (Model.fma x y z) = true) :
    |Model.toReal (Model.fma x y z) - (Model.toReal x * Model.toReal y + Model.toReal z)| ≤
      Model.halfUlpAt format (Model.toReal x * Model.toReal y + Model.toReal z) := by
  roundoff

/-- The dot product of two functions on `Fin n`, from zero. -/
def dot {n : Nat} (x y : Fin n → Value) : Value :=
  Fin.foldl n (fun s j => s + x j * y j) 0

roundoff mixed theorem dot_mixedError :=
  fun {n : Nat} (x y : Fin n → Value) (hformat : format.isIEEE = true) =>
    ExecFloat.Binary.toReal (dot x y)

#check @dot_mixedError
-- @dot_mixedError : ∀ {format : FloatFormat} {plan : Configured.StoragePlan format} {code : Type}
--   [inst : ExecFloat.ModelCodec plan (Model format) code]
--   [inst_1 : ExecFloat.Backend.PolicyFor (Configured.Family format code plan)] {n : ℕ} (x y : Fin n → Value),
--   format.isIEEE = true →
--     have step := fun s j => s + x j * y j;
--     have referenceStep := fun reference value =>
--       reference + ExecFloat.Binary.toReal (x value) * ExecFloat.Binary.toReal (y value);
--     have relativeStep := fun accumulator reference relative absolute value => Model.unitRoundoffAt format;
--     have absoluteStep := fun accumulator reference relative absolute value =>
--       (1 + Model.unitRoundoffAt format) *
--         (relative * |reference| + absolute +
--           (Model.unitRoundoffAt format * |ExecFloat.Binary.toReal (x value) * ExecFloat.Binary.toReal (y value)| +
--             Model.underflowErrorAt format));
--     have relativeError := List.foldRelative step referenceStep relativeStep absoluteStep 0 0 0 0 (List.finRange n);
--     have absoluteError := List.foldAbsolute step referenceStep relativeStep absoluteStep 0 0 0 0 (List.finRange n);
--     have output := dot x y;
--     have reference := List.foldl referenceStep 0 (List.finRange n);
--     List.AllSteps (List.mixedFoldStep step referenceStep relativeStep absoluteStep)
--         (fun state value =>
--           ExecFloat.Binary.isFinite (x value) = true ∧
--             ExecFloat.Binary.isFinite (y value) = true ∧
--               |ExecFloat.Binary.toReal (x value) * ExecFloat.Binary.toReal (y value)| ≤
--                   (Model.posMaxFinite format).toReal ∧
--                 |state.2.1 + ExecFloat.Binary.toReal (x value) * ExecFloat.Binary.toReal (y value)| +
--                     (state.2.2.1 * |state.2.1| + state.2.2.2 +
--                       (Model.unitRoundoffAt format *
--                           |ExecFloat.Binary.toReal (x value) * ExecFloat.Binary.toReal (y value)| +
--                         Model.underflowErrorAt format)) ≤
--                   (Model.posMaxFinite format).toReal)
--         (0, 0, 0, 0) (List.finRange n) →
--       ExecFloat.Binary.isFinite output = true ∧
--         MixedError (ExecFloat.Binary.toReal output) reference relativeError absoluteError

/-- The generated bound in closed form. -/
example := fun {n : Nat} (x y : Fin n → Value) (hformat : format.isIEEE = true) hvalid =>
  List.abs_sub_le_of_sumFold (Model.unitRoundoffAt format) (Model.unitRoundoffAt_pos _).le _ _
    (fun j : Fin n => Model.unitRoundoffAt format *
      |ExecFloat.Binary.toReal (x j) * ExecFloat.Binary.toReal (y j)| +
        Model.underflowErrorAt format)
    (fun _ => add_nonneg (mul_nonneg (Model.unitRoundoffAt_pos _).le (abs_nonneg _))
      (Model.underflowErrorAt_pos _).le) _ _ (dot_mixedError x y hformat hvalid).2

/-- The range conditions follow from bounds on the terms. -/
example {n : Nat} (x y : Fin n → Value) (hformat : format.isIEEE = true) (b : ℝ)
    (hx : ∀ j, ExecFloat.Binary.isFinite (x j) = true)
    (hy : ∀ j, ExecFloat.Binary.isFinite (y j) = true)
    (hb : ∀ j, |ExecFloat.Binary.toReal (x j) * ExecFloat.Binary.toReal (y j)| ≤ b)
    (hgrowth : (1 + Model.unitRoundoffAt format) ^ (n + 1) ≤ 2)
    (hrange : 2 * (n + 1) * (b + Model.underflowErrorAt format) ≤
      Model.toReal (Model.posMaxFinite format)) :
    ExecFloat.Binary.isFinite (dot x y) = true :=
  (dot_mixedError x y hformat ((List.AllSteps.of_forall _ _ _ _ fun _ j => hx j).and
    ((List.AllSteps.of_forall _ _ _ _ fun _ j => hy j).and
      (List.allSteps_sumFold_of_abs_le _ _ b _ (Model.unitRoundoffAt_pos _).le
        (Model.underflowErrorAt_pos _).le _ _ _
        (fun _ => add_nonneg (mul_nonneg (Model.unitRoundoffAt_pos _).le (abs_nonneg _))
          (Model.underflowErrorAt_pos _).le) _ _
        (fun j _ => hb j) (fun _ _ => le_rfl) (by simpa using hgrowth)
        (by simpa using hrange))))).1
```

The first theorem states its own goal, a model fused multiply-add within
[[FloatLib.Floats.Formats.BinaryInterchange.Model.halfUlpAt]] of $xy+z$, which is half an ulp, half
the gap between neighbouring floats at that value. Plain `roundoff` closes it from `hresult` with
the one rounding the operation performs.

With the dot product it gets more interesting, because we write only the value we want bounded, and
the tactic writes the theorem. `roundoff mixed theorem` analyzes the loop over `Fin n` once, for a
symbolic accumulator, a running sum of unknown value, and lifts that step through the traversal with
`List.fold_mixedError`. So nothing is unrolled (written out step by step), and the statement holds
at every length, for every IEEE descriptor (the `FloatFormat` record of a format's widths), storage
plan and codec.

### Reading a generated theorem

The reference in the generated statement, `List.foldl referenceStep 0 (List.finRange n)`, is
the exact dot product of the decoded entries. Each addition gets relative error $u$, the unit
roundoff `Model.unitRoundoffAt format`. Each step then turns the previous relative part $r$ and
absolute part $a$ into the absolute part $(1+u)(r\,|\mathit{ref}|+a+u\,|x_jy_j|+\eta)$, where
$\eta$, `Model.underflowErrorAt format`, is half the spacing of the subnormals, the tiny evenly
spaced numbers next to zero.

The premise, what we prove to use the theorem, is a `List.AllSteps` condition on the states the
loop visits:

- both entries finite,
- the product at most the largest finite value $\Omega$,
- the next partial sum plus its budget at most $\Omega$.

From this premise we obtain both finiteness of the output and its mixed error bound.

### Evaluating a symbolic bound

The two examples after the `#check` put the statement to work. `List.abs_sub_le_of_sumFold` turns the
recurrence into the closed form
$$
\Bigl|x-\sum_j p_j\Bigr|\le\bigl((1+u)^n-1\bigr)\sum_j|p_j|+(1+u)^n\sum_j\bigl(u\,|p_j|+\eta\bigr),
\qquad p_j=x_jy_j.
$$
In binary32, $u=2^{-24}$ and $\eta=2^{-150}$. For four products of magnitude at most one, the first
term is about $4u\cdot4=16u$ and the second about $4u+4\eta$, so the computed dot product lands
within about $20u\approx1.19\times10^{-6}$ of the exact one. That's a little above the textbook bound
$\gamma_4\sum_j|p_j|\approx16u$ [@higham2002], because the loop charges every addition the same
relative error, including the first one from zero, which is exact. The closed form that
`roundoff closed theorem` generates, in the section on backward error below, weights each product
by its own roundings and comes to about $14u$.

In the second example the premise comes from four plain conditions: finite entries, $|p_j|\le b$,
$(1+u)^{n+1}\le2$, and $2(n+1)(b+\eta)\le\Omega$. In binary32 the growth condition holds while
$n+1\le\ln2/\ln(1+u)$, up to 11,629,079 terms, and with $b=1$ and $n=4$ the last condition asks for
$10(1+2^{-150})\le\Omega\approx3.40\times10^{38}$, which is hardly asking at all.

### Storage and arithmetic at different precisions

"A bfloat16 dot product" can mean two different programs. One rounds every product and every partial sum to bfloat16. Another reads bfloat16 entries, widens them to binary32, and multiplies and accumulates there. `roundoff` can't guess which one we mean, so we write the casts:

```lean standalone
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.MixedError.Rounding
import FloatLib.Tactic.Roundoff

open FloatLib.Floats.Formats.BinaryInterchange

roundoff mixed theorem stored_dot_error :=
  fun (xs : List (Model FloatFormat.bfloat16 × Model FloatFormat.bfloat16)) =>
    Model.toReal (xs.foldl (fun acc pair => Model.add acc
      (Model.mul (Model.cast _ FloatFormat.binary32 pair.1)
        (Model.cast _ FloatFormat.binary32 pair.2))) (Model.zero _ false))
```

Here only the additions round. Widening a bfloat16 value to binary32 introduces no error when the result is finite. And the product is exact too: bfloat16 has eight bits of precision, so the product of two of its significands needs at most sixteen, and binary32 has twenty-four. It's like multiplying two two-digit numbers on a calculator with eight digits, where nothing can be cut off. So the generated bound drops the product's allowance, and the factor that repeats in the accumulation is $1+2^{-24}$ where the all-bfloat16 program has $1+2^{-8}$.

There are four rules behind this, each stated once for all descriptors. They come with the import `FloatLib.Floats.Formats.BinaryInterchange.Analysis.MixedError.Rounding` at the top of the example; without it `roundoff` has no rule for a scaling or for a cast into a destination that isn't IEEE, such as E4M3, and refuses both with a message that names the import:

- **Widening casts are exact** when the destination's grid contains the source's and the result is finite.
- **A product is exact** when the two source precisions sum to at most the destination's, the destination's subnormal grid contains both source grids, the product is finite, and the exact product is zero or in the destination's normal range ([[FloatLib.Floats.Formats.BinaryInterchange.Model.toReal_mul_cast_exact]]). For binary32 products the precision and grid conditions hold with two bfloat16, binary16, E4M3, E5M2, E2M1, E2M3 or E3M2 values.
- **Narrowing casts round once**, with the destination's budget $(u,\eta)$, plus a term for saturation where the destination saturates ([[FloatLib.Floats.Formats.BinaryInterchange.Model.cast_rounding_policy]]). The bound is written out below.
- **Scaling by a power of two is exact** when the input and output are finite and either the shift is nonnegative, the input is zero, or the scaled value stays normal. A configured `ExecFloat.Binary.scale` is read as the `Model.scale` it computes and gets the same rule. In the closed and backward modes below, the power of two of a shift that is an input or a literal is exact data, like a literal.

With $M$ for the destination's largest finite magnitude, the narrowing bound is

$$|\operatorname{cast}(x)-x|\le u|x|+\eta+\max(0,|x|-M).$$

A fused multiply-add into the wide format keeps the one-rounding rule it already had, and a different reduction tree needs a theorem for that tree.

Don't skip the conditions that depend on the values. Take the smallest positive bfloat16 subnormal, $2^{-133}$. Both operands widen exactly, but their square is $2^{-266}$, far below binary32's smallest subnormal $2^{-149}$, so the binary32 product is zero. Precision alone can't justify an exact product, which is why the rule asks for the range. Saturation is the same kind of trap on the other side: casting binary32's exactly represented $1000$ to E2M1 returns $6$, its largest finite value. That result is finite and its error is $994$, and the last term of the narrowing bound is there to say so. A negative shift can lose bits as well. Scaling binary32's smallest subnormal by $2^{-1}$ gives zero.

Two things to keep in mind when we read a generated bound. If a hidden activation is stored back in bfloat16 or FP8, that cast must appear in the program, and its error survives into the next layer: widening it again doesn't undo it. And the bounds start from the decoded stored inputs. To include the quantization of master weights, put those casts in the analyzed program or supply their input-error bounds. What the theorem accounts for is the schedule we wrote, and connecting a device kernel to that schedule is a separate obligation.

## Expressions covered by the roundoff analysis

Literals go through the same analysis, exact when the format represents them, and so do integer
conversions, rounding to integral values and the C maximum loop `if m < x then x else m`. (The
backward and closed theorems below read a literal as the number the format stores.) The
format-generic calls `ExecFloat.add` through `ExecFloat.fma` and the default-attribute calls such
as `ExecFloat.Binary.div x y` are the operations that `+`, `-`, `*`, `/` and `fma` run. FloatLib's
correctly rounded exponential, logarithm, `expm1`, `logp1`, `expMul` and `expm1x` each
contribute one rounding at their real result on an IEEE descriptor, while sine, cosine and the
hyperbolic functions use FloatLib's rational enclosures. A `match`, a program on Lean's native
floats and the function `expm1x` have their own sections below. Loops can run over lists, arrays, vectors and matrices, and a
loop whose state is a pair or a nondependent record carries one relation for all its components.

Say such a loop tests a rounded component, like a sum that stops once an addition leaves it
unchanged. A step's condition can ask that the rounded test agree with the same test on the exact
references, and the theorem covers the runs where they agree. For that sum, those are the runs that
never stall, since an exact sum doesn't stall on a nonzero entry. So the bound says nothing about a
stop that rounding caused.

## Absolute bounds and local proofs

If we need an absolute bound, `roundoff theorem` states that instead, and
for the dot product its premise asks every visited partial sum and product to be finite. Inside a
proof we do not need a named theorem:
`have bound := by roundoff (ExecFloat.Binary.toReal (program x))` infers a bound once its range
premises are provable. `[roundoff_rule]` registers a bound of our own, and another library
registers its containers with `@[roundoff_extension]`. Rules that match the same computation
are tried in the order in which they were registered.

## Hypotheses of a roundoff theorem

The arithmetic rounding rules hold for IEEE descriptors; the cast rules also cover the other
encoding policies described above. The tactic proves the required descriptor conditions from the
context or leaves them as goals. The rules need finite
results, division a finite divisor and square root a finite operand in its domain, and whatever the
tactic can't prove comes back as a premise or a goal. For a loop the budget is a symbolic
recurrence, a step-by-step formula, so comparing it with a numerical tolerance of our own is a
separate step, like the closed form above.

**Note:** The operator rules are the nearest-even rounding theorems of the ordinary operators. A
sum, a difference, a product or a fused multiply-add called with a rounding mode, such as
`ExecFloat.Binary.add x y (mode := .up)`, has its own rule, with the unit roundoff of that mode,
and so has the rounding of a real, `Model.roundAt format x mode`. The section on tightness below
shows one. A quotient or a square root with a mode other than the default has no rule, so
`roundoff` requires a bound on those.

## Choice of reference computation

Here are the cases we set aside, where the reference isn't the program redone in exact arithmetic.
Some choices stay in the reference just as the program makes them. If our program reads a stored
container at an index computed from rounded values, the reference keeps that choice, and a branch
whose condition compares computed values takes the branch the program takes. An exact test of a loop
component can inherit such a choice, while an agreement test that depends on it is rejected.

The reference also reads the program as Lean states it. A variable that a `have` introduces, with no
visible definition or supplied error bound, is an input, whatever computed it, and so is an entry
that an input option's own getter returns. A call of a function the program takes as an argument is
a different case. When the analysis has no rule for that function's real model, the reference
applies the model to the decoded computed argument, as in `g (toReal (x * y))`, so the statement
shows that argument and the bound leaves out its rounding.

## Interpreting a roundoff theorem

To interpret the generated theorem, we first examine its proof and then its hypotheses.

- What `roundoff` produces is an ordinary Lean proof, and the kernel checks it like any other.
- Our axiom audit loads the analysis and accepts only propositional extensionality, quotient
  soundness and choice. An axiom is a statement Lean accepts without proof.

What neither of them shows is that the reference in the statement is the exact computation the
program means. The analysis does check three parts of that, two of them about reads another library
registers:

1. A read like that counts as reading a stored entry only when it uses the dictionaries (type class
   instances) of Lean's own list, array and vector getters or has a checked selection equality to
   such a read.
2. A storage class that such a read trusts has to come with laws that pin each of its methods to the
   read's observers and use no constant holding a number. Index data is data such as lengths,
   offsets and indices, which computes no numerical value, and the storage class's dictionaries
   count as index data only as inputs, local definitions of accepted ones, or constants whose
   optional decisions of equality reduce to `none` or `some`.
3. If our statement has a type parameter, a value of that type counts as
   possibly numerical, unless one of those storage classes supplies its type.

To interpret the theorem, we also rely on the following assumptions.

- We assume that the opaque constants and axioms of Lean's own library, other than
  `Classical.choice`, hold no number when their types hold none.
- FloatLib's IEEE comparisons on configured values compare the decoded values, while their decidable
  equality compares stored words, so the two zeros differ and a NaN equals itself.
- A configured type's codec and storage plan define what its stored words mean.
- The observers a read registers mean what they say about its storage.
- The types a storage class supplies, such as a tensor's buffer, are assumed to stay abstract,
  meaning nothing tests their identity to produce data or transports their values to expose another
  representation.
- Index data isn't checked inside the types it mentions, so we assume a type there
  isn't chosen by a rounded value, as `if x * x == x then Unit else Empty` would be.

Inside index data, though, a function over numerical values is checked wherever it travels, in a
list, a record or a generic helper, and applied only at plain index data.

## Backward error

A forward bound says how far the computed value is from the exact one. A backward-error statement turns the question around: for which inputs is the computed value exactly right? If those inputs are within a few rounding errors of yours, the program has done as well as the data allow. `roundoff (backward := true) theorem` writes and proves that statement from the same code, and `roundoff closed theorem` turns it into a forward bound in closed form:

```lean standalone
import FloatLib
import FloatLib.Tactic.Roundoff

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

variable {format : FloatFormat} {plan : Configured.StoragePlan format} {code : Type}
  [ExecFloat.ModelCodec plan (Model format) code]
  [ExecFloat.Backend.PolicyFor (Configured.Family format code plan)]

local notation "Value" => ExecFloat (Configured.Family format code plan)

/-- The dot product of two functions on `Fin n`, from zero. -/
def dot {n : Nat} (x y : Fin n → Value) : Value :=
  Fin.foldl n (fun s j => s + x j * y j) 0

roundoff (backward := true) theorem dot_backward :=
  fun {n : Nat} (x y : Fin n → Value) (hformat : format.isIEEE = true) =>
    ExecFloat.Binary.toReal (dot x y)

#check @dot_backward
-- @dot_backward : ∀ {format : FloatFormat} {plan : Configured.StoragePlan format} {code : Type}
--   [inst : ExecFloat.ModelCodec plan (Model format) code]
--   [inst_1 : ExecFloat.Backend.PolicyFor (Configured.Family format code plan)] {n : ℕ} (x y : Fin n → Value),
--   format.isIEEE = true →
--     ExecFloat.Binary.isFinite (dot x y) = true →
--       ∃ δx,
--         (∀ (j : Fin n), |δx j| ≤ (1 + Model.unitRoundoffAt format) ^ (n - 1 - ↑j + 2) - 1) ∧
--           |ExecFloat.Binary.toReal (dot x y) -
--                 List.foldl (fun s j => s + ExecFloat.Binary.toReal (x j) * (1 + δx j) * ExecFloat.Binary.toReal (y j)) 0
--                   (List.finRange n)| ≤
--             Model.underflowErrorAt format * (1 + Model.unitRoundoffAt format) *
--               ∑ k ∈ Finset.range n, (1 + Model.unitRoundoffAt format) ^ k

roundoff closed theorem dot_closed :=
  fun {n : Nat} (x y : Fin n → Value) (hformat : format.isIEEE = true) =>
    ExecFloat.Binary.toReal (dot x y)

#check @dot_closed
-- @dot_closed : ∀ {format : FloatFormat} {plan : Configured.StoragePlan format} {code : Type}
--   [inst : ExecFloat.ModelCodec plan (Model format) code]
--   [inst_1 : ExecFloat.Backend.PolicyFor (Configured.Family format code plan)] {n : ℕ} (x y : Fin n → Value),
--   format.isIEEE = true →
--     ExecFloat.Binary.isFinite (dot x y) = true →
--       |ExecFloat.Binary.toReal (dot x y) -
--             List.foldl (fun s j => s + ExecFloat.Binary.toReal (x j) * ExecFloat.Binary.toReal (y j)) 0
--               (List.finRange n)| ≤
--         ∑ j,
--             |ExecFloat.Binary.toReal (x j)| * ((1 + Model.unitRoundoffAt format) ^ (n - 1 - ↑j + 2) - 1) *
--               |ExecFloat.Binary.toReal (y j)| +
--           Model.underflowErrorAt format * (1 + Model.unitRoundoffAt format) *
--             ∑ k ∈ Finset.range n, (1 + Model.unitRoundoffAt format) ^ k
```

### Interpreting a backward-error statement

`#check @dot_backward` prints one statement for every length, every IEEE descriptor and every storage plan. It says there is a perturbation `δx j` for each entry of `x`, such that the computed dot product is the exact dot product of the entries `x j * (1 + δx j)` with `y`, up to the term on its last two lines.

Each `δx j` is bounded by a count of the roundings that entry went through. Its product rounds once, and so does each addition from its own on. One rounding multiplies by a factor within $u$ of one, so $k$ roundings give $(1+u)^k-1$, here with $k=n-1-j+2$. The first entry takes $n+1$ roundings and the last one two. Higham's bound for the same loop is $\gamma_n=nu/(1-nu)$ [@higham2002]. We have $n+1$ where he has $n$ because the analysis charges the first addition, to an exact zero, a rounding it doesn't make.

The last term is there because a product can underflow. A product in the subnormal range is off by up to $\eta$, and no small relative change of `x j` accounts for that. So the statement is an equality up to about $n\eta$, which Higham calls mixed forward-backward stability. A program whose operations can't underflow gets a plain equality. And look at the premise: the forward theorem asks for a range condition at every step of the loop, and this one asks only that the result is finite, because a finite sum has finite terms and a finite product has finite factors.

### Choice of perturbed inputs

By default every input may carry a perturbation, and a product gives its rounding to its left factor. `(perturb := [y])` names the inputs that may be perturbed, and `(factor := right)` gives the rounding of every product to its right factor. Repeated occurrences of an input can constrain that choice. In Horner's rule `(a * x + b) * x + c` the point `x` is read twice, and the two reads would need different perturbations. So the analysis leaves `x` alone and moves every rounding onto the coefficients, which is the classical result: `a` takes four roundings, `b` three and `c` one. `roundoff (backward := true) mixed theorem` states the forward mixed bound and the backward statement together.

What does the mode read? Loops over lists, arrays, vectors, `Fin n` and matrices, squares, branches, a maximum or minimum of finite values, the mixed-precision rules and the fused multiply-add. It refuses when a rounding has nowhere to go, and the message names the subterm and the reason. It never states a weaker theorem instead. A literal in a rounded sum (`x + 1`), an input read with roundings that differ (`x * x + x`), cancellation between computed intermediates, a compensated sum and a function such as the exponential are refused, and each message suggests `roundoff mixed theorem`, which gives a forward bound for all of these. Where the forward analysis has no rule either, as for a quotient or a square root in a rounding attribute other than the default, the message says so instead, and suggests stating the bound as a hypothesis of `roundoff mixed theorem`.

### A closed-form forward bound

A backward statement gives a forward bound: perturbing `x j` by `δx j` changes the product `x j * y j` by at most $|\delta x_j|\,|x_jy_j|$. `dot_closed` above states the result of that argument directly,

$$
\Bigl|\hat s-\sum_j x_jy_j\Bigr|\le\sum_j\bigl((1+u)^{n-1-j+2}-1\bigr)|x_jy_j|
+\eta(1+u)\sum_{k<n}(1+u)^k .
$$

Each product is weighted by the bound of its own perturbation, not by the largest one. For four products of magnitude at most one, that is about $(5+4+3+2)u=14u$, where the closed form of the recurrence gives $20u$. Each read is bounded by itself here, so `x * x + x`, `x + 1` and a softmax weight all have closed forward bounds although none has a backward-error form. A square root of an operand that the perturbations move by at most $a$ from its exact value $r$ moves by at most $a/\sqrt{\max(r,a)}$, so the bound of `sqrt (x * y)` stays first order in $u$.

Literals need one more word. The backward and the closed theorems read a literal as an input, so a literal that the format doesn't represent, such as `0.1` in binary64, stays in their reference as the number the format stores, `Model.roundAt FloatFormat.binary64 0.1`, and its conversion error isn't in their bound. They bound the distance to the computation on the stored literals. The mixed and absolute theorems keep the literal as written, `0.1`, and charge its conversion error. For `x * 0.1` at `x = 3` the difference shows: the error against $3/10$ is about $4.4\cdot10^{-17}$, which the mixed bound covers, while the closed bound, about $3.3\cdot10^{-17}$, bounds the distance to `3` times the stored literal, about $2.8\cdot10^{-17}$, and not the error against $3/10$.

Which forward theorem should we use? The recurrence of `roundoff mixed theorem` follows the partial sums, so it sees cancellation, and it can be relative. By contrast, the closed form reads only the magnitudes of the terms. For positive terms the two agree. For 4,096 random terms of mixed signs in binary32, our benchmark script measured a recurrence bound of 120 times the actual error and a closed form of 9,470 times it. These numbers are the script's, not Lean's. `#roundoff_shape name` reads the mixed bound of a generated theorem and says whether it is relative, which is a reading of the statement, not a theorem about it.

### Relation to earlier analyses

The statements are the ones in Higham's book [@higham2002], where each algorithm gets its own proof by hand. LAProof [@laproof2023] is a Coq library with hand-written proofs of backward and mixed bounds, underflow included, for inner products and matrix operations. Bean [@bean2025] is a typed first-order language in which a program's type is its backward error bound, and a variable is not used twice. The tool eggshel [@eggshel2026] works with a more general definition of backward stability and searches for a proof within a syntactic class of programs.

What is new here is that the program is ordinary Lean code over FloatLib's executable formats, the code we run, and each theorem is a Lean proof that the kernel checks against the model of the arithmetic. No soundness theorem of a type system or of a search stands between the program and the bound. One statement covers every IEEE descriptor, with underflow in it, loops have symbolic length, and each entry gets the bound of its own position in place of one $\gamma_n$ for all. What it doesn't do: compensated sums and functions such as the exponential have no backward theorem, a whole matrix product is stated entry by entry or row by row, and the definition of backward error is the classical one.

## Branches, pattern matching and native arithmetic

Code that depends on a size or on a case of an inductive type has a `match` in it, and each alternative is a different computation with its own error. `roundoff` analyzes the alternatives one by one, each under the facts its patterns give. In the forward theorem the reference, the budgets and the premise are each the `match` of what the alternatives have. Closed and backward theorems are stated the other way round: the statement is the `match` of the statements of the alternatives, each with its own premises and perturbations. Three things are refused, each with a message that names the `match`: a pattern that binds part of a value computed from floating-point values, a pattern that takes a number apart, and overlapping patterns in the closed and backward modes. The forward mode handles overlapping patterns.

A program on Lean's own `Float32` or `Float` is observed through `ExecFloat.Binary.ofFloat32` or `ExecFloat.Binary.ofFloat`, which read the same value as a `Binary32` or a `Binary64`. `roundoff` moves that import inward by proved laws of the native operations: addition, subtraction, multiplication, division, square root, negation, absolute value, extrema, fused multiply-add, numeric literals and the round trips. It can also read comparisons and tests for NaN and infinity. We can see this for `a * x + y` on `Float32`:

```lean standalone
import FloatLib
import FloatLib.Tactic.Roundoff

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

/-- `a x + y` on Lean's native binary32. -/
def axpy (a x y : Float32) : Float32 := a * x + y

roundoff mixed theorem axpy_mixedError :=
  fun (a x y : Float32) =>
    ExecFloat.Binary.toReal (ExecFloat.Binary.ofFloat32 (axpy a x y) : Binary32)
```

What do these theorems rest on? Each law is a theorem about Lean's logical model of `Float32` and `Float`. That the compiled code and the processor compute what the model says is trusted, and [TRUST.md](https://github.com/lean-dojo/FloatLib/blob/main/TRUST.md) says so. Elementary functions of the native types are different: `Float32.exp` calls the host's C library, which promises no rounding, so there is no law for it and `roundoff` refuses it with that reason. An import into another format, such as a `Float32` read as a `Binary64`, and the native 16-bit carriers have no rule yet.

## Assessing a bound

A proved bound can still be useless. If it is larger than the value it bounds, it doesn't even tell us the sign of the result, and that is what cancellation does to a bound. `#roundoff_check` runs the program at inputs, evaluates the reference and the bound of a generated theorem there, and warns when the bound is at least the magnitude of the reference and isn't zero. Here is the gradient of cross-entropy with respect to the target logit, written two ways:

```lean standalone
import FloatLib
import FloatLib.Tactic.Roundoff

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

variable {format : FloatFormat} {plan : Configured.StoragePlan format} {code : Type}
  [ExecFloat.ModelCodec plan (Model format) code]
  [ExecFloat.Backend.PolicyFor (Configured.Family format code plan)]

local notation "Value" => ExecFloat (Configured.Family format code plan)

/-- The target gradient of cross-entropy as `1 / (1 + s) - 1`. -/
roundoff mixed theorem subtracted :=
  fun (s : Value) (hformat : format.isIEEE = true) (hs : 0 ≤ ExecFloat.Binary.toReal s) =>
    ExecFloat.Binary.toReal (1 / (1 + s) - 1)

/-- The same gradient as `-(s / (1 + s))`. -/
roundoff mixed theorem divided :=
  fun (s : Value) (hformat : format.isIEEE = true) (hs : 0 ≤ ExecFloat.Binary.toReal s) =>
    ExecFloat.Binary.toReal (-(s / (1 + s)))

/--
warning: evaluated at 1 input
  computed value  0
  reference       -5.9604641e-8 (exact)
  error           5.960e-8
  bound           1.193e-7 (bound / error = 2.00)
  premises        3 hold, 0 do not, 0 not evaluated
  The bound is at least the magnitude 5.960e-8 of the reference: there the theorem does not fix the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check subtracted (5.9604645e-8 : Binary32)

#roundoff_check divided (5.9604645e-8 : Binary32)
-- evaluated at 1 input
--   computed value  -5.9604645e-8
--   reference       -5.9604641e-8 (exact)
--   error           3.553e-15
--   bound           7.106e-15 (bound / error = 2.00)
--   premises        3 hold, 0 do not, 0 not evaluated
--   bound / |reference| = 1.19e-7: the bound fixes the sign of the result.
--   This is a report at the inputs above, not a proof.
```

At $s=2^{-24}$ in binary32 the sum `1 + s` rounds to one, and the first form computes zero. We give the inputs as arguments of the theorem, and whatever we leave out is sampled. This command reports and nothing more: it proves nothing, no theorem depends on it, and a sample that looks fine says nothing about the inputs we did not try. The line of the premises counts those that hold, those that fail and those that the command does not evaluate, as the range condition at every step of a loop. A sampled input at which a premise fails is left out. One with a premise that was not evaluated stays in the report, and the theorem speaks about it only if that premise holds. It runs the compiled program, so in a file that begins with `module` the functions our program calls need a `meta import` too.

### Supported theorems and inputs

`#roundoff_check` reads the three kinds of generated theorems: a mixed bound, a closed one and an absolute one, whose budget is a sum of half ulps that it evaluates through the spacing of the format's grid. It reads a theorem about a program on Lean's native floats as well, at `Float32` or `Float` arguments.

A theorem that concludes a conjunction of bounds gets one report for each, headed "part 1 of 2 of the conclusion" and so on, each at the input where that bound is largest against its reference. The two cases of an `if` that binds the proof of its condition count as one bound, since each input selects one of them. When the enclosures can't settle the condition, a case is ruled out only by a bound that the computed value misses while the other premises of that bound hold. A conjunct that states no bound on the result, as the perturbations of a backward-error theorem beside its mixed bound, isn't read, and the reports count it; the finiteness of the output is passed over.

The ratio of the bound to the magnitude of the reference is printed to three digits. A ratio below one that would round to one is printed as between `9.99e-1` and 1, and a ratio whose enclosure is wide, as when the enclosures can't settle the condition of an `if` in the bound, is printed as that enclosure, rounded outward. A bound is printed rounded up, so the printed bound is never below the value.

The values in a report are exact rationals while they stay short, and a decoded binary value is short at any magnitude, so a binary64 or binary128 report far below $2^{-320}$ still shows exact values. A longer value is rounded outward to 320 significant bits, so its precision is relative to its size, and a square root and an exponential are enclosed to the same relative precision, a logarithm on a grid of 320 fractional bits. Where those enclosures don't decide the warning, the printed digits or a premise, or are too wide to go on, as for an integer rounding they don't determine or a divisor they don't separate from zero, the command evaluates the statement again with 1280 and then 5120 bits. It reports an error only when no precision gets through the evaluation. A value whose enclosure is still wide is printed as the enclosure, its lower end rounded down and its upper end up, and an error that is only bounded is printed as "at most" its upper end rounded up. If the enclosures can't decide whether the bound is below the magnitude of the reference, the report says that instead of guessing. A rounding of a real in the statement, such as the stored literal `Model.roundAt FloatFormat.binary64 0.1` of a closed theorem, is evaluated from the enclosure of its argument. A zero bound fixes the result itself, and the report says so rather than warning. A decoded value that isn't finite counts as zero, as `toReal` reads it, so at an input where an intermediate overflows the report names the premise that fails.

An input we leave out is sampled when its type is one the command knows: a type with decimal literals, a natural number, an integer, a Boolean, an index of `Fin n`, and pairs, options, lists, arrays, functions on `Fin n` and records of these. An option is `none` or `some` of a sampled value, and `none` where no value of its payload type is sampled, as for `Option (Fin 0)`. A floating-point input with decimal literals, such as a `Binary32` or a `Float`, is a seven-digit decimal between `1e-4` and `1e3` in magnitude, of either sign. A `Model` word has no such literals and is sampled as the record of its bits, over the whole encoding, so infinities, NaNs, subnormals and values near both ends of the range come up too. `(samples := k)` sets the number of sampled inputs, twenty by default, `(seed := s)` the seed, `(size := n)` the value of a natural number such as a length, four by default, and `(carrier := T)` the format in which a statement about every format is checked, binary32 by default. For any other type, such as a tensor or a record with a proof among its fields, we register a function that builds a value from arguments the command can sample, in the `samples` of a `@[roundoff_extension]`, or we give the argument explicitly. The premises such a function takes are evaluated at its sampled arguments before the program runs, and an input where one doesn't hold is left out.

```lean standalone
import FloatLib
import FloatLib.Tactic.Roundoff

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

variable {format : FloatFormat} {plan : Configured.StoragePlan format} {code : Type}
  [ExecFloat.ModelCodec plan (Model format) code]
  [ExecFloat.Backend.PolicyFor (Configured.Family format code plan)]

local notation "Value" => ExecFloat (Configured.Family format code plan)

/-- A sum or a product, as a Boolean input says. -/
def select (sum : Bool) (x y : Value) : Value := if sum then x + y else x * y

/-- Its absolute theorem: the budget is a sum of half ulps. -/
roundoff theorem select_error :=
  fun (sum : Bool) (x y : Value) (hformat : format.isIEEE = true) =>
    ExecFloat.Binary.toReal (select sum x y)

#roundoff_check select_error false (1.5 : Binary32) (2.5 : Binary32)
-- evaluated at 1 input
--   computed value  3.7500000
--   reference       3.7500000 (exact)
--   error           0
--   bound           1.193e-7
--   premises        2 hold, 0 do not, 0 not evaluated
--   bound / |reference| = 3.18e-8: the bound fixes the sign of the result.
--   This is a report at the inputs above, not a proof.

#roundoff_check select_error
-- evaluated at 20 inputs; the largest bound over magnitude is at
--   sum := false
--   x := 3102779e-7
--   y := 3193214e-9
--   computed value  9.9078380e-4
--   reference       9.9078378e-4 (exact)
--   error           1.094e-11
--   bound           5.821e-11 (bound / error = 5.32)
--   premises        2 hold, 0 do not, 0 not evaluated
--   bound / |reference| = 5.87e-8: the bound fixes the sign of the result at every evaluated input satisfying the premises.
--   This is a report at the inputs above, not a proof.

/-- `a * x + y` on Lean's native binary32 values. -/
def axpy (a x y : Float32) : Float32 := a * x + y

roundoff mixed theorem axpy_mixedError :=
  fun (a x y : Float32) => (ExecFloat.Binary.ofFloat32 (axpy a x y) : Binary32).toReal

#roundoff_check axpy_mixedError (Float32.ofNat 3) (Float32.ofNat 5) (Float32.ofNat 2)

/-- Three entries behind a definition. -/
def Triple (α : Type) : Type := Fin 3 → α

/-- A triple from its entries. -/
def Triple.ofEntries {α : Type} (x y z : α) : Triple α := fun i => [x, y, z].getD i.val x

/-- The sum of a triple. -/
def total (v : Triple Value) : Value := v 0 + v 1 + v 2

roundoff mixed theorem total_mixedError :=
  fun (v : Triple Value) (hformat : format.isIEEE = true) => ExecFloat.Binary.toReal (total v)

/-- Triples are sampled through their entries. -/
@[local roundoff_extension] def tripleSamples : Roundoff.Extension :=
  { samples := #[``Triple.ofEntries] }

#roundoff_check (samples := 5) total_mixedError
```

The first report is at the inputs we supplied. In the second the Boolean and the two values were drawn, and the report shows the input where the bound is largest against the reference. The third runs the native program, and the last one draws the three entries of each triple and builds it with the registered function. The premises of the theorem are evaluated at each input and counted. A sampled input that misses a premise is left out, and at inputs we give, a premise that does not hold is named: the theorem says nothing there. When the report says “at every evaluated input satisfying the premises,” it means the inputs of that run that it evaluated; an input whose evaluation fails is counted apart.

## Sources of overestimation

A rounding that doesn't happen shouldn't be charged, and one that does shouldn't be charged more than it costs. Here is what the analysis recognizes.

Two values within a factor of two of each other subtract exactly (Sterbenz) [@sterbenz1974]. `roundoff` recognizes that from our hypotheses, whether they are the two bounds `y / 2 ≤ x` and `x ≤ 2 * y` or interval facts such as `x ∈ Set.Icc 1 2` and `1 ≤ y ∧ y ≤ 2`, and the subtraction then costs nothing in the forward, the closed and the backward mode. The only rounding left in `(x - y) * z` is that of the product:

```lean standalone
import FloatLib
import FloatLib.Tactic.Roundoff

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

variable {format : FloatFormat} {plan : Configured.StoragePlan format} {code : Type}
  [ExecFloat.ModelCodec plan (Model format) code]
  [ExecFloat.Backend.PolicyFor (Configured.Family format code plan)]

local notation "Value" => ExecFloat (Configured.Family format code plan)

/-- A difference of two values within a factor of two of each other, scaled. -/
roundoff mixed theorem scaledDifference :=
  fun (x y z : Value) (hformat : format.isIEEE = true)
      (hlow : ExecFloat.Binary.toReal y / 2 ≤ ExecFloat.Binary.toReal x)
      (hhigh : ExecFloat.Binary.toReal x ≤ 2 * ExecFloat.Binary.toReal y) =>
    ExecFloat.Binary.toReal ((x - y) * z)

#check @scaledDifference
-- @scaledDifference : ∀ {format : FloatFormat} {plan : Configured.StoragePlan format} {code : Type}
--   [inst : ExecFloat.ModelCodec plan (Model format) code]
--   [inst_1 : ExecFloat.Backend.PolicyFor (Configured.Family format code plan)] (x y z : Value),
--   format.isIEEE = true →
--     ExecFloat.Binary.toReal y / 2 ≤ ExecFloat.Binary.toReal x →
--       ExecFloat.Binary.toReal x ≤ 2 * ExecFloat.Binary.toReal y →
--         have output := (x - y) * z;
--         have reference := (ExecFloat.Binary.toReal x - ExecFloat.Binary.toReal y) * ExecFloat.Binary.toReal z;
--         ExecFloat.Binary.isFinite x = true ∧
--             ExecFloat.Binary.isFinite y = true ∧
--               ExecFloat.Binary.isFinite z = true ∧ |reference| ≤ (Model.posMaxFinite format).toReal →
--           ExecFloat.Binary.isFinite output = true ∧
--             MixedError (ExecFloat.Binary.toReal output) reference (Model.unitRoundoffAt format)
--               (Model.underflowErrorAt format)

/-- The lower endpoint of `x * y + z`: both operations round toward negative infinity. -/
def lowerAffine (x y z : Value) : Value :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul x y (mode := .down)) z (mode := .down)

roundoff mixed theorem lowerAffine_mixed :=
  fun (x y z : Value) (hformat : format.isIEEE = true) =>
    ExecFloat.Binary.toReal (lowerAffine x y z)
```

A rounding to nearest misses by at most half a unit in the last place and a directed rounding by at most a whole one. So each rounding attribute has its own unit roundoff: `Model.unitRoundoffIn format mode` is `u` for the two nearest modes and `2 u` for the four directed ones. This covers the rounding of a real, `Model.roundAt`, and a sum, a difference, a product or a fused multiply-add called with a mode, as in `lowerAffine` above. Directed rounding can return the largest finite magnitude after overflow. The directed rules therefore require the exact result to be in range. A quotient or a square root with a mode other than the default has no rule yet.

A mixed theorem gives us the computed value in an interval centered at the reference, $x_0\pm(r|x_0|+a)$. It also gives the exact value in an interval centered at the computed one, $x\pm(r|x|+a)/(1-r)$ (`MixedError.mem_Icc_computed`), which reads only quantities our program has.

And for long loops in short formats there are sharper constants than the classical $(1+u)^{n-1}-1$. Rump proved that $(n-1)u$ alone is enough for a sum of $n$ terms [@rump2012], and Jeannerod and Rump that $nu$ is enough for an inner product when no exact product is subnormal [@jeannerodRump2013] [@jeannerodRump2018]. FloatLib's `Model.abs_toReal_foldl_add_sub_le` and `Model.abs_toReal_foldl_add_mul_sub_le` cover left-to-right accumulation of any length in an IEEE binary format. Both require a seed of real value zero and a finite final result. The inner-product bound also requires each exact product to be zero or in the normal range. The same theorem names under `ExecFloat.Binary` apply to configured values. For 1,024 terms at eight bits of precision the linear constant is 13 times tighter than the power.

What did the benchmark script measure, as bound over actual error? For a scaled difference of two values within a factor of two, the mixed bound is 3.05 times the error. For the lower endpoint of `x * y + z` with both operations rounded downward, the bound is 3.4 times the error in the median, and the computed endpoint was below the exact value in every trial. One thing isn't done: the first addition of a loop, to an exact zero, is still charged a rounding, which costs up to a third at length 4 and nothing visible from length 256 on. These numbers are the script's, not Lean's.

## Evaluating the exponential remainder

Some stable formulas need the exponential without the first two terms of its series. A relative
entropy is one: with $s_i=\log(q_i/p_i)$,

$$\sum_i p_i\log\frac{p_i}{q_i}=\sum_i p_i\,(e^{s_i}-1-s_i)$$

for two distributions, and every term on the right is nonnegative, where the terms on the left
cancel. Near zero the three terms of `exp x - 1 - x` cancel as well: at $x=2^{-30}$ in binary64
the expression evaluated operation by operation is exactly zero, and the value is about
$x^2/2$.

`ExecFloat.Binary.CorrectlyRounded.expm1x x` computes it with one rounding. The name is that of
R's package DPQ [@maechlerDPQ]; the GNU Scientific Library has the scaled form
`gsl_sf_exprel_2`, which is $2(e^x-1-x)/x^2$ [@gslSpecfunc]. Ours is correctly rounded at every
binary precision and in every rounding attribute: `(mode := .down)` and the others, nearest-even
if we don't say.

```lean standalone
import FloatLib
import FloatLib.Tactic.Roundoff

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open ExecFloat.Binary.CorrectlyRounded

variable {format : FloatFormat} {plan : Configured.StoragePlan format} {code : Type}
  [ExecFloat.ModelCodec plan (Model format) code]
  [ExecFloat.Backend.PolicyFor (Configured.Family format code plan)]

local notation "Value" => ExecFloat (Configured.Family format code plan)

roundoff mixed theorem expm1x_mixedError :=
  fun (x : Value) (hformat : format.isIEEE = true) => ExecFloat.Binary.toReal (expm1x x)

#check @expm1x_mixedError
-- @expm1x_mixedError : ∀ {format : FloatFormat} {plan : Configured.StoragePlan format} {code : Type}
--   [inst : ExecFloat.ModelCodec plan (Model format) code] (x : Value),
--   format.isIEEE = true →
--     have output := expm1x x;
--     have reference := Real.exp (ExecFloat.Binary.toReal x) - 1 - ExecFloat.Binary.toReal x;
--     ExecFloat.Binary.isFinite x = true ∧ |reference| < ↑(Model.Transcendentals.Certified.overflowThreshold format) →
--       output.isFinite = true ∧
--         MixedError output.toReal reference (Model.unitRoundoffAt format) (Model.underflowErrorAt format)

/-- `2⁻³⁰` in binary64. -/
def tiny : Binary64 := ExecFloat.Binary.ofRat (1 / 1073741824)

#eval (ExecFloat.Binary.toRat? (expm1x tiny)).map fun q => q * 2 ^ 113
-- some 4503599628768597

#eval ExecFloat.Binary.toRat? (exp tiny - 1 - tiny)
-- some 0
```

How is it rounded? Not by a series and a subtraction. The function compares $e^x$ exactly with
rational candidates, which the library already does for the exponential, and a comparison of
$e^x-1-x$ with $b$ is a comparison of $e^x$ with $b+1+x$. So nothing is ever subtracted in
floating point, and there is no cancellation at any argument. For the directed attributes, `AlgebraicRounding.roundDown` and `roundUp` use the shared
comparison-rounding engine to round a positive real downward and upward. The value is irrational for every nonzero
rational argument, so it never sits on a tie and both nearest attributes agree.

For an IEEE format and a finite input, `toReal_expm1x_of_isFinite` says that a finite result
below the overflow threshold is `Model.roundAt format (exp x - 1 - x) mode`, in each of the six
attributes, and `mixedError_toReal_expm1x` gives the mixed error with the unit roundoff of the
attribute. The result is never negative (`toReal_expm1x_nonneg`), so a sum of terms
`p i * expm1x (s i)` with nonnegative `p i` gets the relative step budget of a sum of
nonnegative terms. An inexact argument passes through the function by its derivative $e^t-1$,
which is small where the argument is (`MixedError.exp_sub_one_sub`).

`roundoff` has the contract of the function in every attribute. In the default one the exact
value is asked to be below the overflow threshold. A call such as `expm1x x (mode := .up)` asks
for a little more, an exact value at most the largest finite value, because an upward rounding
of a value between those two is `+∞` (`toReal_expm1x_eq_roundAt_mode`, `isFinite_expm1x_mode`).
It then gets the unit roundoff of its attribute, $2u$ for the directed ones.

`roundoff closed theorem` keeps the rounding of the function on its value. For one call it
proves $|e^x-1-x|\,u+\eta$. Spread over the three terms of the reference it would be
$(e^x+1+|x|)\,u+\eta$, which is about $2u$ however small the value is: at $x=2^{-10}$ that is
four million times larger. The same holds for `expm1`, whose reference $e^x-1$ has two terms.
An inexact argument passes through $e^s-1-s$ by the derivative here too, where the three terms
would let its whole error through twice.

The benchmark script compared the two forms of the relative entropy for 16 outcomes in binary32,
with the logarithms computed by the program. When `q` is within one part in a thousand of `p`,
the bound of the sum of `p * (log p - log q)` is 2.2 times the exact value, so that theorem
doesn't fix the sign, and at one part in ten thousand the computed value was zero or negative
in 39 of 100 trials. The bound of the sum of `p * expm1x (log q - log p)` is a thousandth and a
hundredth of the exact value there. The function decides every rounding by comparisons, with no
enclosure search before them, so it is slower than `exp` and `expm1`.

## Fresh stochastic rounding

Rounding to the nearest value can repeat the same error at every step of a sum. For example, repeated additions of a positive increment smaller than half the local spacing can all round back to the same accumulator. Stochastic rounding flips a biased coin instead. It chooses between the two neighbours of the exact value so that the error has mean zero.

Consider first a single stochastic rounding. In bfloat16, $257/256$ sits between $1$ and $129/128$. Choosing each with probability $1/2$ gives errors $-1/256$ and $1/256$: the mean error is zero and its second moment is $1/65536$. In general, for neighbours $a<b$ and $a\le x\le b$, choose the upper one with probability $(x-a)/(b-a)$. Then the mean is $x$, and the variance is $(x-a)(b-x)\le (b-a)^2/4$. We prove this law once, for a two-point measure, and then connect it to the grids of the formats and to the rounder that runs.

### Assumptions on random words

That rounder compares `entropy % denominator` with a remainder. The denominator is that of the input written in units of the output spacing without reducing the fraction (`alignedRatio`): the input's own denominator times a power of two. Uniform words in `0, …, M-1` give the ideal probabilities when the denominator divides `M`, and not otherwise. For a midpoint and three equally likely words, the residues modulo two are `0, 1, 0`, so this implementation chooses the upper endpoint with probability $2/3$, not $1/2$. So divisibility is a premise. `StochasticSafe` checks it together with the finite, unclipped endpoint conditions, and the theorems below carry it. A fixed entropy width need not satisfy it for every rational input, and the denominator grows as the input gets smaller. The bfloat16 product $(129/128)^2 = 16641/2^{14}$ has the denominator $2^{14}$, which divides `M = 65536`. The product $(129/1024)^2 = 16641/2^{20}$ has $2^{20}$, and with `M = 65536` the runtime rounds it up with probability $1/8$ where its discarded fraction is $1/128$. With `M` smaller than the denominator, a word rounds up exactly when it is below the remainder, so $(129/128)^2 \cdot 2^{-20}$ rounds up for every one of the 65536 words.

Saturation, flushing, overflow and NaNs have results of their own. An unbiased finite-value theorem needs premises that exclude a changed or exceptional endpoint.

### Error bounds for a loop

`roundoff` has a probability version, which follows a computation that consumes fresh entropy at each rounding. Here is a sum of any length, with the format and the entropy range left as parameters, followed by a three-step bfloat16 sum with 16 entropy bits per rounding:

```lean standalone
import FloatLib.Tactic.Roundoff.Stochastic
import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Policy.StochasticSupport

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model.Policy
open FloatLib.Numerics.Quantization.Stochastic

roundoff stochastic theorem fresh_sum :=
  fun (fmt : FloatFormat) (M : ℕ) (hM : 0 < M) (xs : ℕ → ℚ) (n : ℕ) ↦
    roundedSum (binaryRounder fmt M) xs 0 n

#check fresh_sum_mean
#check fresh_sum_second
#check fresh_sum_tail
#check fresh_sum_confidence

open MeasureTheory

private abbrev rounder := binaryRounder FloatFormat.bfloat16 65536
private abbrev support := binarySupport FloatFormat.bfloat16 65536

private def terms (k : ℕ) : ℚ := [129 / 128, 3 / 2, 131 / 128].getD k 0

private theorem terms_safe : SumSafe rounder terms 0 3 :=
  support.sum_safe terms 0 3 (by decide +kernel)

example :
    (∫ h, (roundedSum rounder terms 0 3 h : ℝ)
      ∂historyLaw (wordLaw 65536 (by decide)) 3) =
      ((0 : ℚ) : ℝ) + ∑ k ∈ Finset.range 3, (terms k : ℝ) :=
  fresh_sum_mean FloatFormat.bfloat16 65536 (by decide) terms 3 terms_safe

/-- The same sum with a number for its budget. -/
example :
    Certificate (historyLaw (wordLaw 65536 (by decide)) 3)
      (fun h ↦ (roundedSum rounder terms 0 3 h : ℝ))
      (((0 : ℚ) : ℝ) + ∑ k ∈ Finset.range 3, (terms k : ℝ))
      (Real.toNNReal ((3 / 16384 : ℚ) : ℝ)) :=
  support.sum_certificate (binaryRounder_law _ _ _) terms 0 3
    (fun _ ↦ 1 / 16384) (3 / 16384)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
```

We get four theorems about the actual rational output of `roundedSum` under `historyLaw (wordLaw M hM) n`, where each history supplies one independent, uniform word per addition. `fresh_sum_mean` equates the expected output with the exact sum. Its three siblings bound the centered second moment, the tail probability and the confidence radius. All four keep the premise `SumSafe`, which asks for the local admissibility condition at every reachable step and history.

For a concrete loop we need not prove `SumSafe` by hand. `binarySupport` lists two outputs that cover every draw of each rounding, the outputs at entropy zero and at the aligned denominator minus one (with fewer entropy words than that denominator, one of them can be unreachable), `Rounder.Support.sum_safe` turns a kernel check of the listed accumulators into `SumSafe` for every history, and `Rounder.Support.sum_certificate` returns the certificate with a rational budget. That is the second half of the example.

### Error growth in a long sum

A step's rounding cell can depend on every earlier rounding, so its error need not be independent of the earlier errors. Fresh entropy and the law of one rounding are enough anyway: the cross terms vanish after conditioning on the history so far. If every reachable cell at step $k$ has width at most $g_k$, put $C=\sum_k g_k^2/4$. Then the centered error $E$ satisfies

$$
\mathbb E[E]=0,\qquad \mathbb E[E^2]\le C,\qquad
\Pr(|E|\ge\varepsilon)\le 2\exp\!\left(-\frac{\varepsilon^2}{2C}\right)
$$

for $C>0$ and $\varepsilon\ge0$, so $\sqrt{2C\log(2/\delta)}$ is a confidence radius for $0<\delta<1$. In the example the additions have cells of width at most $1/64$, so $C\le 3/16384$. When $C=0$ the error is zero almost surely.

`roundedDot` spends fresh entropy on each product and each addition, and `roundedAffine` includes the bias addition. One command handles all of these loops and the wrappers around them, matrix entries and local `let` definitions included, `Rounder.Support.safe` gives the safety premise of `dot_certificate_auto`, and `Rounder.Support.affine_certificate` gives a certificate of a rounded affine map with a rational budget. A law we supply as a hypothesis is used also when its type states it through an abbreviation.

Two limits. What the command proves comes from the loop and the rounder's law, so it doesn't prove that an external random-number generator supplies independent uniform words. And nonlinear layers need further reasoning, because a mean-zero input error does not give a mean-zero error after a ReLU. Our [network results](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Numerics/Quantization/Stochastic/Network.lean) propagate bounds that account for uncertain activation signs instead.

## From interval enclosures to a universal proof

A finite family of enclosures suffices when their input intervals cover the entire domain.
[[FloatLib.Numerics.Interval.Expr]] writes an expression down as data, with constants, numbered
variables and operations, and its executable evaluator takes a backend, the code that computes
endpoints, and an interval for each variable. [[FloatLib.Numerics.Interval.Expr.containsReal_eval?]]
proves that a successful evaluation contains the expression's value at every real assignment in
those input intervals, and every backend supplies the same
[[FloatLib.Numerics.Interval.Backend.Sound]] contract.

For a goal $a\le b$, the checker encloses $a-b$ and asks whether its upper endpoint is nonpositive,
or strictly negative for a strict goal, and [[FloatLib.Numerics.Interval.Expr.check_sound]] carries
the enclosure theorem through subdivision. The tactic runs this check with one more rule in the
evaluation: a product with a factor that is exactly zero needs no enclosure of the other factor
(`Expr.evalZero?`, and [[FloatLib.Numerics.Interval.Expr.checkZero_sound]] is the theorem for it).
The tactic proves its translation of the Lean expression
and builds the input membership proof from the hypotheses. Then it hands the closed Boolean check to
the kernel checker of `float_decide`, which rewrites it with the `@[kernel_optimize]` rules and has
the kernel run the yes-or-no test itself
([chapter 13](#/chapter/proof-by-computation/reusing-the-rewrite-rules) has the details). Lean checks
the resulting proof term.

This is *proof by reflection*, named for reflecting the goal into data a program can compute with.
We prove the calculator correct once, and from then on every yes it gives is a proof. Rocq's Interval
package (Rocq is the proof assistant once called Coq) takes the same broad approach and also
provides automatic differentiation, Taylor models, integration and root enclosures [@rocqInterval].
Our Taylor approximations bound individual function calls, not a complete expression.

## Executable interval evaluation

The evaluator inside `interval` is ordinary executable code, so we can run it and look at the
enclosures. This call encloses $x^2/2$ on $[-1,1]$ using exact rational endpoints. We can inspect the endpoints in Lean.

```lean
open FloatLib.Numerics

def halfSquare : Interval.Expr :=
  .binary .div (.unary (.pow 2) (.var 0)) (.const 2)

#eval halfSquare.eval? (Interval.Backend.rational {})
  (fun _ => some ⟨-1, 1⟩) == some ⟨0, 1 / 2⟩
-- true
```

Squaring knows its two factors are the same number, so its lower bound is zero even though the input
crosses zero. `#eval` shows the result, and the containment theorem is what lets a proof use it. An
`Interval.Expr` can also be built with ordinary `+` and `*`, with endpoints and rounding from the
backend we pass to `eval?`:

```lean
open FloatLib.Numerics.Interval

def polynomial : Expr :=
  Expr.var 0 * Expr.var 0 + Expr.const (1 / 2)

example : polynomial.eval? (Backend.rational {}) (fun _ => some ⟨1, 2⟩) =
    some ⟨3 / 2, 9 / 2⟩ := by decide +kernel
```

On $[1,2]$ the polynomial's enclosure is $[3/2,9/2]$, its values at the two endpoints, and
`decide +kernel` checks that inside Lean.

## Choice of endpoint format

So far we have used exact rational endpoints. We can run the same interval evaluator with other endpoint formats. The table gives the available choices.

| Backend | Endpoint calculation |
| --- | --- |
| `Backend.rational` | Exact rational arithmetic for algebraic operations; certified rational enclosures for elementary functions. |
| `Backend.binaryGrid` | Integer arithmetic on a chosen binary grid; elementary bounds are rounded outward onto that grid. |
| `Backend.binaryGridWith` | The same with any table of elementary enclosures that contain their values, such as `gridElementaryBounds?`. |
| `Backend.ofRounding` | Any endpoint representation with a proved rational outward-rounding contract. |
| `Backend.ofRoundings` | One such rounding each for the algebraic operations, the quotients and the elementary functions, with a table of elementary enclosures. |

On the binary grid of `Backend.binaryGrid`, elementary functions use rational enclosures internally,
so the cost depends on how algebraic an expression is, how big its endpoints are and the requested
degree. With `gridElementaryBounds?` the exponential, the logarithm and the hyperbolic functions
run on binary-grid kernels instead, and their cost follows the grid's bits and the size of the
result.

Here's a function that encloses two rational inputs, adds their intervals and decodes the answer.
[[FloatLib.Numerics.Interval]] lets us choose the representation `α` of `Interval α` without fixing
a radix (the base, two or ten) or assuming infinities exist. So the same function handles decimal32,
an IEEE decimal format, and posit8, a small format from the posit family (an alternative to IEEE
floats). In decimal32, $1/10+1/5$ gives the exact interval $[3/10, 3/10]$, because all three numbers
are short decimals, and in posit8 $1+2$ gives $[3,3]$:

```lean standalone
import FloatLib

open FloatLib

def enclosedSum? {α : Type} (R : Numerics.OutwardRounding α ℚ)
    (x y : ℚ) : Option (ℚ × ℚ) := do
  let a ← R.enclose? x
  let b ← R.enclose? y
  let result ← Numerics.Interval.add? R a b
  let lo ← R.decode result.lo
  let hi ← R.decode result.hi
  pure (lo, hi)

def decimalRounder :=
  Floats.Formats.DecimalInterchange.intervalRounding .decimal32 .bid

def positRounder : Numerics.OutwardRounding Floats.Posit8 ℚ :=
  Floats.ExecFloat.Posit.intervalRounding

#eval enclosedSum? decimalRounder (1 / 10) (1 / 5) == some (3 / 10, 3 / 10)
-- true

#eval enclosedSum? positRounder 1 2 == some (3, 3)
-- true
```

Arithmetic goes through [[FloatLib.Numerics.OutwardRounding]], a decoder plus a function that tries
to enclose an exact scalar, so the interval proofs aren't tied to rationals or binary floats. To
change the format, swap the rounder: `.dpd` (densely packed decimal) instead of `.bid` (binary
integer decimal) picks the other IEEE decimal encoding, and a custom endpoint type needs its own
`OutwardRounding` implementation and proof.

Interval operations that take an `OutwardRounding` return `Option`. The enclosure theorems apply
when a call returns `some`. For example, `Interval.hull?` rejects reversed
bounds, `Interval.intersect?` rejects disjoint intervals, and division rejects
a denominator interval containing zero, even at an endpoint. If an exact result exceeds the largest
posit, rounding the upper endpoint returns `none`: clamping it to the largest posit would leave the
result outside the interval. The
[binary-specific API in the getting-started chapter](#/chapter/using-the-library/interval-arithmetic)
supports infinite endpoints and keeps its whole-range fallback.

The enclosed real value need not be rational or representable in the endpoint format.
[[FloatLib.Numerics.Interval.ContainsReal]] reads the finite bounds in $\mathbb{R}$, and
[[FloatLib.Numerics.Interval.containsReal_mul?]] proves that a successful interval multiplication
encloses the product of any two real members, representable in the endpoint format or not. The
`interval` tactic builds on these contracts.

### Evaluating an expression in another format

For a custom format, [[FloatLib.Numerics.Interval.Backend.ofRounding_sound]] gets the expression
contract from its `OutwardRounding` proof. FloatLib's binary, decimal and posit rounders, like the
two in [the sum above](#/chapter/proving-numerical-bounds/choice-of-endpoint-format), plug in the
same way, here decimal32 in its BID encoding:

```lean
def decimalBackend :=
  Interval.Backend.ofRounding
    (FloatLib.Floats.Formats.DecimalInterchange.intervalRounding .decimal32 .bid)

#eval (do
  let inputs ← Interval.Box.enclose? [⟨-1, 1⟩] decimalBackend
  let result ← halfSquare.eval? decimalBackend (fun i => inputs[i]?)
  let lo ← decimalBackend.decode result.lo
  let hi ← decimalBackend.decode result.hi
  pure (lo, hi)) == some (0, 1 / 2)
-- true
```

We get the same $[0,1/2]$ as with rational endpoints. A finite format that can't enclose an output
endpoint returns `none`. Any representation can supply the same contract without changing the
expression language or its proof. A custom endpoint format can use the same evaluator once its
outward-rounding contract has been proved. If we have an endpoint format we want to use,
we can connect it through this contract :)

### Per-operation rounding policies

One rounding for every operation isn't always the best trade. Exact rationals never round, but
their denominators can grow with every product. A binary grid keeps the endpoints short, but on a
fixed grid a small positive quotient can get a lower end of zero. So `Backend.ofRoundings` takes
three roundings on one endpoint type: one for the algebraic operations, one for reciprocals and
quotients, and one for the elementary functions, plus a table of elementary enclosures.
[[FloatLib.Numerics.Interval.Backend.ofRoundings_sound]] proves the expression contract when the
three decode endpoints alike and the table's enclosures are sound. `Backend.ofRounding` is the
case of one rounding with the table that `interval` uses.

`RationalInterval` is another name for `Interval ℚ`. Construct one with `⟨lo, hi⟩` or
`Interval.mk lo hi`, and read its endpoints with `.lo` and `.hi`. Its eliminators and instances
come from `Interval`. With [[FloatLib.Numerics.OutwardRounding.exact]], the input $1/3$ gives the
point interval $[1/3,1/3]$. No integer divided by a power of two equals
$1/3$, so rounding it onto a binary grid gives a wider interval. If `I : RationalInterval`,
`I.Contains x` says its rational endpoints bracket the real number `x`. For an endpoint literal,
write `RationalInterval.Contains ⟨a, b⟩ x`: Lean can otherwise select the generic
`Interval.Contains`, which also takes an endpoint decoder.

For rational endpoints we have three roundings onto binary grids. `OutwardRounding.grid bits`
rounds to multiples of $2^{-\mathrm{bits}}$, `OutwardRounding.relative bits` keeps about `bits`
significant bits, and `OutwardRounding.quotient bits` keeps `bits` fractional bits plus one more
for each bit by which a denominator is longer than its numerator. Here's what the first and the
last do to $1/10^{30}$:

```lean
def tinyQuotient : Expr := .binary .div (.const 1) (.const (10 ^ 30))

def fixedGrid : Backend ℚ :=
  Backend.ofRoundings (.grid 32) (.grid 32) (.grid 32) (Backend.elementaryWith {})

def scaledQuotients : Backend ℚ :=
  Backend.ofRoundings (.grid 32) (.quotient 32) (.grid 32) (Backend.elementaryWith {})

#eval (tinyQuotient.eval? fixedGrid fun _ => none).map (·.lo) == some 0
-- true

#eval (tinyQuotient.eval? scaledQuotients fun _ => none).map (fun I => decide (0 < I.lo)) ==
  some true
-- true
```

On the fixed grid the lower end of the quotient drops to zero, so a later division by it would
fail. The grid for quotients gives it $32 + 99 = 131$ fractional bits, because $10^{30}$ is 99 bits
longer than $1$, and the lower end stays positive. `dyadicHull`, `relativeHull` and `quotientHull`
are the same three roundings on whole intervals, with containment theorems such as
[[FloatLib.Numerics.Interval.containsReal_quotientHull]].

If we want rational endpoints with no rounding at all, `Interval.Exact` has the exact operations.
They never round and never fail, so we get an interval back instead of an `Option`, and their
endpoints are `simp` lemmas in ordinary notation, so a proof can work with them without unfolding
the kernel definitions. The product of $[-1,2]$ and $[3,4]$ is the least and the greatest of the
four corner products $-3$, $-4$, $6$ and $8$:

```lean
#eval Exact.mul ⟨-1, 2⟩ ⟨3, 4⟩
-- { lo := -4, hi := 8 }
```

Never failing has a price outside an operation's contract. `Exact.div ⟨1, 1⟩ ⟨-1, 1⟩` still
returns $[-1,1]$, which misses $1/(1/2) = 2$, so the containment theorems carry the conditions
instead. [[FloatLib.Numerics.Interval.Exact.containsReal_mul]] holds for all real members of the
two intervals, while `Exact.containsReal_div` asks for a denominator strictly on one side of zero.

### Choice of elementary enclosures

`Backend.elementaryWith` is one table of enclosures for the elementary functions built into
`Expr`, and its settings say how each one is computed: a degree for each family of functions, the
bits of the square-root grid, and three switches. `sharpTrig := some bits` rounds the sine and
cosine midpoint bounds outward before narrowing them with endpoint values on monotone panels.
On a coarse grid the result can be wider than the unrounded bound: at zero fractional bits the
sine of $[1,1]$ gets $[0,1]$. Tangent tries the quotient of the sharp enclosures and falls back
to the unrounded bound if the cosine enclosure contains zero. `total := true` selects the total
functions outside their usual domains, and `gridExpLog := some bits` computes the exponential
and the logarithm with the binary-grid kernels, and the hyperbolic sine, cosine and tangent from
that exponential.

Take sine on $[0,1]$, whose true range is $[0,\sin 1]$, about $[0,0.8415]$. The bound that
`interval` uses is the value at the midpoint widened by the half-width, $\sin(1/2) \pm 1/2$, or
about $[-0.0206,0.9795]$, so it dips a little below zero. Sine increases on $[0,1]$, so the sharp
enclosure uses its values at the two ends instead:

```lean
#eval (Backend.elementaryWith {} .sin ⟨0, 1⟩).map (fun I => decide (I.lo < 0)) == some true
-- true

#eval (Backend.elementaryWith { sharpTrig := some 64 } .sin ⟨0, 1⟩).map (·.lo) == some 0
-- true
```

Mathlib defines the square root, the logarithm, the arcsine and the arccosine at every real
number. `Real.sqrt` is zero below zero, `Real.log x` is `Real.log |x|`, and the arcsine and the
arccosine are constant outside $[-1,1]$. So a goal can mention $\sqrt{x}$ on an interval that dips
below zero, and the usual enclosures refuse it. With `total := true` they follow Mathlib, and the
square root of $[-1,4]$ comes out as exactly $[0,2]$:

```lean
#eval Backend.elementaryWith {} .sqrt ⟨-1, 4⟩
-- none

#eval Backend.elementaryWith { total := true } .sqrt ⟨-1, 4⟩ == some ⟨0, 2⟩
-- true
```

The logarithm of $[-3,-1]$ is then that of $[1,3]$, and only an interval that contains zero and
another point still gets no logarithm, since it's unbounded below there. That's with `gridExpLog`
off: the grid logarithm needs a positive interval whatever `total` says, even for $[0,0]$.

[[FloatLib.Numerics.Interval.Backend.containsReal_elementaryWith]] proves every enclosure of the
table, whatever the settings. `Backend.elementaryBounds? config`, the table `interval` uses, is
this one with the three switches off and the degree and the precision of `config`. At the default
configuration those are the default settings `{}`.

### Constants and real powers

The constants of an `Expr` are rational, so $\pi$ and $x^y$ come in as calls. So does $e$:
written as $\exp 1$ it would get the degree of the exponential, and as a call its accuracy follows
the configured precision, like that of $\pi$. `Backend.Standard.extensions` is a table of the
three, $\pi$ as call 0, $x^y$ as call 1 and $e$ as call 2, and `withExtensions` gives it to any
backend in place of the backend's own calls. At the default 64 bits the rational enclosure of
$\pi$ is narrower than $2^{-64}$ before the backend rounds it, and the real power needs a base
interval with a positive lower end. Here are $2\pi$ and $2^{1/2}$:

```lean
def twoPi : Expr := .binary .mul (.const 2) (.call 0 [])

def rootTwo : Expr := .call 1 [.const 2, .const (1 / 2)]

def withStandardCalls : Backend ℚ :=
  (Backend.rational {}).withExtensions {} Backend.Standard.extensions

#eval (twoPi.eval? withStandardCalls fun _ => none).map
    (fun I => decide (6.283 < I.lo ∧ I.hi < 6.284)) == some true
-- true

#eval (rootTwo.eval? withStandardCalls fun _ => none).map
    (fun I => decide (1.4142 < I.lo ∧ I.hi < 1.4143)) == some true
-- true
```

[[FloatLib.Numerics.Interval.Backend.Standard.extensions_sound]] proves the three calls, and
`Backend.withExtensions_sound` turns that into the contract of the extended backend for the call
table `Standard.functions`, whenever the backend we started from is sound. None of this needs a
tactic, so an evaluator built on these theorems doesn't load `interval`.

### Diagnosing an unsuccessful evaluation

When an evaluation gives `none`, it doesn't say why. `Expr.diagnose` runs the evaluation that
`interval` uses, `Expr.evalZero?` with its zero rule, and keeps the reason: a variable with no
interval, or the first operation that the backend rejected, together with the enclosures of its
operands. Dividing by $x$ on $[-1,1]$ stops at the quotient:

```lean
def oneOverX : Expr := .binary .div (.const 1) (.var 0)

#eval oneOverX.diagnose (Backend.rational {}) (fun _ => some ⟨-1, 1⟩) ==
  .failure (.rejected oneOverX [⟨1, 1⟩, ⟨-1, 1⟩])
-- true
```

A diagnosis succeeds exactly when the evaluation with the zero rule does, with the same
enclosure ([[FloatLib.Numerics.Interval.Expr.diagnose_eq_success_iff]]). If an end of an
operand's enclosure doesn't decode, such as an infinity of a float format, it says so instead.
When `interval` fails because an operation has no enclosure on a box, it builds its message from
the same diagnosis.

### Repeated variables and dependency

Back to $x(1-x)$ on $[0,1]$ from the start of the chapter. Interval arithmetic forgets that the
two occurrences of $x$ are the same number, so it encloses $x(1-x)$ in $[0,1]$, four times as wide
as the true range $[0,1/4]$. Affine arithmetic [@andradeCombaStolfi1994] writes each variable as
its midpoint plus its radius times a noise symbol $\varepsilon$ in $[-1,1]$, so that $x - x$ comes
out as exactly zero. `Enclosure.Affine.Expr.affineRange?` does this for the polynomial part of the
language: constants, variables, negation, sums, differences, products, natural powers and fused
multiply-adds.

```lean
def bump : Expr := .binary .mul (.var 0) (.binary .sub (.const 1) (.var 0))

#eval bump.eval? (Backend.rational {}) (fun _ => some ⟨0, 1⟩) == some ⟨0, 1⟩
-- true

#eval Enclosure.Affine.Expr.affineRange? bump [⟨0, 1⟩] == some ⟨0, 1 / 4⟩
-- true
```

A product keeps its constant and linear terms exact and puts the rest into an interval
remainder, so the range isn't always this tight.
[[FloatLib.Numerics.Enclosure.Affine.Expr.containsReal_affineRange?]] proves that the range
contains the value of the expression at every point of the box.

## Polynomial bounds on the unit circle

Some bounds are about a function of an angle. Take

$$p(u) = \tfrac12 + \cos u + \tfrac12 \cos 2u.$$

Is $p(u) \ge -1/4$ for every real $u$? Cutting $[0, 2\pi]$ into pieces gets expensive as the
number of terms grows or the bound gets tighter. But $p$ is described completely by its three
coefficients, and `interval` notices that. When a goal bounds a series over
its whole domain, `∀ u : ℝ, …` here, it works with the coefficients before it tries any box:

```lean
open Finset in
example : ∀ u : ℝ,
    -1/4 ≤ ∑ k ∈ range 3, (([1/2, 1, 1/2] : List ℚ).getD k 0 : ℝ) * Real.cos (k * u) := by
  interval (lower := [1, 1, 1])
```

The list `[1, 1, 1]` is a *certificate*, the evidence the proof is built from. Write $z = e^{iu}$
for the point on the unit circle. Since $\cos 2u = 2\cos^2 u - 1$, we have
$p(u) = (\cos u + \tfrac12)^2 - \tfrac14$. And $1 + z + z^2 = z(z^{-1} + 1 + z) = z(1 + 2\cos u)$,
so $(\cos u + \tfrac12)^2 = |1 + z + z^2|^2/4$. That makes $p + \tfrac14 = |h(z)|^2/4$ for the
polynomial $h(z) = 1 + z + z^2$, whose coefficients are the certificate. A square is never
negative, so $p \ge -1/4$ everywhere, with equality where $\cos u = -1/2$. The goal may be written
in any order, as long as it is a sum of such blocks and monomials: the same certificate proves
`∀ u : ℝ, -1/4 ≤ 1/2 + Real.cos u + Real.cos (2 * u) / 2`.

That is the general shape. To prove $p \ge \mathrm{lo}$, the certificate is a polynomial $h$ with
integer coefficients such that $p - \mathrm{lo} - c\,|h|^2$, for a scale $c > 0$ that the tactic
finds, is a trigonometric polynomial whose constant coefficient is at least the sum of the
absolute values of its other coefficients. Such a remainder can't go negative, because
$|e^{iku}| = 1$. A trigonometric polynomial that is nonnegative everywhere is always a square
$|h|^2$, which is the Fejér-Riesz theorem [@fejer1916] [@riesz1916], so a certificate exists for
every lower bound below the minimum. It only has to be found.

Without a certificate, `interval` uses the bound the coefficients give on their own: the constant
term, plus or minus the sum of the absolute values of the others. Here it proves
$|2\sin u - \sin 2u| \le 3$, and needs nothing else:

```lean
example : ∀ u : ℝ,
    |∑ k ∈ Finset.range 3, (([0, 2, -1] : List ℚ).getD k 0 : ℝ) * Real.sin (k * u)| ≤ 3 := by
  interval
```

That bound is fully automatic but often loose: for $p$ it only gives $1/2 - 3/2 = -1$ in place of
$-1/4$. `(lower := h)` and `(upper := h)` give sharp bounds on either side, and both together a
sharp bound on $|p|$. With sine terms the factor needs complex coefficients, given as a pair of
rows for its real and imaginary parts. For instance $1 + \sin u = |1 - iz|^2/2$, so the factor
$1 - iz$ proves that $1 + \sin u \ge 0$:

```lean
example : ∀ u : ℝ, 0 ≤ 1 + Real.sin u := by
  interval (lower := ([1, 0], [0, -1]))
```

### Intervals on the complex unit circle

Chebyshev series work, because the Chebyshev polynomials satisfy $T_k(\cos u) = \cos ku$. The same
certificate proves the same minimum on $[-1, 1]$, and the tactic accepts any point that `linarith`
can place in $[-1, 1]$, such as $(x - 4)/2$ for $x \in [2, 6]$:

```lean
example : ∀ x ∈ Set.Icc (-1 : ℝ) 1, -1/4 ≤
    ∑ k ∈ Finset.range 3, (([1/2, 1, 1/2] : List ℚ).getD k 0 : ℝ) *
      (Polynomial.Chebyshev.T ℝ k).eval x := by
  interval (lower := [1, 1, 1])
```

A polynomial in the power basis works on an interval $[\mathrm{lo}, \mathrm{hi}]$ with rational endpoints. Put
$x = m + r\cos u$, with the midpoint $m$ and the radius $r$: then $p(x)$ is a cosine polynomial of
the same degree, and the kernel builds its coefficients itself, with Horner's rule on packed rows
[@horner1819]. This substitution relates power polynomials on an interval to cosine polynomials,
as in Chebyshev approximation [@trefethen2013]. Packed integer arithmetic computes the transformed
coefficients. On $[0, 1]$,
$x^2 - x = \cos(2u)/8 - 1/8$, so the coefficients alone give the exact minimum:

```lean
example : ∀ x ∈ Set.Icc (0 : ℝ) 1, -1/4 ≤ x ^ 2 - x := by
  interval
```

If the coefficient method does not prove an interval bound, the tactic tries subdivision. On the unit circle of
$\mathbb{C}$, `interval` bounds the norm of a polynomial with Gaussian rational coefficients, from
above or from below, by the same checks on $|p|^2$:

```lean
example : ∀ z : ℂ, ‖z‖ = 1 → 1 ≤ ‖2 + z‖ := by
  interval
```

### Checking a certificate in the kernel

Every check ends in Lean's kernel. The kernel computes fifteen operations on natural-number
literals with the GMP library, among them addition, multiplication, division, remainder, the
bitwise operations and the shifts, and it interprets everything else one small step at a time. A
check that walks a list costs tens of microseconds per entry, while one multiplication of two
numbers with a million bits takes a few milliseconds. So FloatLib keeps a whole list of integers
in one natural number, a *packed row*, with one integer per *lane* of $w$ bits. The row
$[1, -2, 3]$ in lanes of 8 bits stores $x + 128$ in each lane, so it is the number
$129 + 126 \cdot 256 + 131 \cdot 256^2 = 8617601$, and it stands for the integer
$1 - 2 \cdot 256 + 3 \cdot 256^2 = 196097$.

Integers multiply the way rows do. The row $[4, -5]$ stands for $4 - 5 \cdot 256 = -1276$, and
$196097 \cdot (-1276)$ is the integer of $[4, -13, 22, -15]$, the coefficients of
$(1 - 2z + 3z^2)(4 - 5z)$, because every coefficient of the product fits its lane. This is
Kronecker substitution [@kronecker1882] [@harvey2009]: one big multiplication computes the whole
product. Here the
kernel checks it:

```lean
open FloatLib.Numerics.Packed in
example :
    entries 8 4 (ofInt 8 4 (toInt 8 3 (pack 8 [1, -2, 3]) * toInt 8 2 (pack 8 [4, -5]))) =
      [4, -13, 22, -15] := by
  decide +kernel
```

Since $2^w \equiv 1$ modulo $2^w - 1$, one remainder adds up all the lanes of
a row, and two of them, with masks that pick out the positive and the negative entries, give the
$\ell^1$ norm. For example, in base $2^8$, the lanes $3, 1, 4$ encode
$3 + 1 \cdot 256 + 4 \cdot 256^2 = 262403$, and
$262403 \bmod 255 = 8 = 3 + 1 + 4$. HAKMEM counts the bits of a word the same way, with a remainder
modulo $63$ [@beelerHakmem1972].

A range check is one addition, one bitwise conjunction and one comparison. So a sum-of-squares
check on a polynomial with $n$ coefficients is one product, $h$ times its reverse, which is $|h|^2$
on the circle, then one subtraction, one lane read and one $\ell^1$ norm, plus the range checks
that rule out a lane overflowing. A complex factor $p + iq$ adds three more products and one more
reversal. `Packed.sosCheck_sound` says what a passing check means for the lists of integers, and
`Coeff.laurent_sosCheck` turns it into the inequality on the circle.

The [`row_bound` example](https://github.com/lean-dojo/FloatLib/blob/main/tests/FloatLibTests/Tactic/Interval/Coeff.lean)
uses 200 integer cosine coefficients below $2^{80}$. Its certificates prove an absolute bound of
$4.7255286 \cdot 10^{24}$. That is within $4 \cdot 10^{-7}$ of the estimated maximum in relative
terms; summing the absolute coefficients gives a bound 3.45 times the estimated maximum.

### Construction of certificates

We can use any program to find the candidate, since Lean checks its certificate. FloatLib ships
`scripts/coeff_cert.py`, which factors $p - \mathrm{lo} - \eta$, for a small slack $\eta$, from
its roots, rounds the factor to Gaussian integers, and checks the result in exact arithmetic before
it writes it. It reads coefficients as integers, fractions, decimals or the bit patterns of IEEE
values, and `--sin`, `--interval lo hi` and `--laurent` select the other families:

```bash
python3 scripts/coeff_cert.py coefficients.txt --abs auto --slack 1e-7 -o bound
```

This writes `bound_lower.txt` and `bound_upper.txt`, one integer per line, and a second file for
the imaginary part when the factor has one, and prints the bound it certified and the option to
use. `interval (lower := "bound_lower.txt") (upper := "bound_upper.txt")` reads the files from the
directory of the Lean source. For the 200-coefficient polynomial above, the script takes about 6 s
with python-flint [@pythonFlint] and 41 s with mpmath alone. If the certificate is wrong, or the
bound is false, the kernel's check fails and so does the proof.

### Floating-point coefficients

Coefficients often come out of a numerical program. FloatLib formats with an exact rational meaning
decode to that rational exactly, so a list of finite binary32, binary64, posit or fixed-point
values is a list of rationals, and `interval` reads the decoded values itself:

```lean
open FloatLib.Floats in
def floatCoefficients : List Binary32 := [0.5, 1, 0.5]

open FloatLib.Floats.ExecFloat.Packed in
def floatValues : List ℚ := finiteValues floatCoefficients

example : ∀ u : ℝ,
    -1/4 ≤ ∑ k ∈ Finset.range 3, (floatValues.getD k 0 : ℝ) * Real.cos (k * u) := by
  interval (lower := [1, 1, 1])
```

`values` lists the exact value of each lane, `none` for an infinity or a NaN. `finiteValues`
lists them as rationals and takes a proof that no lane is `none`, which `decide +kernel` finds by
decoding the values, so a list with an infinity or a NaN, which has no rational value, is refused
where it is defined. The kernel decodes the values again while it checks the link, at about 2 ms
per binary64 value. A bound with a tiny power of two is read exactly too, such as $1 - 2^{-1020}$
next to binary64 data around $2^{-1074}$: `interval` evaluates powers of numerals up to the
exponent $2^{20}$, past Lean's default `exponentiation.threshold` of 256. For certificates
written by hand, `packed_values r (width := w) := xs` brings a list of values in as one packed row
at their common denominator, together with a theorem `r.link` that the kernel checked once. The
binary32 values $1.5$, $-0.25$ and $3$, for example, become the row $[6, -1, 12]$ over the
denominator $4$.

### Reciprocal and inverse square root

A function like $1/(2 + \cos u)$ is not a polynomial, and its coefficients never end. FloatLib
handles it *a posteriori*, the standard move of verification methods [@rump2010]. An untrusted
program supplies an approximation $v$, and the kernel computes the *defect* $1 - vf$ exactly, as a
finite row, and its $\ell^1$ norm $\delta$. The functions $\sum_n c_n e^{inu}$ with
$\sum_n |c_n| < \infty$ form a Banach algebra, the Wiener algebra [@wiener1932], `Coeff.Wiener`,
whose product is the convolution of the coefficients, so the Neumann series gives
`Coeff.inv_of_defect`: if $\delta < 1$, then $f$ is invertible and
$\|f^{-1} - v\| \le \|v\|\,\delta/(1 - \delta)$. The norm bounds the function, so this bounds
$|1/f(u) - v(u)|$ at every $u$. This use of the Wiener algebra follows PlasmaLean
[@plasmaLean], which constructs the same ring for its plasma-physics certificates.

Here is the smallest example. For $f = 2 + \cos u$, which is the row $[1, 4, 1]$ over $2$, take
$v = [-2, 7, -2]/12$. Then $vf = [-2, -1, 24, -1, -2]/24$, so $\delta = 6/24 = 1/4$, which is one
product and one $\ell^1$ norm in the kernel:

```lean
open FloatLib.Numerics.Packed in
example : absSum 16 5 (shift 16 2 24 - toInt 16 3 (pack 16 [-2, 7, -2]) *
    toInt 16 3 (pack 16 [1, 4, 1])) = 6 := by
  decide +kernel
```

With $\|v\| = 11/12$, `inv_of_defect` gives
$|1/(2 + \cos u) - v(u)| \le (11/12)(1/4)/(3/4) = 11/36$ for every $u$. A longer $v$, with 25
coefficients at $2^{-40}$, brings the error down to $1.003 \cdot 10^{-7}$. The binomial series of
$(1 - t)^{-1/2}$, whose coefficients are all positive, does the same for inverse square roots
(`Coeff.invSqrt_of_defect` and `Coeff.Wiener.eval_invSqrt_of_defect`). From a defect of
$1.6 \cdot 10^{-10}$, the test suite proves $|1/\sqrt{2 + \cos u} - g(u)| \le 8 \cdot 10^{-11}$ for
a cosine polynomial $g$ with 33 coefficients. These are theorems we apply explicitly, because
`interval` doesn't read inverses of series yet.

### Scope of the polynomial bound

`interval` proves the goal as stated, for every real $u$, every $x$ in the interval or every $z$ on
the unit circle, with no sampling. The coefficients are exact rationals, so a float coefficient
means its exact decoded value, not a nearby decimal, and the bound has to be a term that `norm_num`
evaluates to a rational. The kernel checks the link between the coefficients of the goal and their
packed rows, the range of every lane and one sum-of-squares check per side. The tactic then applies
`Coeff.trig_sos`, `Coeff.power_sos` or `Coeff.norm_sos`, one of the four bound lemmas such as
`Coeff.bound_le_of_sos`, and for a Chebyshev series `Coeff.forall_Icc_chebyshev`. All of them depend
only on Lean's three standard axioms. The goal's polynomial side is read as a sum of rational
multiples of blocks, monomials and constants, so products of polynomials and inverses aren't read.
