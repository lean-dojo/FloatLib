---
number: "16"
slug: external-validation
title: "External validation"
summary: "Independent comparisons of FloatLib arithmetic, from exhaustive small-format tests to the analysis of individual discrepancies."
---

<a id="why-does-a-proved-library-need-testing"></a>

Halving the smallest positive binary32 subnormal rounds to zero in nearest-even mode. IEEE 754 also calls for the underflow and inexact flags. Our refinement proof tells us that the implementation follows our specification. Would an independent implementation agree on all three observations?

The width of the format determines how we look for disagreements. For binary16 we can enumerate operand pairs. For binary64 we select inputs close to rounding boundaries. The disagreements with SoftPosit and MPFX show how a single input can reveal which rounding step accounts for a discrepancy.

## Independent reference implementations

For IEEE arithmetic we compare FloatLib with Berkeley SoftFloat and its test program TestFloat, and with MPFR [@fousseMpfr2007], a C library for correctly rounded arithmetic at arbitrary precision. For posits we use SoftPosit. MPFX gives us a comparison for narrow binary formats simulated in wider ones.

Published value tables give us a reference for decoding. For example, the IEEE P3109 working group's tables list the number each bit pattern represents. We also compare with other verified libraries, including Flocq, FloatSpec, FLoPS and TensorLib. Where we compare with hardware, the result depends on the compiler and the floating-point settings of that run.

## Exhaustive validation

How large is an exhaustive comparison? With $2^{16}=65,536$ possible words for each operand, we have $2^{32}$ ordered pairs, about four billion. At this width we can enumerate them all. Binary16 is IEEE's 16-bit format, and bfloat16 is the 16-bit machine-learning format with binary32's exponent range. We ran every binary16 and bfloat16 addition, subtraction, multiplication and division on all of these pairs, in each of the four rounding directions (nearest-even, up, down and toward zero), plus every binary32 square root.

Across 154,618,822,656 cases, the reference and FloatLib agreed on all five exception flags (invalid, divide by zero, overflow, underflow and inexact). Non-NaN results matched bit for bit. For a NaN result we checked that the reference also returned a NaN. SoftFloat supplied the binary16 and binary32 reference values and flags. For bfloat16 we used MPFR with the format's precision and exponent range, after checking that method against SoftFloat on every binary16 pair.

In nearest-even mode each case also compared two parts of FloatLib: the planner's kernel, the fast word-level code chosen to run the operation, and the model, FloatLib's arithmetic written once for every format. Two certified functions, `ExecFloat.Binary.Certified.expm1` and `logp1`, got an exhaustive binary32 run too. Every result they returned on all $2^{32}$ binary32 inputs and on CORE-MATH's binary64 worst cases, the hardest inputs to round, was MPFR's correctly rounded value.

Runs like these are the exception, since a binary32 operation already has $2^{64}$ operand pairs, far too many to try. Besides them, every input was tried for SoftPosit up to 8 bits, MPFX on the binary16 and bfloat16 pairs, FLoPS addition, multiplication, division and four-bit FMA, TensorLib's widening conversions, our ternary-value test on `ieee 4 3`, and the binary16 and bfloat16 inputs of the elementary-function qualification tier. We'll come back to each of these below. The other comparisons use chosen inputs, and each section says which.

## Testing the wider IEEE formats

For the wider formats we turn to Berkeley TestFloat [@hauserTestFloat], backed by SoftFloat [@hauserSoftFloat], our main independent arithmetic reference. TestFloat generates test cases and compares the answers with SoftFloat's, and its level 2 runs many more cases than level 1. IEEE 754 lets an implementation decide before or after rounding whether a result is tiny enough to underflow, which is called detecting tininess. Our level-1 comparison covers binary16, binary32, binary64 and binary128 arithmetic, comparisons and supported conversions, with tininess detected after rounding.

The level-1 matrix also covers conversions between binary32 and bfloat16. We checked non-NaN results bit for bit, NaN results by class, and all five exception flags. A run that returns the expected value with a missing flag fails.

All 210 campaigns passed, comprising 127,741,704 vectors with zero value or flag mismatches. [Figure 12.12](#/chapter/performance/figure-suites-testfloat) gives the counts by format. Those vectors check the model operations. The checker also runs every arithmetic vector of binary16 through binary128 on the configured type as user code calls it without status, `ExecFloat.Binary.add x y (mode := m)` and its siblings: in nearest-even, and for square root in nearest-away too, that is the kernel the planner selected, the one the operators run, and in the other directions the compiled model path. In a level-1 run on Lean v4.37.0, all 126,395,640 of these results matched as well. The level-2 smoke run exercises the complete generators for three functions. The campaign excludes binary80, decimal formats, round-to-odd and tininess-before-rounding.

Separately, IBM's test generator FPgen [@ibmFpgen] supplies more inputs, and the SMT solver Z3 [@z3], a program that decides logical formulas, checks bounded ground cases (concrete cases with no unknowns) in SMT-LIB's floating-point logic QF_FP [@smtLibQfFp]. SMT, short for satisfiability modulo theories, treats floating-point NaNs abstractly, so the Z3 adapter checks the exact encoding where the theory pins it down and the class where it doesn't.

## Validation against value tables

The format-table suite checks the meaning of each stored word against the public P3109 value tables at widths 3 through 16 and against the ONNX tables for low-bit formats. Arithmetic, flags and block scale selection need separate comparisons.

For rounded arithmetic we use MPFR. In the quick and release profiles, each of 16 selected binary16 left operands is paired with all 65,536 right encodings for both addition and multiplication, giving 2,097,152 comparisons in total. CI uses 17 left operands, giving 2,228,224 comparisons. MPFR supplies a reference for finite values. Its single NaN class cannot distinguish payloads or operand-selection rules.

The primitive and reduction comparisons cover all six directions of [the rounding chapter](#/chapter/the-mathematics-of-rounding/rounding-directions), comparing encodings and all five flags, and the primitive comparison checks the words of `Binary32` and `Binary64` without status too. The test suite checks ternary values, which say whether a result lies below, at or above the exact one, against an exact rational reference on every operand pair of `ieee 4 3`, the 8-bit format with four exponent and three fraction bits, in all six directions. And for the tested interval and transcendental inputs, Arb [@johanssonArb2017], through python-flint [@pythonFlint], gives a second opinion from rigorous enclosures, intervals guaranteed to hold the true value, which doesn't prove a global error bound or correct rounding everywhere.

## Validation of block-scaled formats

A block-scaled format has a scale-selection rule, a scale encoding and an element encoding, and a reference implementation has to agree on all three. We compare the stored codes and the decoded values of the [general block format](#/chapter/fixed-point-logarithmic-codebook-and-block-scaled/block-scaled-representations) bit for bit with torchao's OCP MX and NVFP4 quantizers, with Microsoft's microxcaling library, and with PyTorch's casts to its two FP8 types. The inputs are random tensors and adversarial ones: block maxima at binade boundaries and one ulp around them, ties of the element rounding, saturation, zeros, and scales at both ends of the scale format's range. On 761,520 compared scale codes, element codes and decoded values of the five floating-point MX profiles in torchao's three scale modes, 28,260 differ, and every one of them is in one of two classes that the input alone determines. One is a block whose stored scale is $2^{-127}$, where FloatLib divides the elements by the stored scale, as the specification's conversion does. The other is an all-zero block, for which the specification doesn't say what the scale is. Against microxcaling, 765 of 128,992 decoded values differ, in two classes as well. One is a block whose maximum is one ulp below a power of two, where FloatLib has the exact exponent. The other is an INT8 element at the negative end, where FloatLib stores $-2$ and the specification also permits the symmetric range that ends at $-127/64$. For NVFP4 the exact format rounds each exactly scaled input once, and a computation in binary32 can part from it at an exact tie of the four-bit rounding: 386 of 43,622 codes, with a floor of $2^{-6}$ on the block scale on both sides. `Block.nvfp4Working`, the quantizer on binary32 encodings, matches torchao on all 43,622, and the processor's binary32 arithmetic on 271,932 words of tensors in which quotients and products also overflow. PyTorch's `float8_e4m3fn` cast is the saturating conversion and its `float8_e5m2` cast the overflowing one, and against those choices 23,658 casts and decodings have no difference. The [validation guide](https://github.com/lean-dojo/FloatLib/blob/main/tests/EXTERNAL.md#block-scaled-formats) has the table and the command. This is testing on generated inputs. The theorems about these formats are in the [theorem index](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/THEOREMS.md).

## Operation coverage

IEEE 754-2019 allows an operation to round directly to a destination format different from either operand's format (clause 5.4.1). To check a formatOf operation, we compare the returned word, flags and ternary value against ordinary same-format operations and against a rational reference across formats. All 1,232,256 cases passed. For the decimal reductions in clause 9.4, we compared `sum`, `sumAbs`, `sumSquare` and `dot` against libmpdec, accumulating exactly and rounding once to decimal32, decimal64 or decimal128. All 20,000 cases matched. The [IEEE comparison records](https://github.com/lean-dojo/FloatLib/blob/main/tests/EXTERNAL.md#ieee-754-2019-additions) also cover augmented operations, NaN payloads and recommended elementary functions.

The reference depends on the format. For low-precision projections we can compute the result directly from the published formulas. For implementations in common use we also compare their stored words with FloatLib's.

| Family | Compared with | Cases |
| --- | --- | ---: |
| Posit Standard | SoftPosit's generic `pX2` family, and an independent decoder and rounder with MPFR enclosures | 87,376 per arithmetic operation or comparison, 5,456 per two-argument function |
| Posits with no exponent bit and with one | SoftPosit's 8-bit and 16-bit posits of the 2018 draft | 1,503,567 |
| P3109 | the report's formulas on exact fractions, MPFR enclosures, gfloat | 9,818,928 projections, 1,308,960 projections of the elementary functions and 6,651,072 more from sources of four and five bits, 7,278,336 block cases, and against gfloat 13,296 codes, the order of 22,656 pairs and 73,728 block and scaled results; in a separate run, 18,554,428 encodings of the operations on encodings |
| OFP8 | gfloat on every binary16 and bfloat16 source word, microxcaling, PyTorch | 262,144 each from binary16 and bfloat16, 19,768 from binary32 |
| OCP MX | gfloat and microxcaling for blocks, exact fractions and MPFR for the dot products | 75,240 |
| NVFP4 | gfloat's decoded values, exact fractions and MPFR binary32 observations for the exact format, CPU torchao for the binary32 evaluation order | 368,603 |
| Embedded C fixed point | exact fractions, and Clang's fixed-point types | 1,196,256 interface cases |
| Complex functions | GNU MPC in every rounding direction, CPython's `cmath` for the special values | 10,944 MPC comparisons and 1,673 `cmath` references; in separate runs, 234,744 MPC comparisons at small and wide arguments and 60,204 of powers, with 12 power results not compared because MPC at two precisions disagrees on them |

These count cases, not theorems, and they aren't exhaustive for wide formats or whole tensors. Apart from the `cmath` special values below, the comparisons in the table found two kinds of difference from a reference. The eight-bit posit word 129 denotes the integer $-2^{24}$, so `nearestInt` returns 129 unchanged; the SoftPosit Python package returned 127. The second difference was the sign of zero: FloatLib preserves negative zero in the finite saturating conversions to OFP8 and the MX floating-point elements. In both cases FloatLib agrees with the exact specification. Against `cmath`, 19 results differ in a sign that C23 leaves unspecified, and at six special values C23 specifies a result where `cmath` returns NaNs, such as `ctanh (0 + i NaN) = 0 + i NaN`. FloatLib returns the C23 value there. The [testing guide](https://github.com/lean-dojo/FloatLib/blob/main/tests/EXTERNAL.md#the-standards-operations-and-the-complex-functions) names each producer and reference.

## Elementary function comparisons

The binary approximation kernels of [the elementary functions chapter](#/chapter/elementary-functions/approximations-to-transcendental-functions) have no accuracy theorem, apart from the correctly rounded `Model.pi` and `pow`, which on an IEEE descriptor is correctly rounded at every finite result for a finite base and a finite exponent with the base positive or the exponent integral, and on the other descriptors for a finite positive base and a finite non-integral exponent. The rest is tested.

A gate, a test that has to pass, compares `exp`, `log`, `sin`, `cos`, `sinh`, `cosh`, `tanh`, `pow` and `pi` with MPFR's round-to-nearest in binary16, bfloat16, binary32, binary64, binary128 and `ieee 31 23`, through a C oracle that carries any binary layout exactly with the GMP big-number library. Its cases include edge cases, random arguments from a fixed seed (so every run sees the same ones) and continued-fraction arguments near multiples of $\pi/2$ in each binade, the stretch between two neighbouring powers of two, from $2^{-1}$ up in binary16, bfloat16, binary32, binary64 and binary128. For `ieee 31 23` the gate uses selected arguments instead, among them sine and cosine arguments near $2^{2^{20}}$. The gate has three tiers. The default tier has 28,671 cases, the release tier 39,393 and the qualification tier 1,140,927, which adds every binary16 and bfloat16 input and the binary128 binades that the other two tiers skip. Every case matches MPFR, and the gate's list of known failures is empty.

### Logarithms near one

A few of FloatLib's elementary functions promise more than the kernels do, because they're correctly rounded, and for logarithms near 1 that's a hard promise to keep. For binary elementary functions we compared FloatLib with MPFR, CORE-MATH [@coreMath], OpenLibm [@openLibm] and the supported RLIBM functions [@rlibmAll], which offer different functions and accuracy guarantees, so we first identify the guarantee for each comparison.

FloatLib's correctly rounded `ExecFloat.Binary.CorrectlyRounded.exp`, `log`, `expm1`, `logp1` and weighted `exp x * w`, from the `Configured.CorrectlyRounded` import, always return a value on an IEEE format. Every finite result on a finite input in the domain is the nearest-even rounding of the exact value, and a result at or beyond the overflow threshold is the infinity with the exact result's sign. Underneath, `exp` and `expm1` start from a [certified search](#/chapter/elementary-functions/certifying-exponentials-and-logarithms), `ExecFloat.Binary.Certified.exp` and `expm1`, and the search returns an error when it can't settle. Posits have [proved exponentials and logarithms](#/chapter/posits-and-the-quire/exponentials-and-logarithms) of their own.

So what makes them hard? Take the representable value just below 1. The obvious route approximates the logarithm of a significand near 2 and subtracts an approximation to `log 2`. Both are near 0.69 and their difference is the tiny answer, so errors in the two larger approximations can overwhelm its last bits. Centering the significand around 1 avoids that subtraction, but in $\log(1-\delta)=-\delta-\delta^2/2-\delta^3/3-\cdots$ the quadratic term can land exactly on a rounding midpoint, and discarding the remaining terms can pick the wrong neighbor.

## Differences with SoftPosit

We checked ten operations against the pinned SoftPosit C library [@softPosit]: addition, subtraction, multiplication, division, fused multiply-add, square root, rounding to an integer, and the comparisons `=`, `≤` and `<`. We compared every input at widths 2 through 8, then sampled each width from 9 through 16 and the 32-bit format. The seven distinct arithmetic disagreements described here were in addition, multiplication, division and fused multiply-add. They come from two defects in the SoftPosit version we tested, and on all seven the exact calculation sides with FloatLib. All 256 eight-bit round-to-integer results agreed in the pinned C build, including word 129. The [standard-operation comparison](#/chapter/posits-and-the-quire) got 127 for that word from the SoftPosit Python package.

At widths 9 through 13, every sampled result agreed. Then, at 14 bits, the trouble starts. Fused multiply-add differed on one input at 14 bits, one at 15 bits and two at 16 bits. At 32 bits the three disagreements were in addition, multiplication and division. On all seven inputs, FloatLib's public operation and its exact rational specification agreed.

### Resolving a discrepancy by exact calculation

We can resolve the positive 16-bit discrepancy by decoding the operand words and evaluating the expression over the rationals. If we start with the operand words `0x7680`, `0x6128` and `0x0001`, they decode to $2560$, $165/8$ and $2^{-56}$, and the exact multiply-add is

$$
2560\cdot\frac{165}{8}+2^{-56}=52800+2^{-56}.
$$

The adjacent result words are `0x7b9c`, denoting $52736$, and `0x7b9d`, denoting $52864$. Their midpoint is $52800$. The exact result $52800+2^{-56}$ is strictly above the midpoint, so nearest rounding selects the upper word, `0x7b9d`, as FloatLib does. SoftPosit's generic pX2 code returned `0x7b9c`, the result obtained by discarding $2^{-56}$ and rounding the resulting tie to the even lower word.

A sticky bit records whether any discarded low-order bits were nonzero. Once set, it must remain set as further bits are discarded. The pX2 code initially records this information but later overwrites it. The other 16-bit case, $-65536000-2^{-50}$, loses the sticky information just below a midpoint. The following cases have the same problem:

| Width | Exact FMA result | SoftPosit result | FloatLib result |
| --- | --- | ---: | ---: |
| 14 | $64768 + 2^{-48}$ | 64,512 | 65,024 |
| 15 | $-3060 - 2^{-52}$ | -3,056 | -3,064 |

In a local copy of SoftPosit's `s_mulAddPX2.c` we changed `bitsMore = ...` to `bitsMore |= ...`. The OR-assignment retains the accumulated sticky bit, and the local variant agrees with FloatLib on these four FMA inputs. That comparison establishes agreement only for these four inputs.

### Internal inconsistencies in SoftPosit

The other three inputs come from the second defect. SoftPosit has a generic variable-width path, pX2, and dedicated p32 functions for 32-bit posits. The three inputs are 32-bit boundaries where the two disagree, so the library contradicts itself. For `0xfffffffd + 0xfffffffe`, whose exact sum is $-5\cdot2^{-116}$, FloatLib and p32 return `0xfffffffd`, one unit of $2^{-116}$ away, and pX2 returns `0xfffffffe`, four units away.

After its sign bit, a posit word starts with the regime, a run of identical bits that sets the scale. At these boundaries the regime leaves room for one exponent bit, and the generic addition, multiplication and division paths reach `regA = 29` and `expA = 2` and compute `expA << (28 - regA)`, a left shift by $-1$, which is undefined in C. The p32 path does the right shift this case needs, $2 \mathbin{\gg} 1 = 1$, and a local variant of the generic code with that right shift agrees with FloatLib on these three inputs.

## Discrepancies found in MPFX

The comparisons with MPFX [@saikiDoubleRounding2026] found four bugs. MPFX simulates a narrow format using a wider C `double` or `float` as a container. It first computes a round-to-odd result, then rounds that value to the target format. The odd last bit distinguishes an inexact intermediate result from an exact midpoint under the precision conditions described in the [rounding chapter](#/chapter/the-mathematics-of-rounding/double-rounding).

MPFX's rounding theorems need format-containment conditions, such as two extra precision bits for nearest rounding, and a final rounding that doesn't overflow. One fast engine gets round-to-odd from the hardware's round-toward-zero mode and inexact flag, the other from an error-free transformation (EFT), extra operations that compute the rounding error.

To find the bugs, we compared both engines with FloatLib on binary16, bfloat16, the 8-bit IEEE-style `e4m3` and `e5m2`, and the two formats at the edge of the class MPFX supports. That's 316,800,000 comparisons on chosen operands, plus every binary16 and bfloat16 pair of the exhaustive run. Each of the four problems below reproduces without FloatLib. The sampled run turned up other EFT differences too. We grouped those by engine, and that alone doesn't tell us their cause.

The first bug is the sign of zero. Under roundTowardNegative, the standard's name for rounding down, IEEE 754 makes an exact zero sum such as $1 + (-1)$ equal to $-0$, but MPFX returns $+0$ for every such sum, difference and FMA, in both engines and every format. That's 63,488 binary16 pairs and 65,280 bfloat16 pairs per operation, one $x - x$ for each finite $x$. The next two are missing flags. MPFX's square root of $-\infty$ returns a NaN without the invalid flag, and when the container's own result overflows, as for large bfloat16 products in a `float`, the overflow flag goes missing although the rounded result is infinite.

The fourth bug is in the EFT engine. The engine uses an FMA to compute the residual for a product, quotient or square root. If that residual rounds to zero in the container format, the engine treats the result as exact. In bfloat16, $2^{-70}\cdot2^{-90}$ rounded toward positive infinity should produce $2^{-133}$, the least positive value. Instead, it returns zero without inexact or underflow flags because the product underflows in the `float` container. When rounding $\sqrt{3\cdot2^{-1072}}$ to 51 bits, the engine returns `0x1.bb67ae8584ca8p-536`, one unit below the `0x1.bb67ae8584cacp-536` returned by the hardware engine and FloatLib.

MPFX's notes record this failure for binary64 products, quotients and FMAs, but not for square root or the `float` container. We reported all four classes in [bksaiki/mpfx#36](https://github.com/bksaiki/mpfx/issues/36), with reproducers that use only MPFR, SoftFloat and the host FPU.

## Comparison with verified libraries

Suppose two libraries agree on a result. To see what each proof establishes, we first have to identify the theorem being compared. A rounding theorem says which result to choose, an implementation theorem connects that choice to code that runs, and a program-level error bound accounts for every rounding step in a calculation. Much of the mathematical foundation comes from Flocq [@boldoMelquiond2011], in the Rocq proof assistant, and FloatLib's [rounding theory](#/chapter/the-mathematics-of-rounding) follows its formulation.

### Comparison with Flocq and MPFR

Our [matched timing comparison](#/chapter/performance/comparison-with-flocq) checks the answers too. It gives FloatLib, Flocq and MPFR the same rational inputs, precision, exponent bounds and nearest-even rounding, with sixteen input sets for each of addition, subtraction, multiplication, division, square root and FMA at eleven widths. The adapters shared 528 prepared operand values. Each of the 16 sets contributed one result for each operation and width, making $16 \cdot 6 \cdot 11 = 1{,}056$ results. After removing redundant powers of two, the three adapters agreed on the significand, exponent and sign of every input and result. The fixtures hold only finite values and positive zeros, so flags and NaNs are left to the other checks. The [result archive](https://github.com/lean-dojo/FloatLib/blob/main/benchmarks/results/flocq-matched/README.md) has the values and a script that compares them again.

### Comparison with FloatSpec

FloatSpec ports Flocq's organization and arithmetic to Lean [@floatSpec]. Its rounded layer, [`BinarySingleNaNFloat prec emax`](https://github.com/Beneficial-AI-Foundation/FloatSpec/blob/158263e983ec3925e02b10f5b312498bf414e0f1/FloatSpec/src/IEEE754/BinarySingleNaN.lean#L96-L107), named for its single NaN value, comes with correctness theorems for its rounded operations under sign, finiteness and overflow conditions. FloatSpec's bridge, [`FaithfulPrimFloat.PrimitiveFloat.toModel_add`](https://github.com/Beneficial-AI-Foundation/FloatSpec/blob/158263e983ec3925e02b10f5b312498bf414e0f1/FloatSpec/src/IEEE754/PrimFloat.lean#L1574-L1580), relates its arithmetic to Lean's logical `Float.Model`, but that equation doesn't certify the processor instruction a compiled `Float` call uses. It's the same boundary we met with Lean's own float model.

How can we time a `noncomputable` definition when Lean cannot compile it directly? FloatSpec's rounded definitions are noncomputable, so our [benchmark driver](assets/floatspec-rounded-evidence.zip) unfolds them and substitutes the real-valued let bindings that only proofs use, and five theorems, each proved by `rfl`, identify the results with the upstream operations. The times below come from those compiled wrappers, with no arithmetic algorithm replaced.

We compared FloatSpec's rounded SingleNaN operations with FloatLib at significand precisions from 8 to 4,096 bits, with nearest-even rounding and the same exponent range, on 256 exactly representable input pairs for each of three patterns: equal exponents, small gaps, and gaps between one and two significand widths. An independent integer and rational oracle checked each value, and we checked signed zero, NaN/infinity class and each timed loop's checksum, but not NaN payloads or flags. All 108 completed precision/pattern/operation combinations passed, and the other 42 failed during FloatSpec verification, so they have no ratio in the table below.

Each entry is FloatSpec's time divided by FloatLib's, from a single timing round, geometrically averaged over the patterns, so above 1 means FloatLib was faster, and there's no estimate of variability. Every format had 15 exponent bits, so the 24-bit row is a custom format, not the IEEE binary32 layout. FloatSpec's square root was faster at 8, 16 and 24 bits, and its multiplication, division and square root completed through 4,096 bits.

| Significand bits | Add | Subtract | Multiply | Divide | Square root |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 57.91× | 54.99× | 9.69× | 5.30× | 0.46× |
| 16 | 7,901.25× | 8,272.18× | 19.78× | 9.04× | 0.76× |
| 24 | 821,241.75× | 834,087.80× | 42.90× | 7.39× | 0.91× |
| 53 | N/A | N/A | 10.64× | 4.00× | 2.12× |
| 113 | N/A | N/A | 38.21× | 29.65× | 36.45× |
| 256 | N/A | N/A | 46.22× | 55.45× | 29.15× |
| 512 | N/A | N/A | 94.42× | 113.38× | 48.44× |
| 1,024 | N/A | N/A | 184.25× | 208.59× | 76.53× |
| 2,048 | N/A | N/A | 350.11× | 335.92× | 95.03× |
| 4,096 | N/A | N/A | 613.53× | 432.17× | 90.63× |

The cost of one conversion accounts for the difference in the addition column. After `BinarySingleNaN.Bplus` adds the aligned significands, [`binaryPositiveOfNatSucc`](https://github.com/Beneficial-AI-Foundation/FloatSpec/blob/158263e983ec3925e02b10f5b312498bf414e0f1/FloatSpec/src/IEEE754/Binary.lean#L529-L542) converts the result to the recursive `Positive` type by recursing on the predecessor and incrementing. It writes a number down by counting up to it, so a significand $m$ takes $m-1$ steps, at least 8,388,607 for a normal 24-bit significand. Subtraction calls addition and inherits this path, and multiplication, division and square root avoid it. The conversion builds runtime data, so the cost isn't proof checking or evaluation of `Real`. The geometric-mean 24-bit addition took 110.29 ns in FloatLib and 90.57 ms in FloatSpec, and subtraction 109.10 ns and 91.00 ms, which measures this bottleneck, not an inherent cost of verification or a ranking for every operation.

What about the N/A entries? They failed during verification, by stack overflow at 53, 113 and 256 bits, post-crash deadlocks included, and by the 8 GiB memory limit at 512 through 4,096 bits. Our [diagnostic records](assets/floatspec-rounded-evidence.zip) back this up, but they describe our paths and resource settings, not limits on the formats FloatSpec supports.

<details>
<summary>FloatSpec source revisions and measurement protocol</summary>

We built the two libraries with the same Lean toolchain and Mathlib. The [evidence download](assets/floatspec-rounded-evidence.zip) has hashes, drivers, protocols, results and diagnostic records, but not the full input fixtures. The FloatSpec and FloatLib arms alternated by case on one pinned, not exclusive, logical CPU of an Intel Xeon Platinum 8488C, with a 256-call warmup and 16,384 timed calls per arm, and the timer also covers consuming each result, which costs differently in the two representations. We didn't measure FMA, the results can't be pooled with the Flocq/MPFR experiment, and a separate binary32 spot check passed eight cases.

</details>

### Comparison with FLoPS

For P3109, our closest neighbour is FLoPS [@flopsPaper] [@flopsArtifact]. Chang, Park, Lim and Nagarakatte formalize the four format parameters, all nine rounding modes, saturation and projection, and prove that their bit-level arithmetic refines the specifications. They also show that FastTwoSum can recover an overflow error under saturation, while ExtractScalar properties can fail at one-bit precision. One caution before the table: the FLoPS paper describes report 3.2.1 and [our P3109 material](#/chapter/low-precision-formats-for-machine-learning/the-ieee-p3109-interim-report) follows 4.1, so a shared format name doesn't mean every operation and policy agrees.

| Question | FLoPS | FloatLib |
| --- | --- | --- |
| P3109 arithmetic | Parameterized formats, rounding, saturation, projection, and executable core arithmetic | The same core questions within a library that also supports IEEE binary and decimal, posits, and block formats |
| Stochastic rounding | Supplied-randomness operations, finite-randomness bias analysis, and summation RMS bounds under stated assumptions | Supplied-random-bit rounding and refinement for P3109. The [fresh-entropy sum theorems](#/chapter/proving-numerical-bounds/fresh-stochastic-rounding) bound the second moment for rounders satisfying their law and stepwise safety hypotheses |
| Further operations | P3109 core arithmetic and numerical-algorithm properties | Square root, reciprocal square root, hypot, scaled operations, and independently chosen source and destination formats |

FLoPS's P3109 kernel [@flopsArtifact] is executable, so we could run it against FloatLib. On 529,152 arithmetic cases in Binary4p2sf, Binary8p4se and Binary8p3se, with nearest-even rounding and no saturation, the two never differed in the encoded result. The names give the width, the precision, and whether the format is signed and finite or extended with infinities. Addition, multiplication and division take every ordered pair of codes, NaN, zero and the infinities of the extended formats included. FMA takes all 4,096 four-bit triples but samples the eight-bit ones, pairing each $(x,y)$ with the third integer code $(17x+29y+43)\bmod256$. The run also checks the 192 fixtures of the [P3109 timing experiment](#/chapter/performance/comparison-with-flops). Stochastic rounding and the two saturation modes aren't covered.

### Comparison with TensorLib

TensorLib [@tensorLib] covers tensor storage in Lean, the multi-dimensional arrays that machine learning computes with. Its scalar conversions between `Float32` and FP16, BF16 and several FP8 layouts were faster than FloatLib's general descriptor cast, which reads both formats from their descriptions, on our fixtures, as [the performance chapter](#/chapter/performance/conversion-timings) shows. Its tensor arithmetic runs the small formats and binary32 in `Float32` and binary64 in `Float`, trusting native floating point to agree with Lean's logical model.

FloatLib's opt-in [`NativeFPU.Unchecked` interface](#/chapter/lean-native-floats/arithmetic-on-the-host-processor) offers the same for supported binary32 and binary64 operations. A host call there carries no FloatLib refinement certificate, so it adds trust in the FPU, the runtime primitives and the floating-point settings. Even the certified software path relies on the compiler, runtime and hardware, and our conversion timings don't compare the two paths.

TensorLib's conversions are faster, but do they give the same answers? We compared FloatLib's descriptor cast with TensorLib's `Float32` conversions for FP16, BF16, E4M3 and E5M2 [@tensorLib]. Both libraries passed 952,612 numerical checks against an independent nearest-even reference built from adjacent representable values.

| Format | Small format to Float32 | Float32 to small format |
| --- | ---: | ---: |
| FP16 | 65,536 | 393,050 |
| BF16 | 65,536 | 399,890 |
| E4M3 | 256 | 14,132 |
| E5M2 | 256 | 13,956 |

Widening checks every small-format word. Narrowing checks every finite destination value, every midpoint between adjacent finite values, their immediate Float32 neighbours and the overflow threshold, with both signs, plus source-exponent and NaN-payload boundaries and 8,192 seeded random words per format, but not all $2^{32}$ source words.

Non-NaN results agree bit for bit, signed zeros and infinities included. All 2,423 differing words are NaN inputs where both results are NaNs. FloatLib keeps the sign and the payload bits that fit, as [its casts do](#/chapter/ieee-binary-formats/conversion-between-precisions), and TensorLib returns a canonical NaN, so the FP16 word `0x7c01` widens to `0x7fc00001` in FloatLib and `0x7fc00000` in TensorLib. We don't count that as a numerical error. Lean's `Float32.ofBits` canonicalizes NaNs before an encoding function sees them, which we tested separately, and TensorLib returns no status flags, so we claim nothing about signaling behavior or exception flags.

### Tools for error bounds and SMT

The third level bounds the error of a whole calculation, not of one operation. Say a program computes $t=\operatorname{RN}(xy)$ and then $r=\operatorname{RN}(t+z)$, where RN rounds to nearest. Bounding $|r-(xy+z)|$ over an input box takes another proof, since cancellation can make that bound very different from either call's relative error. VCFloat2, by Andrew W. Appel and Ariel E. Kellison, does this in Rocq on top of Flocq and the [Interval package](https://coqinterval.gitlabpages.inria.fr/) [@vcfloat2], and Gappa, by Marc Daumas and Guillaume Melquiond, certifies such bounds from interval reasoning and properties of rounded operators [@gappa]. FloatLib's [`roundoff` tactic](#/chapter/proving-numerical-bounds/roundoff-error-in-a-floating-point-program) proves an absolute or mixed error bound from each operation's rounding theorem, leaving the range conditions it can't prove as hypotheses. On the FPBench inputs where both tools proved a numerical bound, FloatLib's bound was 1.04 to 1.94 times Gappa's. That counts eight comparisons for the forward bound and six for the closed bound; some inputs occur in both. The [FPBench results](#/chapter/performance/fpbench-roundoff-bounds) give the input programs and comparisons with FPTaylor. We have no matched run with VCFloat2.

LeanCert automates interval and Taylor-model proofs of bounds, roots and integrals in Lean [@leanCert], and FloatLib's [interval tactic](#/chapter/proving-numerical-bounds) proves real inequalities from rational input bounds by evaluation and subdivision, and once the rounding steps are accounted for, it can finish the numerical subgoals of an error analysis.

The last neighbour comes at floating point from another direction, SMT solving. SymFPU builds SMT-LIB floating-point operations from bit-vector operations, for concrete evaluation or for formulas an SMT solver reads [@symfpu]. We haven't compared encoded operations with SymFPU or timed it.

## Reproducing the comparisons

The commands and reference versions for these comparisons are in the [external comparison guide](https://github.com/lean-dojo/FloatLib/blob/main/tests/EXTERNAL.md).
