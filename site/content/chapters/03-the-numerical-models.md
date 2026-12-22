---
number: "03"
slug: "the-numerical-models"
title: "Executable arithmetic and its proofs"
summary: "A binary addition connects three levels of reasoning: an executable kernel, a word-level reference and a specification over the reals."
phases: [execution, trust, numerical-models, binary-format, binary-arithmetic, status-and-directed, planner-and-configured, ieee-formats]
---

Binary32 addition admits several implementations. One can decode the operands and add arbitrary-precision integers. Another can operate directly on machine words. From a verification perspective, the question is whether substituting one for the other preserves the specified result for every input.

In FloatLib, a *refinement theorem* connects an executable operation to its reference definition. We follow a binary32 addition through that interface, first to establish which word the program returns, then to derive a bound on the error in its real value. The two conclusions require different hypotheses.

## The path of a binary addition

The type `ExecFloat F` represents a stored value in a format `F`. Binary32 uses a packed `UInt32`. Wider formats can use arrays of machine words, or *limbs*. Consider the [binary32 sum from Chapter 2](#/chapter/from-reals-to-machine-numbers/the-computation-of-01-02).

```lean
open FloatLib.Floats

#eval ExecFloat.Binary.toBits32 ((0.1 : Binary32) + (0.2 : Binary32))
-- 1050253722

example (x y : Binary32) : x + y = ExecFloat.Spec.add x y :=
  ExecFloat.Proof.add_eq_spec x y
```

The returned word, `0x3e99999a`, is also the encoding of the binary32 literal `0.3`. For arbitrary inputs, [[FloatLib.Floats.ExecFloat.Proof.add_eq_spec]] equates executable addition with [[FloatLib.Floats.ExecFloat.Spec.add]].

For these inputs, the exact sum of the stored values is $40265319/2^{27}$. In units of the local spacing $2^{-25}$, that is $10066329.75$. Nearest rounding therefore gives $10066330\cdot2^{-25}$, the value of the returned word. The reference adds the two values that were actually stored. Rounding the rational $3/10$ would describe a different computation.

Two equations are at work here. The notation `x + y` unfolds to [[FloatLib.Floats.ExecFloat.add]], so Lean proves the first equation by reflexivity. Replacing that public operation with its specification uses the refinement theorem above.

```lean
example (x y : Binary32) : x + y = ExecFloat.add x y := rfl
```

## Refinement of executable arithmetic

A certified backend packages an implementation `run`, a cost estimate and a proof `run_eq_spec : run = spec`. We can recover this proof from any value of type [[FloatLib.Floats.ExecFloat.Backend.Certified]].

```lean
open FloatLib.Floats.ExecFloat in
example {α : Type} (specification : α) (certified : Backend.Certified specification) :
    certified.run = specification :=
  certified.run_eq_spec
```

For binary arithmetic, `run` and `spec` are functions on two operands. Equality of functions lets us rewrite a call inside a larger program without repeating the implementation proof. When the return type is `Model fmt`, the equation identifies the complete encoded result, including the sign of zero and the encoding of a NaN. The compiler erases the certificate. Calling `run` incurs no second evaluation of `spec`.

### Selection of an arithmetic backend

A [[FloatLib.Floats.ExecFloat.Capability]] describes a format's implementation of one operation. The planner chooses among certified candidates using the [[FloatLib.Floats.ExecFloat.Backend.PolicyFor]] policy in scope. A mandatory baseline supplies an implementation when no specialized candidate applies.

```lean
open FloatLib.Floats.ExecFloat in
example {α : Type} (specification : α) (policy : Backend.Policy)
    (candidates : Backend.CandidateSet (Backend.Certified specification)) :
    (Backend.selectCertified policy candidates).run = specification :=
  Backend.selectCertified_run_eq_spec policy candidates
```

The policy appears in the expression being verified, but the conclusion is the same for every policy. A poor cost estimate can select a slower addition. It cannot change the word returned. The capability equations [[FloatLib.Floats.ExecFloat.Capability.implementation_is_selected]] and [[FloatLib.Floats.ExecFloat.Capability.execute_eq_implementation]] connect the public call to the selected implementation. For binary32 we can collect the corresponding equations for all six basic operations in one certificate.

```lean
example : ExecFloat.Proof.FullArithmeticCertificate (ExecFloat.Binary.Family 8 23) :=
  ExecFloat.Proof.fullArithmeticCertificate _
```

## Executable definitions and their proofs

Arithmetic backends generally put executable definitions in `Runtime.lean` and their refinement theorems in a neighbouring `Proof.lean`. The proof module can use mathematical lemmas that evaluation does not need. The packed posit backend also imports range lemmas in its runtime module to construct valid stored codes. Lean erases those proofs during compilation.

[Figure 3.1](#/chapter/the-numerical-models/figure-ch05-runtime-proof-split) follows a public addition to the selected kernel. Its solid arrow denotes a call. Its dashed arrows identify the proved relationships we use to interpret that call.

![A solid arrow connects public addition to the selected kernel. Dashed arrows connect the kernel to reference addition by word equality and the reference to the rounded real sum under the IEEE and finite-result hypotheses.](assets/ch05-runtime-proof-split.png "Execution and refinement of a binary addition. The selected kernel returns a stored word. The dashed arrows relate that word to the reference and to a rounded sum, where a and b are the real values of the input words.")

For execution and conversion alone, applications can [import the runtime interface](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/ExecFloat/Runtime.lean). The [full interface](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/ExecFloat.lean) also exposes specification equations, proof automation and inspection commands.

## The domain of a word kernel

A word kernel can exploit bounds on the format and on its operands. For example, [[FloatLib.Floats.Formats.BinaryInterchange.Model.NativeSmallWordMul.Eligible]] requires IEEE encoding, at most 64 encoded bits, at most 30 exponent bits and at most 31 fraction bits. With at most 32 bits in each significand, their exact product fits in a `UInt64`.

The specialized multiplication `mulNormal?` returns `some r` only on the inputs it handles. Its [refinement proof](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/ExecFloat/Backends/Compiled/Word/Small/Mul/Proof.lean) uses that success as a hypothesis.

```lean
open FloatLib.Floats.Formats.BinaryInterchange in
example {fmt : FloatFormat} (h : Model.NativeSmallWordMul.Eligible fmt)
    (x y r : Model fmt) (hr : Model.NativeSmallWordMul.mulNormal? x y = some r) :
    Model.FiniteKernel.mul? x y = some r :=
  Model.NativeSmallWordMul.mulNormal_refines h x y r hr
```

Even normal operands can have a product too small for this path. A return value of `none` directs the caller to the generic implementation. The addition dispatcher illustrates how a *partial* word kernel can implement a *total* operation: [[FloatLib.Floats.Formats.BinaryInterchange.Model.AddBackend.word_eq_spec]] covers both the specialized and fallback branches.

```lean
open FloatLib.Floats.Formats.BinaryInterchange in
example (fmt : FloatFormat) (x y : Model fmt) :
    Model.AddBackend.word x y = Model.Spec.add x y :=
  Model.AddBackend.word_eq_spec x y
```

## Compiler substitutions

A compiler substitution changes the code generated for a definition. With `@[csimp]`, the replacement is justified by an equality theorem checked by Lean. For example, [[FloatLib.Floats.Formats.BinaryInterchange.Model.FiniteKernel.add_eq_addRuntime]] identifies the finite addition kernel with its runtime implementation. A second equation, [[FloatLib.Numerics.FixedWord.IntegerSquareRoot.natSqrt_eq_sqrtNat]], relates `Nat.sqrt` to FloatLib's integer square root.

```lean
#check @FloatLib.Floats.Formats.BinaryInterchange.Model.FiniteKernel.add_eq_addRuntime
-- Formats.BinaryInterchange.Model.FiniteKernel.add_eq_addRuntime : @Formats.BinaryInterchange.Model.FiniteKernel.add? =
--   @Formats.BinaryInterchange.Model.FiniteKernel.addRuntime?

#eval Nat.sqrt 1000000
-- 1000

#print axioms FloatLib.Numerics.FixedWord.IntegerSquareRoot.natSqrt_eq_sqrtNat
-- 'FloatLib.Numerics.FixedWord.IntegerSquareRoot.natSqrt_eq_sqrtNat' depends on axioms: [propext,
--  Classical.choice,
--  Quot.sound]
```

In compiled modules importing [the substitution](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Kernels.lean), sufficiently small inputs take a machine-word path and larger inputs use a verified Newton iteration. The logical definition of `Nat.sqrt` remains available to proofs. Execution additionally relies on the compiler respecting the checked equation.

By comparison, `@[implemented_by]` and `@[extern]` can select a runtime implementation without requiring such an equation. FloatLib's posit decoder uses `@[implemented_by]` and supplies a separate agreement theorem, `Internal.toDyadic?_eq`. [Chapter 8](#/chapter/posits-and-the-quire/execution-assumptions-of-the-decoder) examines that case.

### Comparison with code extraction

In a code-extraction workflow, formal definitions may be translated into another language and compiled there. FloatLib's optimized kernels are themselves executable Lean definitions. Lean checks the refinement theorem and compiles the implementation [@moura2021lean4]. The theorem concerns the Lean definitions. Correct execution of the generated program also depends on the compiler and runtime.

## Axioms and execution assumptions

A theorem's logical dependencies and the assumptions behind a compiled computation answer different questions. We can inspect the first with `#print axioms`. Compare the concrete binary addition dispatcher with the public arithmetic theorem.

```lean
#print axioms FloatLib.Floats.Formats.BinaryInterchange.Model.AddBackend.word_eq_spec
-- 'FloatLib.Floats.Formats.BinaryInterchange.Model.AddBackend.word_eq_spec' depends on axioms: [propext,
--  Classical.choice,
--  Quot.sound]

#print axioms FloatLib.Floats.ExecFloat.Proof.add_eq_spec
-- 'FloatLib.Floats.ExecFloat.Proof.add_eq_spec' does not depend on any axioms
```

The dispatcher proof uses propositional extensionality (`propext`), classical choice (`Classical.choice`) and quotient soundness (`Quot.sound`). The public theorem composes equations supplied by an arithmetic capability and uses no axioms of its own. A concrete application still depends on the certificate supplied by that format.

Some finite tests use `native_decide`, which relies on compiled evaluation for the checked computation. The general arithmetic refinement proofs do not require it. The [testing guide](https://github.com/lean-dojo/FloatLib/blob/main/tests/README.md#trust-surface) records those uses. [Chapter 13](#/chapter/proof-by-computation) shows how to check a numerical result by reduction in Lean's kernel.

Host floating-point instructions have a separate interface. A call such as `NativeFPU.Unchecked.add32` uses host arithmetic under stated runtime assumptions. The certified planner cannot select it. [Chapter 14](#/chapter/lean-native-floats/arithmetic-on-the-host-processor) compares its behaviour with the software kernels.

## One stored value, three readings

Word equality suffices to substitute one backend for another. To reason about numerical error, we also need an interpretation of the returned word. The choice of interpretation determines what a theorem can observe.

### Stored bits

[[FloatLib.Floats.ExecFloat.Binary.toModel]] maps a configured value to a [[FloatLib.Floats.Formats.BinaryInterchange.Model]]. Its only field is a bit vector of the width specified by the format.

```lean
open FloatLib.Floats.Formats.BinaryInterchange

#print Model
-- structure FloatLib.Floats.Formats.BinaryInterchange.Model (fmt : FloatFormat) : Type
-- number of parameters: 1
-- fields:
--   FloatLib.Floats.Formats.BinaryInterchange.Model.bits : fmt.ExecWord
-- constructor:
--   FloatLib.Floats.Formats.BinaryInterchange.Model.mk {fmt : FloatFormat} (bits : fmt.ExecWord) : Model fmt
```

The descriptor determines how `signBit`, `expField` and `fracField` are interpreted. It also determines which words [[FloatLib.Floats.Formats.BinaryInterchange.Model.isNaN]] and [[FloatLib.Floats.Formats.BinaryInterchange.Model.isFinite]] recognize. The predicate [[FloatLib.Floats.Formats.BinaryInterchange.FloatFormat.isIEEE]] requires IEEE encoding and the conventional exponent bias.

### Exact numerical values

For a finite word, [[FloatLib.Floats.Formats.BinaryInterchange.Model.toDyadic?]] returns the sign, integer significand and binary exponent. We will use two words throughout the proof of addition: `one32`, which represents one, and `tiny32`, the binary32 number nearest to $10^{-8}$.

```lean
/-- The binary32 word for 1.0. -/
def one32 : Model FloatFormat.binary32 := Model.ofNatBits 0x3f800000

/-- The binary32 word nearest to 1e-8. -/
def tiny32 : Model FloatFormat.binary32 := Model.ofNatBits 0x322bcc77

#eval Model.toDyadic? one32
-- some { negative := false, significand := 8388608, exponent := -23 }

#eval Model.toDyadic? tiny32
-- some { negative := false, significand := 11258999, exponent := -50 }

#eval Model.toDyadic? (Model.posMinSubnormal FloatFormat.binary32)
-- some { negative := false, significand := 1, exponent := -149 }
```

The latter denotes exactly $11258999\cdot2^{-50}$. For an observation that also accounts for exceptional inputs, [[FloatLib.Floats.Formats.BinaryInterchange.Model.exactValue]] distinguishes a finite dyadic, a signed infinity and a NaN with its sign, signaling class and fraction field.

```lean
#eval Model.exactValue (Model.negZero FloatFormat.binary32)
-- FloatLib.Floats.Formats.BinaryInterchange.Model.ExactValue.finite { negative := true, significand := 0, exponent := 0 }

#eval Model.exactValue (Model.posInf FloatFormat.binary32)
-- FloatLib.Floats.Formats.BinaryInterchange.Model.ExactValue.infinity false

#eval Model.exactValue (Model.canonicalNaN FloatFormat.binary32)
-- FloatLib.Floats.Formats.BinaryInterchange.Model.ExactValue.nan false false 4194304
```

### Real-valued interpretation

[[FloatLib.Floats.Formats.BinaryInterchange.Model.toReal]] interprets a finite dyadic as a real number. It identifies both signed zeros with $0$ and assigns $0$ to infinities and NaNs to give a total function. Thus `toReal x = 0` alone cannot establish that `x` represents numerical zero. The predicate `Represents x r` also requires finiteness. [Figure 3.2](#/chapter/the-numerical-models/figure-ch06-three-readings) shows the three interpretations of `tiny32`. No further rounding occurs when we decode it.

![Three boxes in a row. The first, stored bits, holds 0x322bcc77 with a strip of sign, exponent and fraction fields and the values sign 0, exponent 100, fraction 2870391. An arrow labelled decode leads to the second, exact dyadic: positive, significand 11258999, exponent −50. An arrow labelled interpret leads to the third, real value: 11258999 × 2^-50, about 9.99999993922 × 10^-9](assets/ch06-three-readings.png "One word read three ways: as stored bits, as an exact dyadic and as a real number. The word is tiny32, the binary32 value nearest to 10^-8. Neither step rounds, so all three readings denote the same finite value.")

## Adding a small increment to one

Consider adding `tiny32` to `one32`. Their exact sum lies above $1$ by $11258999\cdot2^{-50}$, about $0.084$ of the $2^{-23}$ spacing above one. It lies strictly below the midpoint, so nearest-even addition returns one.

```lean
#eval Model.add one32 tiny32
-- 1

#eval Model.add one32 tiny32 (status := true)
-- { value := 1, status := { inexact := true }, ternary := Ordering.lt }
```

The two evaluations report the same stored value. The second also tells us that the operation was inexact and that the rounded result lies below the exact sum (`Ordering.lt`). In units of $2^{-50}$ the midpoint is $2^{26}$ units above one. The strict inequalities $0<11258999<2^{26}$ establish both observations and exclude a tie.

## Reference operations

For finite operands, [[FloatLib.Floats.Formats.BinaryInterchange.Model.Spec.add]] decodes two dyadics, adds them exactly and calls [[FloatLib.Floats.Formats.BinaryInterchange.Model.roundDyadic]] once. Exceptional operands follow the format's NaN and infinity rules. Multiplication uses an exact product. Fused multiply-add constructs the exact expression $xy+z$ before rounding.

Division needs a different intermediate: the quotient of two dyadics need not be dyadic. The specification rounds a scaled rational with `roundRatScaled`. Square root uses an integer-based computation to select the rounded root. For each operation the reference fixes the result independently of the algorithm chosen for execution. In particular, [[FloatLib.Floats.Formats.BinaryInterchange.Model.Proof.add_eq_spec]] holds at *every* supported binary descriptor, including non-IEEE encodings.

## A real-valued specification of addition

To analyze an algorithm, we usually want an equation over real numbers. FloatLib uses the floating-point grid of Boldo and Melquiond [@boldoMelquiond2011]. At precision $p$, with least subnormal exponent $e_{\min}$, the spacing at $2^{k-1}\leq |x|<2^k$ is $2^{\max(k-p,e_{\min})}$. [[FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt]] rounds to nearest-even on this grid. There is no upper exponent limit, so the grid itself does not model overflow.

For a conventional IEEE descriptor and a finite computed sum, [[FloatLib.Floats.Formats.BinaryInterchange.Model.toReal_add_eq_roundAt]] gives the numerical meaning of addition:

$$
\operatorname{toReal}(\operatorname{add}(x,y)) =
\operatorname{roundAt}_f\bigl(\operatorname{toReal}(x)+\operatorname{toReal}(y)\bigr).
$$

For `one32` and `tiny32` both sides equal one, as [Figure 3.3](#/chapter/the-numerical-models/figure-ch06-one-rounding) illustrates.

![A number line with three binary32 values, 1 − 2^-24, 1 and 1 + 2^-23, the midpoint between the last two, and a bracket for the gap 2^-23. An open diamond labelled exact sum sits just to the right of 1, well short of the midpoint, and an arrow takes it back to 1](assets/ch06-one-rounding.png "The exact sum 1 + y, for y the binary32 value nearest to 10^-8, among the binary32 values around 1. The sum lies 0.084 of a gap above 1, short of the midpoint, so rounding to nearest returns 1 and raises the inexact flag.")

### Applying the refinement theorem

For two concrete words, Lean can decide the format and finiteness hypotheses.

```lean
example :
    Model.toReal (Model.add one32 tiny32) =
      Model.roundAt FloatFormat.binary32
        (Model.toReal one32 + Model.toReal tiny32) := by
  apply Model.toReal_add_eq_roundAt <;> decide
```

For arbitrary binary32 operands, the format is still known. Finiteness of the sum remains a hypothesis.

```lean
example (x y : Model FloatFormat.binary32)
    (hout : Model.isFinite (Model.add x y) = true) :
    Model.toReal (Model.add x y) =
      Model.roundAt FloatFormat.binary32
        (Model.toReal x + Model.toReal y) := by
  numerics
```

### An error bound for one addition

Combining the equation with the grid's half-ulp bound gives [[FloatLib.Floats.Formats.BinaryInterchange.Model.abs_toReal_add_sub_le]]. The spacing is evaluated at the *exact* sum. Replacing it with the spacing at the rounded output would require another argument at a binade boundary.

```lean
example (x y : Model FloatFormat.binary32)
    (hout : Model.isFinite (Model.add x y) = true) :
    |Model.toReal (Model.add x y) - (Model.toReal x + Model.toReal y)| ≤
      Model.halfUlpAt FloatFormat.binary32 (Model.toReal x + Model.toReal y) :=
  Model.abs_toReal_add_sub_le x y FloatFormat.isIEEE_binary32 hout
```

For our two words the bound is $2^{-24}$ and the actual error is $11258999\cdot2^{-50}$. [Chapter 4](#/chapter/the-mathematics-of-rounding) develops the grid theorem used in this step.

## Finiteness of the computed result

Two finite operands can add to infinity. Adding the largest finite binary32 value to itself is one example. Its decoded output under `toReal` is $0$, whereas rounding the exact sum on an unbounded grid gives a positive real. The finite-result condition is therefore essential.

We can discharge this condition from a bound on the operands. If $|x|+|y|$ is at most the largest finite value, [[FloatLib.Floats.Formats.BinaryInterchange.Model.toReal_add_eq_roundAt_of_abs_add_le_posMaxFinite]] gives the equation directly.

```lean
example (x y : Model FloatFormat.binary32)
    (hx : Model.isFinite x = true) (hy : Model.isFinite y = true)
    (hbound : |Model.toReal x| + |Model.toReal y| ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary32)) :
    Model.toReal (Model.add x y) =
      Model.roundAt FloatFormat.binary32
        (Model.toReal x + Model.toReal y) :=
  Model.toReal_add_eq_roundAt_of_abs_add_le_posMaxFinite x y
    FloatFormat.isIEEE_binary32 hx hy hbound
```

This sufficient condition can be conservative. The largest finite value and its negation have sum zero, although their absolute values sum to twice the largest finite value. In such cases `isFinite_add_of_abs_toReal_add_le_posMaxFinite` lets us bound the absolute value of the *sum*.

The conventional-IEEE condition serves a different purpose. It connects the descriptor's decoder to the grid used by `roundAt`. Finite-only and unsigned-zero encodings still have exact dyadic interpretations and word-level refinement theorems. Their arithmetic needs its own numerical interpretation.

## Applying the specification to binary32

We can state the same results directly for the executable type `Binary32`. The public operation obtains its implementation from a capability. A `HasSpec` instance identifies the capability's reference with the binary model operation. The library supplies this instance for its configured capabilities.

```lean standalone
import FloatLib

open FloatLib.Floats

open Formats.BinaryInterchange

theorem toReal_add_binary32 (a b : Binary32) (hout : (a + b).isFinite = true) :
    (a + b).toReal = Model.roundAt FloatFormat.binary32 (a.toReal + b.toReal) :=
  ExecFloat.Binary.toReal_add_eq_roundAt hout

theorem add_error_binary32 (a b : Binary32) (hout : (a + b).isFinite = true) :
    |(a + b).toReal - (a.toReal + b.toReal)| ≤
      Model.halfUlpAt FloatFormat.binary32 (a.toReal + b.toReal) :=
  ExecFloat.Binary.abs_toReal_add_sub_le hout
```

The first theorem identifies the rounded real sum. The second gives its error bound. Both require only that the result be finite because a finite IEEE sum implies finite operands.

The `toModel` rewrite lemmas give another route when a proof is already stated in terms of model operations. A value of type `Model.At fmt r` goes one step further: it carries a stored word and a proof that it denotes $r$.

```lean standalone
import FloatLib

open FloatLib.Floats

open Formats.BinaryInterchange

example (a b : Binary32) :
    ExecFloat.Binary.toModel (ExecFloat.Binary.add a b) =
      Model.add (ExecFloat.Binary.toModel a) (ExecFloat.Binary.toModel b) :=
  ExecFloat.Binary.toModel_add a b (mode := .nearest)

example {fmt : FloatFormat} {r s : Real}
    (u : Model.At fmt r) (v : Model.At fmt s)
    (hfmt : fmt.isIEEE = true)
    (hout : Model.isFinite (Model.add u.1 v.1) = true) :
    (Model.numericalSystem fmt).denote (Model.At.add u v hfmt hout).1 =
      .finite (Model.roundAt fmt (r + s)) := by
  numerics
```

In the second example the operands already carry their denotation proofs. The index of the result is $\operatorname{roundAt}_f(r+s)$. We still supply `hout` because the indices of the operands alone do not exclude overflow. These proofs are erased when the program runs.

## Numerical interpretations in other formats

A fixed-point integer and a posit word have different decoders. Both can implement [[FloatLib.Numerics.NumericalSystem]], which supplies a code type and a function `denote` from codes to [[FloatLib.Numerics.NumericalValue]]. A denotation can be finite, infinite or exceptional. The exceptional alternatives include NaN metadata, posit NaR and reserved encodings. [[FloatLib.Numerics.NumericalSystem.Represents]] states that a code denotes a particular finite scalar.

The binary model provides two such interpretations: `numericalSystem` over the reals and `exactNumericalSystem` over dyadics, where the sign of zero is observable. Under the IEEE hypothesis, `add_refines` expresses the result of `Model.add` as the [[FloatLib.Numerics.Operation.Finite2If]] contract with numerical specification $(x,y)\mapsto\operatorname{roundAt}_f(x+y)$ and a finite-result condition. The refinement relation lives in `Prop`, so it adds no runtime data.

## Directed rounding and interval bounds

With directed rounding we can enclose an exact sum between two computed results. In a conventional IEEE format, [[FloatLib.Floats.Formats.BinaryInterchange.Model.toEReal_add_down_le]] gives the lower inequality and [[FloatLib.Floats.Formats.BinaryInterchange.Model.le_toEReal_add_up]] the upper one.

These statements use [[FloatLib.Floats.Formats.BinaryInterchange.Model.toEReal]] so that an outward-rounded endpoint may be infinite. A NaN still cannot stand for a valid bound. The partial interpretation `toEReal?` makes that distinction explicit by returning `none` on NaNs.

For input intervals with finite, ordered endpoints, [[FloatLib.Floats.Formats.BinaryInterchange.Model.Interval.add_sound]] applies the lower inequality to the lower endpoints and the upper inequality to the upper endpoints. The enclosure remains sound even when outward rounding makes one end unbounded. [Chapter 11](#/chapter/proving-numerical-bounds) uses this principle to prove inequalities for whole expressions [@moore1966].

## Exception flags

A returned word does not by itself identify the exception that occurred. Dividing one by positive zero and doubling the largest finite binary32 number both produce positive infinity in nearest-even mode. Only the latter operation raises `overflow` and `inexact`.

```lean
/-- The binary32 word for 2.0. -/
def two32 : Model FloatFormat.binary32 := Model.ofNatBits 0x40000000

#eval Model.div one32 (Model.posZero FloatFormat.binary32) (status := true)
-- { value := inf, status := { divideByZero := true }, ternary := Ordering.eq }

#eval Model.mul (Model.posMaxFinite FloatFormat.binary32) two32 (status := true)
-- { value := inf, status := { overflow := true, inexact := true }, ternary := Ordering.gt }

#eval Model.sub (Model.posInf FloatFormat.binary32) (Model.posInf FloatFormat.binary32) (status := true)
-- { value := nan, status := { invalid := true }, ternary := Ordering.eq }
```

An [[FloatLib.Floats.Formats.BinaryInterchange.Model.IEEEOutcome]] packages the result word, five flags and a ternary comparison with the exact result. The theorem [[FloatLib.Floats.Formats.BinaryInterchange.Model.value_add]] proves that requesting status leaves the value of the addition unchanged. To propagate flags across several evaluations, [[FloatLib.Numerics.IEEEStatus.union]] takes their componentwise logical OR.

For underflow we need both tininess after rounding and inexactness [@ieee754_2019]. Adding the least positive subnormal to itself is exact. Halving it rounds to zero and raises both `underflow` and `inexact`.

```lean
/-- The binary32 word for 0.5. -/
def half32 : Model FloatFormat.binary32 := Model.ofNatBits 0x3f000000

#eval Model.add (Model.posMinSubnormal FloatFormat.binary32)
  (Model.posMinSubnormal FloatFormat.binary32) (status := true)
-- { value := 3e-45, status := {}, ternary := Ordering.eq }

#eval Model.mul (Model.posMinSubnormal FloatFormat.binary32) half32 (status := true)
-- { value := 0, status := { underflow := true, inexact := true }, ternary := Ordering.lt }
```

[Chapter 5](#/chapter/ieee-binary-formats/exception-flags) gives the conditions for the other flags and the status-bearing interface for each operation.

## Composing bounds for several roundings

Let $x,y,z$ be the real values of three stored operands. Suppose the two nearest-even additions below both produce finite results. Applying the single-operation refinement theorem twice gives
$$
s_1=\operatorname{roundAt}_f(x+y),\qquad
s_2=\operatorname{roundAt}_f(s_1+z).
$$

We can account for the total error by adding and subtracting $s_1+z$:
$$
s_2-(x+y+z)=\bigl[s_2-(s_1+z)\bigr]+\bigl[s_1-(x+y)\bigr].
$$

The triangle inequality and the two half-ulp bounds now give
$$
|s_2-(x+y+z)|\leq \tfrac12\operatorname{ulp}_f(s_1+z)+\tfrac12\operatorname{ulp}_f(x+y).
$$

The first term depends on the *computed* intermediate $s_1$. Even a correct rounding at each call does not reduce the program to a single rounding of $x+y+z$. For a longer expression, [`roundoff`](#/chapter/proving-numerical-bounds/roundoff-error-in-a-floating-point-program) composes these local results and generates the corresponding range conditions.

## Specifications that refine one another

Processors and libraries differ in *which* arithmetic they promise. An x86 core with denormals-are-zero reads a subnormal operand as zero, a GPU kernel compiled with `-ftz=true` flushes a subnormal result, and a library function is documented within a few values of the correct result. To compare such promises with IEEE 754, we write each one down and let Lean check the comparison.

A specification is the set of results it allows on each input. [[FloatLib.Numerics.Refine.Refines]] says that every result of one is related, at a chosen level, to a result the other allows; for arithmetic the level is equality, and every result of one is a result the other allows:
$$
\operatorname{Refines}\,\mathit{under}\,\mathit{level}\,I\,S \iff
\forall a\,a',\ \mathit{under}\,a\,a' \to \forall b,\ I\,a\,b \to \exists b',\ S\,a'\,b' \wedge \mathit{level}\,b\,b'.
$$
Here $\mathit{under}$ relates the inputs and $\mathit{level}$ says how results are compared: the same bits, the same value, or within $\varepsilon$. For arithmetic, a [[FloatLib.Numerics.Refine.Contract]] says what one operation may return: its rounding direction, whether it flushes subnormals, and how many steps, counted in words of the format, its result may lie from the rounded one. With no steps it must be that word, the sign of a zero included. A profile gives a contract to each of `add`, `sub`, `mul`, `div`, `fma`, `sqrt` and `cast`.

Here is a refinement check. E2M1 is the 4-bit float of the OCP MX standard, which AI chips use for low-precision weights and activations. Its 16 values are ±0, ±1/2, ±1, ±3/2, ±2, ±3, ±4 and ±6, where ±1/2 are subnormal. A [[FloatLib.Numerics.Refine.Table]] lists the positive ones, and we ask whether flush-to-zero arithmetic is as good as IEEE 754 arithmetic in this format:

```lean
open FloatLib.Numerics.Refine

def e2m1 := Table.symmetric [1/2, 1, 3/2, 2, 3, 4, 6] (minNormal := some 1)

#refines Profile.flushToZero, Profile.ieee754 in e2m1
```

The command prints one answer per operation, the first of which is

```
add: does not refine
  underflow: flushToZero vs gradual
  subnormal operands: read as zero vs kept
  at (0, 1/2) the first allows 0; the second allows only 1/2
```

and ends with `The first does not refine the second`. Under flush-to-zero `0 + 1/2` is `0`, where IEEE 754 says `1/2`. The kernel checks this answer: [[FloatLib.Numerics.Refine.Profile.not_refines_of_counterexample?]] turns the input `(0, 1/2)` into a proof that the first profile does not refine the second, and [[FloatLib.Numerics.Refine.Profile.refines_of_check]] proves the refinements that do hold, such as IEEE 754 refining IEEE 754 within one step. Both theorems hold in every format, so the same check works in binary32 with `in FloatFormat.binary32`.

## Extending the library

The proof obligation depends on what the extension changes.

- **A new layout.** When an existing descriptor can express the field widths, bias and exceptional encodings, we can reuse the format family. The [telemetry example](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Examples/CustomFormats.lean) does this for a 16-bit word.
- **A new arithmetic backend.** Keep the reference operation and prove `run = spec` for the proposed implementation. The [backend guide](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/ExecFloat/Backends/README.md) describes how to register the certificate and its cost estimate.
- **A new family.** Supply the code type, its numerical interpretation and the operation contracts. The [fixed-point implementation](https://github.com/lean-dojo/FloatLib/tree/main/FloatLib/Floats/Formats/FixedPoint) gives a compact example.
- **A format given by its values.** List the value and sign bit of each word in a [[FloatLib.Numerics.Refine.Table]], with rational values and a zero among them. The table rounds by value, to one of the two neighbouring values: to nearest the nearer one, at a tie the one at an even position counting outward from zero, and in a directed rounding the one the direction names. When the format's standard rounds that way, its arithmetic contracts, the comparison with IEEE 754 and the checks of an implementation at every input need no further code. Posits and takums round in the bit string instead, where the boundary between two words need not be their midpoint, and never round a nonzero value to zero, so their standards' results differ from a table's contracts at some inputs. Such a format needs an `Arithmetic` of its own, as the binary formats have. A format without a zero, such as E8M0, or with values that are not rationals has no table, and an `Arithmetic` asks for rational values and a zero as well.
- **A new rounding policy.** State the rounding direction, saturation and flush-to-zero choices with [[FloatLib.Numerics.QuantizationPolicy]]. Then prove [[FloatLib.Numerics.Quantization.Spec.Implements]] for the proposed implementation.

We began with a question about substituting one addition routine for another. Equality of the *word* justifies that substitution, even at a NaN or signed zero. Interpreting the word as a *real number* requires the format and finiteness hypotheses we used above. Once those are established, the mathematics of rounding supplies an error bound for the enclosing program.
