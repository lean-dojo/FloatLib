---
lede: FloatLib is a Lean 4 library for arbitrary precision floating-point arithmetic and verified numerical computation.
authors:
  - Robert Joseph George (Caltech)
  - Will Adkisson (Washington University in St. Louis)
  - Anima Anandkumar (Caltech)
---

FloatLib supports IEEE binary and decimal formats, posits with exact quire accumulation, and low precision formats for machine learning. Its arithmetic implementations share integer kernels and rounding theory, with proofs connecting executable operations to their numerical specifications.

- **Proof by computation.** [`float_decide`](#/chapter/proof-by-computation) is a fast way to prove floating-point equalities directly in Lean's kernel.
- **Custom formats.** [Define a format](#/chapter/using-the-library/numerical-formats) with your own field widths, encodings and rounding rules through the shared numerical interfaces.
- **Rounding and error bounds.** Apply [correct-rounding theorems, half-ulp bounds and Sterbenz's lemma](#/chapter/the-mathematics-of-rounding) to executable arithmetic under their stated hypotheses.
- **Certified numerical bounds.** Use [`interval`](#/chapter/proving-numerical-bounds) to prove real inequalities involving arithmetic and elementary functions, polynomial bounds over a whole domain from coefficients, or that [a set of constraints has no point](#/chapter/proving-numerical-bounds/infeasible-constraints).
- **Roundoff analysis.** Use [`roundoff`](#/chapter/proving-numerical-bounds/roundoff-error-in-a-floating-point-program) to derive forward and [backward](#/chapter/proving-numerical-bounds/backward-error) error bounds for configured binary programs.
- **Native Lean floats.** If your code already uses `Float32` or `Float`, you can [derive a bound for the program you wrote](#/chapter/proving-numerical-bounds/branches-pattern-matching-and-native-arithmetic). The guide works through `a * x + y` on `Float32`, then uses `#roundoff_check` to inspect the bound at inputs you choose.
- **Special functions.** How accurately can we compute the error function? For a finite input in an IEEE binary format, we [bound the error even when we can't certify the last bit](#/chapter/elementary-functions/enclosures-for-the-error-function). We also have bounds for the normal distribution function and Bessel functions.
- **Computing in a wider format.** If you widen two operands, multiply them and round back, when do you get the same bits as a multiplication in the original format? Our [casting theorems](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/THEOREMS.md#casting-and-exact-widening) give conditions for both addition and multiplication.
- **IEEE behavior.** Reason about [signed zeros, infinities, NaNs and exception flags](#/chapter/ieee-binary-formats), including their encodings and propagation rules, and use the [IEEE 754-2019 operation table](#/chapter/ieee-binary-formats/ieee-754-2019-operation-coverage) to find the binary or decimal implementation and the corresponding theorems.

The [guide](#/chapter/using-the-library) introduces the library and develops its algorithms and proofs through checked Lean examples. The [performance chapter](#/chapter/performance) compares the implementations with other numerical libraries, and the [validation chapter](#/chapter/external-validation) describes independent tests against MPFR, SoftFloat, posit libraries and published format tables.

We'd love to see what you build with FloatLib :) If you try it, have questions or want to contribute a format, proof or example, please [reach out](https://github.com/lean-dojo/FloatLib/issues). The [contributing guide](https://github.com/lean-dojo/FloatLib/blob/main/CONTRIBUTING.md) explains how to get started.
