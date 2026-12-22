# What FloatLib trusts

A theorem of the library is checked by Lean's kernel. This file lists everything else that a
claim about FloatLib rests on, with the reason each item is trusted and the check that watches
it. `tests/checks/trust-surface.sh` holds the exact per-file counts of the source-level items
and fails when one is added, and `tests/FloatLibTests/Conformance/Trust/Axioms.lean` audits the
compiled declarations. The script reads the code outside comments and string text. Lean
interpolates a string after `s!`, `m!`, `throwError` and other macros, which the source alone
does not show, so the script reads each string with a brace both ways, as plain text and with
its brace groups as code, and counts a word that is code in either reading. It reads the
lakefiles too, Lean and TOML ones, with their string text as code, since a lakefile passes
options and compiler arguments in strings.

## Proofs

| Item | Reason | Check |
| --- | --- | --- |
| Lean's kernel, with its native arithmetic on natural-number literals | Every proof, and every proof by evaluation (`decide +kernel`, `float_decide`, `lane_decide`), is a term this kernel accepts. | `FLOATLIB_RUN_INDEPENDENT_CHECKER=1 bash tests/verify.sh` gives every compiled declaration of the library to the kernel once more, one module per process, and fails on a constant that is an axiom (`tests/checks/kernel-replay.sh`). `benchmarks/kernel/checkers.sh` gives five families of proofs by evaluation to the proof checkers that ship with Lean: `leanchecker`, `leanchecker-paranoid` and `con-ron`, which is written independently of Lean's kernel, accept all five. `nanoda_bin`, also independent, accepts four and gave no verdict on the fifth within the limits of the run (`benchmarks/kernel/checkers.csv`, one run with Lean v4.36.0) |
| The axioms `propext`, `Classical.choice`, `Quot.sound` | Mathlib's real analysis uses them. No other axiom is accepted. | `Trust/Axioms.lean` fails on any other axiom in the loaded library declarations, and its imports reach every library module but the unchecked host-FPU one; `trust-surface.sh` checks that reach, rejects `sorry`, `sorryAx`, `admit`, the `axiom` keyword wherever it stands in code and `Declaration.axiomDecl` in every source, and fails if the kernel holds a constant of the library as an axiom, private ones included. The source scan also rejects the three ways to add a declaration without the kernel's check: the option `debug.skipKernelTC`, `addDeclWithoutChecking` and `addDeclCore`. A theorem added that way is not an axiom, so the compiled axiom audit alone does not detect it; the kernel replay of the row above (`kernel-replay.sh`) is a separate check. An axiom that a program builds at run time, for example from a command string that it passes to `elabCommand`, has none of these tokens and is caught only by these compiled checks: in every library module, and in the test declarations that `Trust/Axioms.lean` audits. In the other tests, benchmarks and site sources nothing catches it |
| Hypotheses of theorems | Finiteness, range, IEEE-descriptor and fresh-randomness conditions are premises of the statements, never axioms. | the statements |

## Compiled code

A refinement theorem equates Lean definitions. What runs is the code that Lean's compiler and
the C compiler produce from them, and no theorem covers those compilers or the hardware.
Registration trusts imported modules whose root is `Init`, `Std` or `Lean` to come from the
toolchain. The name alone does not authenticate the package.

| Item | Reason | Check |
| --- | --- | --- |
| `@[csimp]` replacements | The compiler may replace one constant by another. The equation is about their Lean definitions, not their machine code. | `@[compiler_optimize]` follows every visible equation for each constant it reaches, including earlier equations for the same constant. It rejects unsafe or partial proofs and proofs with disallowed axioms. It follows equation targets even for toolchain constants, but does not inspect bodies or `@[implemented_by]` targets of constants declared in modules rooted at `Init`, `Std` or `Lean`. The library axiom audit also checks its `@[csimp]` theorems. |
| `@[implemented_by]` on the posit decoder `Posit.Model.toDyadic?` | The one-pass decoder is proved equal to the transparent one (`Internal.toDyadic?_eq`), registered with `@[replacement_proof]`. | The audit checks equality of the two endpoints at every universe instance and on all arguments. `trust-surface.sh` allows this one site in the library. |
| Backends registered with `@[compiler_optimize]` | A candidate carries the proof `run = spec`. The `reference` form uses `Certified.reference` at the operation's full type; registration checks the operation and constructor. Outside the toolchain roots it refuses `@[extern]` calls and requires an equality proof for `@[implemented_by]`, except for the tag read below. | `Util/Provenance.lean` can read only bodies and equations visible at registration. It cannot recover an unexported body or a local equation no longer in scope. Separately, `trust-surface.sh` checks even private library constants for declarations the kernel holds as axioms; this does not reconstruct compiled dependencies. |
| Lean's generated `T.ctorIdx._impl` | Compiled code reads a constructor tag instead of evaluating `T.ctorIdx`. Lean supplies no equality theorem for this read; it is part of the trust in code generation. | `Provenance.isGeneratedCtorIdx` recognizes the pair by its names, type and both bodies. Outside the toolchain roots this is the only unproved `@[implemented_by]` exception. The library audit counts the generated pairs. |
| `Configured.NativeFPU.Unchecked` | Host binary32 and binary64 operations, for callers who ask for them by name. No refinement theorem mentions them and no planner candidate uses them. | the import is allowed in three files; `check native` compares them with the software path |
| Arithmetic of `Native.Half` and `Native.BFloat16` | The operation runs in host binary32, then its result is narrowed. FloatLib proves the narrowing, widening and NaN normalization rules. It does not prove that host arithmetic followed by narrowing implements the destination operation. | `check native` compares add, sub, mul, div, sqrt, negation and comparisons with the software models on random words, square root on every word, the four operations on every pair of words of the two lowest bfloat16 exponent fields, and every bfloat16 product and quotient of either sign whose magnitude is between `2^-152` and `2^-124`, which includes every one whose binary32 intermediate is subnormal. These examples do not verify the host floating-point environment. |
| Elementary functions of the native carriers and of Lean's `Float` | Host library calls. They carry no rounding guarantee. | none |
| `roundoff` theorems about programs on `Float32` and `Float` | The laws that move the imports `ExecFloat.Binary.ofFloat32` and `ofFloat` through `+`, `-`, `*`, `/`, the square root, negation, the absolute value, the four extrema, the fused multiply-add, scientific literals and the conversions of naturals and integers, and the laws that read `<`, `≤`, `==`, `isNaN` and `isInf` of native values as the comparisons and tests of the imports, are theorems about Lean's logical model of the native types. For negation and subtraction, the unrestricted word equalities canonicalize the software result's NaN; they do not preserve an arbitrary payload. That the compiled program and the processor compute what the logical model says is a separate assumption. `roundoff` refuses `Float32.exp` and the other host library functions, and says so. | `tests/FloatLibTests/Tactic/Roundoff/Native.lean` pins the statements and the refusal; `check native` compares native execution with the software path |

## Proof automation and tooling

| Item | Reason | Check |
| --- | --- | --- |
| `native_decide` in 47 test sites | Finite checks of execution boundaries, faster by compiled evaluation. They trust the compiler for that check. The library's proofs use none. | `trust-surface.sh` checks the per-file counts. The axiom audit rejects the extra axioms generated by native evaluation in library proofs. |
| `unsafe` evaluation in `Tactic/FloatInfo/Inspection.lean`, `Tactic/Roundoff/Extension.lean`, `Tactic/Roundoff/Check.lean`, `Tactic/Refines.lean` and `site/tooling/ExportNodes.lean` | Each evaluates a declaration at elaboration time to display a plan, read a registered extension, run a program at inputs for the report of `#roundoff_check`, choose the proof that `decide_refines` and `#refines` build (`#refines` then has the kernel check that proof as an auxiliary theorem), or export the site. None produces a proof term the kernel does not check. | counted per file by `trust-surface.sh` |
| The report of `#roundoff_check` | It runs the compiled program in Lean's interpreter and evaluates the reference and the bound of a generated theorem with the rational enclosures of `FloatLib.Numerics.Interval`, taking the premises as given. It is a report at the inputs it names. It proves nothing and no theorem depends on it. | `tests/FloatLibTests/Tactic/Roundoff/Check.lean` pins its reports |
| The reference that `roundoff` states a bound against | The kernel checks the generated theorem. That its reference is the intended exact computation rests on the conditions listed under "Trust assumptions" in `Tactic/Roundoff.lean`. | the statement is printed for the reader |
| `kernel_twin` and `cover%` | Elaboration computes a candidate program or finite cover; the kernel checks its equality proof or coverage proof. Neither command supplies an axiom. | `KernelTwin.lean`, `KernelComplex.lean`, and the audit of all their declarations |
| `KernelCheck.prove`, which `float_decide` and the closed checks of `interval` call | It rewrites a statement with the `@[kernel_optimize]` equations, whose registration checks that they use only the three standard axioms, and with the lemmas a caller names, which bring their own axioms. The kernel then checks what is left as a fresh auxiliary lemma, `of_decide_eq_true` applied to `Eq.refl true`. A previously stored proof of the same statement cannot replace this check. It adds no trusted item and no axiom. | `tests/FloatLibTests/Tactic/KernelCheck.lean`, and the audit of all the library's declarations |
| Cost estimates of the planner and declared kernel costs | They choose among proved candidates. A wrong estimate costs speed. | `AutomaticDispatch.lean` pins the selections |

## Evidence that is not proof

Comparisons with MPFR, GNU MPC, CPython's `cmath`, SoftFloat, SoftPosit, Flocq, Arb and other
libraries, the native regression suites, and every timing are tests and measurements. They can
show a disagreement; they prove nothing. The stochastic-rounding theorems assume fresh,
independent entropy at every rounding; no theorem covers a random-number generator.
