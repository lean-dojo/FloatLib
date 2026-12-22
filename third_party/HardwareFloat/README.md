# FloatLib and lean-hardware-float

[lean-hardware-float](https://github.com/kim-em/lean-hardware-float), by Kim Morrison, models floating point bit for
bit as x86-64 (SSE, FMA3 and x87) and AArch64 (A64) compute it. This package connects it to FloatLib. It's
optional: nothing in FloatLib imports it, and only this package fetches lean-hardware-float (tag `v4.37.0`, the same
Lean version as FloatLib).

```bash
lake -d third_party/HardwareFloat build                     # the library
lake -d third_party/HardwareFloat exe hardwareFloatCheck    # the compiled comparison
```

```lean
import FloatLib
import FloatLibHardware
import X86Float
open FloatLib.Floats FloatLib.HardwareFloat

#eval binary64OfBits (X86Float.F64.add (binary64ToBits 0.1) (binary64ToBits 0.2))
```

## What is proved

For every IEEE format with at least two fraction bits, `add`, `sub`, `mul`, `div`, `sqrt` and `fma` agree on all
words, NaNs and infinities included, in every rounding mode the two libraries share. That is one theorem,
`operationsAgree`, over the format and over any architecture policy that keeps subnormal numbers, does not signal
underflow for exact tiny results (`exactTinyUnderflow = false`), and whose NaN rules return a NaN exactly
when an operand is a NaN, have a NaN default, and raise only invalid, exactly when an operand is signaling
(`Conforms`). The concrete x86, AArch64 and x87 policies satisfy it. The formats of the two architectures are instances:

| Format | x86 | AArch64 |
| --- | --- | --- |
| binary16 | `x86F16_agrees` (SSE rules) | `aarch64F16_agrees` |
| bfloat16 | `x86BF16_agrees` (SSE rules) | `aarch64_bfloat16_agrees` (generic A64 rules) |
| binary32 | `x86F32_agrees` | `aarch64F32_agrees` |
| binary64 | `x86F64_agrees` | `aarch64F64_agrees` |
| binary128 | no named instance | `aarch64_binary128_agrees` (generic A64 rules) |
| x87 80-bit | `x87Extended_agrees`, `x87_encodings_agree` | none |

"Agree" is the relation `Agrees`: equal words unless both results are NaNs, and equal values of the five IEEE flags
(inexact, underflow, overflow, divide-by-zero, invalid). AArch64 detects tininess before rounding, so its underflow
flag is compared with FloatLib's underflow in `towardZero`, whatever the mode of the call. `fma` has one exception, listed below.

Not every row is an instruction:

* SSE has no scalar arithmetic in binary16 or bfloat16. lean-hardware-float applies the SSE rules there, and says that
  this does not model the F16C, AVX512-FP16 or AVX512-BF16 instructions.
* A64 has no scalar arithmetic in bfloat16 or binary128. The pinned tag names none of these six arithmetic operations
  for them, so the theorems are about its A64 specification at those formats.
* The pinned tag has the x87 policy, encodings, loads and stores, but no x87 arithmetic. The theorems are about its
  generic specification under that policy with 64-bit precision, and `Operations.runExplicit`, which reads and writes
  the 80-bit encodings around it, is ours. x87 has no fused instruction, so its `fma` is only the specification.

| Module | Statements |
| --- | --- |
| `FloatLibHardware.Conversion` | `toHardware` and `ofHardware` copy the word and are inverse to each other, also for the configured types (`binary32ToBits`, `binary32OfBits` and the same for the other formats) |
| `FloatLibHardware.Value` | Every word of an IEEE format has the same sign, exponent and fraction fields, the same class (`isNaN_toHardware` and its siblings), and the same exact value (`toRat?_toHardware`, `toReal_eq_toHardware`) in both libraries |
| `FloatLibHardware.Extended` | The x87 encodings: which ones FloatLib has, their values, and the operations on them |
| `FloatLibHardware.Rounding`, `Tininess` | Both libraries round to the same magnitude before overflow (`signRat_mul_rmag_eq_roundAt`) and find the same results tiny (`isTiny_iff_tinyAfterRounding`) |
| `FloatLibHardware.Status` | Two results that each round one nonzero real once have the same word and the same flags (`HardwareDelivers.agrees`) |
| `FloatLibHardware.Special`, `Division`, `SquareRoot` | The agreement of each operation (`add_agrees`, `div_agrees`, `sqrt_agrees` and their siblings) |
| `FloatLibHardware.Architectures` | `operationsAgree` and its instances |

## What is checked

Nothing in the table above is only checked. `hardwareFloatCheck` runs the compiled code of both libraries, which the
theorems are not about, and tests the same relation. It compares two models, not processor instructions. This is
`hardwareFloatCheck 2000 1` (the defaults), with no failures:

| Format | Rules | Boundary comparisons | Random comparisons |
| --- | --- | --- | --- |
| binary16 | x86, AArch64 | 2,283,894 | 180,000 |
| bfloat16 | x86, AArch64 | 2,283,894 | 180,000 |
| binary32 | x86, AArch64 | 2,283,894 | 180,000 |
| binary64 | x86, AArch64 | 2,283,894 | 180,000 |
| binary128 | AArch64 | 1,015,064 | 80,000 |
| x87 80-bit | x87 | 1,268,830 | 100,000 |

x86 and x87 run in five rounding modes (the four of `MXCSR` and round to nearest away) and AArch64 in the four of
`FPCR`. Where lean-hardware-float has compiled operations the check runs those, and elsewhere its integer
implementation. The x87 operands are canonical 80-bit encodings. It also checks that the configured types
(`Binary32` and so on) return the same words. The two arguments are the number of random rounds and the seed.

## Where the two differ

* **NaN words.** SSE returns the first NaN operand and its default NaN has the sign bit set. AArch64 prefers a
  signaling operand, looks at the addend of `fma` first, and its default NaN has a clear sign bit. x87 prefers a
  quiet operand and then the larger significand. FloatLib has its own selection rule and its default NaN also has a
  clear sign bit. So `Agrees` only asks that both results are NaNs.
* **Underflow.** FloatLib and x86 decide tininess after rounding, AArch64 before. The AArch64 flag in any mode is
  FloatLib's underflow flag for the same operation in the mode `.towardZero`, and that is what `Agrees` compares.
* **`0 * inf + NaN`.** With a quiet NaN addend, FloatLib and AArch64 raise invalid and x86 and x87 don't. The
  x86 and x87 `fma` theorems say exactly that (`FmaAgrees`): on those operands the result has no invalid flag, and
  it agrees once the flag is added.
* **Denormal flag.** x86 and x87 also report subnormal operands. FloatLib has no such flag and `Agrees` does not
  compare it.
* **AArch64 settings.** The theorems assume that flushing to zero (`FZ`, `FZ16`) and the underflow trap (`UFE`) are
  off, as in the default environment.
* **x87 encodings.** x87 stores the integer bit of the significand, and FloatLib's format with the same values
  (`x87Extended`, 15 exponent and 63 fraction bits) does not. The canonical encodings correspond one to one. A
  pseudo-denormal is read as the normal number of the same value, so its own encoding is not recovered. Unnormals,
  pseudo-infinities and pseudo-NaNs have no FloatLib value, and the theorems do not cover them.
* **Modes.** FloatLib's `.away` has no counterpart in lean-hardware-float, whose round to odd has none in FloatLib.
