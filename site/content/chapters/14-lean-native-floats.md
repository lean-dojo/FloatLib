---
number: "14"
slug: lean-native-floats
title: "Lean's native floats"
summary: "Native and software floating-point representations in Lean, with conversion theorems and the execution assumptions behind host arithmetic."
phases: [trust]
---

We can convert a native `Float32` to FloatLib's `Binary32` and back while preserving the bits of every finite value. A NaN gives us a different experiment. Reading `0x7f812345` into Lean's `Float32` and writing it back gives `0x7fc00000`.

Where did the payload `0x012345` go? In Lean's logical model, `Float32.ofBits` already maps this signaling NaN to the canonical quiet NaN. The equality below is a kernel proof. Printing the hexadecimal word is a separate observation of the compiled runtime. FloatLib's software representation can keep the original payload.

## Lean's native floating-point types

To explain the word we read back, we begin with the logical definition of `Float32`. This is the model Lean uses when it checks a proof. We will come back to the native operations when we run compiled code. The logical models were introduced in Lean 4.33, and Lean 4.34 connects signed integer conversions to them [@lean434Release]. In the model, a `Float32` contains a `Float32.Model`: a `UInt32` word together with a validity proof. The type `Float` has the corresponding structure over `UInt64`. Logical arithmetic decodes the operands, computes the result, rounds to nearest even and encodes the result again.

Lean uses `@[extern]` to connect these definitions to runtime implementations. Compiled `Float32.add` uses C floating-point addition, and `Float32.sqrt` calls `sqrtf`. The logical definitions support kernel proofs. Comparing their results with compiled calls also exercises the runtime and the processor.

The first three equalities hold by unfolding the logical definitions with `rfl`. The fourth computes the NaN word in the kernel. The two helpers print stored words in hexadecimal.

```lean
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- Print a 32-bit word as eight hexadecimal digits. -/
def hex32 (w : UInt32) : String :=
  let digits := String.ofList (Nat.toDigits 16 w.toNat)
  "0x" ++ "".pushn '0' (8 - digits.length) ++ digits

/-- Print a 64-bit word as sixteen hexadecimal digits. -/
def hex64 (w : UInt64) : String :=
  let digits := String.ofList (Nat.toDigits 16 w.toNat)
  "0x" ++ "".pushn '0' (16 - digits.length) ++ digits

example (a b : Float32) : a + b = Float32.ofModel (a.toModel + b.toModel) := rfl
example (a b : Float) : a * b = Float.ofModel (a.toModel * b.toModel) := rfl
example (bits : UInt32) :
    Float32.ofBits bits = Float32.ofModel (Float32.Model.ofBits bits) := rfl

example : (Float32.ofBits 0x7f812345).toBits = 0x7fc00000 := by decide

#eval hex32 (Float32.ofBits 0x7f812345).toBits
-- "0x7fc00000"
```

## Agreement on finite computations

We can compare the implementations on a sum whose value depends on the placement of parentheses. In binary32, $(x + y) + z$ and $x + (y + z)$ can differ, because each step rounds. We can make the two orders disagree by choosing $x = 2^{25}$, $y = -2^{25}$ and $z = 1$. Binary32 values just toward zero from $-2^{25}$ are 2 apart, so $y + z = -33554431$ ties between $-33554432$ and $-33554430$, and nearest-even rounds it back to $y$. So $x + (y + z)$ is 0 while $(x + y) + z$ is 1. If we run both orders on both sides,

```lean
def big : Float32 := Float32.ofBits 0x4c000000
def negBig : Float32 := Float32.ofBits 0xcc000000
def one : Float32 := Float32.ofBits 0x3f800000

#eval (big + negBig) + one
-- 1.000000
#eval big + (negBig + one)
-- 0.000000

def sBig : Binary32 := ExecFloat.Binary.ofBits32 0x4c000000
def sNegBig : Binary32 := ExecFloat.Binary.ofBits32 0xcc000000
def sOne : Binary32 := ExecFloat.Binary.ofBits32 0x3f800000

#eval (sBig + sNegBig) + sOne
-- 1
#eval sBig + (sNegBig + sOne)
-- 0
#eval hex32 ((big + negBig) + one).toBits == hex32 (ExecFloat.Binary.toBits32 ((sBig + sNegBig) + sOne))
-- true
#eval hex32 (big + (negBig + one)).toBits == hex32 (ExecFloat.Binary.toBits32 (sBig + (sNegBig + sOne)))
-- true
```

we get the same 1 and 0 from both. The printouts differ, so the last two lines compare encoded words, and both are `true`.

That's one sum. Our native comparisons cover the corners: ties, cancellation, signed zeros, subnormals (tiny numbers below the normal range), normal boundaries, overflow, infinities and NaNs. They check ordinary FloatLib operations against their software kernels (the integer routines behind each operation), the guarded host calls at the end of this chapter against software, and bit conversions through Lean's native types, and all passed with zero mismatches. But they're tests, and they exercise the compiler, runtime, processor and process settings at once, so passing on one machine doesn't show agreement for every operand and environment. The [validation chapter](#/chapter/external-validation) explains their scope.

## NaN encodings and payloads

Two implementations can return NaNs with different stored words. A binary32 NaN's fraction field, the low bits of its word, carries payload bits and the quiet/signaling distinction (a quiet NaN passes through arithmetic, a signaling one flags an invalid operation when used), and `Float32.ofBits` canonicalizes it, so two implementations can return different NaN encodings while satisfying their respective specifications. `rawDisagreements32` runs a raw host operation and a software operation on fourteen input pairs, two of them with NaN operands, and returns the pairs whose output words differ:

```lean
/-- The fourteen binary32 operand pairs of `tests/FloatLibTests/Fixtures/NativeIEEE.lean`. -/
def pairs32 : List (UInt32 × UInt32) :=
  [ (0x3f800000, 0x40000000), (0x3f800000, 0x33800000), (0x3f800001, 0xbf800000)
  , (0xbf800000, 0x3f800000), (0x00000001, 0x00000002), (0x80000001, 0x00000001)
  , (0x00800000, 0x3f000000), (0x007fffff, 0x00000001), (0x007fffff, 0x00800000)
  , (0x7f7fffff, 0x7f7fffff), (0x00000000, 0x80000000), (0x7f800000, 0x3f800000)
  , (0x7fc12345, 0x3f800000), (0x7f812345, 0xff800000) ]

/-- Pairs on which a raw host operation and the proved kernel return different bits. -/
def rawDisagreements32 (host : Float32 → Float32 → Float32)
    (soft : Binary32 → Binary32 → Binary32) : List (String × String) :=
  pairs32.filterMap fun (a, b) =>
    let hostBits := (host (Float32.ofBits a) (Float32.ofBits b)).toBits
    let softBits :=
      ExecFloat.Binary.toBits32 (soft (ExecFloat.Binary.ofBits32 a) (ExecFloat.Binary.ofBits32 b))
    if hostBits == softBits then none else some (hex32 a, hex32 b)

#eval rawDisagreements32 (· + ·) (· + ·)
-- [("0x7fc12345", "0x3f800000"), ("0x7f812345", "0xff800000")]
#guard rawDisagreements32 (· - ·) (· - ·) == rawDisagreements32 (· + ·) (· + ·)
#guard rawDisagreements32 (· * ·) (· * ·) == rawDisagreements32 (· + ·) (· + ·)
#guard rawDisagreements32 (· / ·) (· / ·) == rawDisagreements32 (· + ·) (· + ·)

#eval hex32 (Float32.ofBits 0x7fc12345 + Float32.ofBits 0x3f800000).toBits
-- "0x7fc00000"
#eval hex32 (ExecFloat.Binary.toBits32
  (ExecFloat.Binary.ofBits32 0x7fc12345 + ExecFloat.Binary.ofBits32 0x3f800000))
-- "0x7fc12345"
```

On these inputs all four operations disagree on exactly the two pairs that contain a NaN operand. The three checks compare the pairs themselves, not just their count. The other twelve pairs agree on this machine, including division of positive zero by negative zero. Think about the quiet-NaN addition. On the logical native side `Float32.ofBits` turns `0x7fc12345` into `0x7fc00000` before anything else happens, while the software branch takes it unchanged, so each propagates a NaN with a different payload.

## Conversions between native and software formats

We first relate the conversion functions to Lean's logical model. The resulting theorems specify how a native value is represented on either side of a conversion. For `Binary32`, [[FloatLib.Floats.ExecFloat.Binary.ofFloat32]] imports a native value as its `toBits` word and [[FloatLib.Floats.ExecFloat.Binary.toFloat32]] exports through `Float32.ofBits`. For `Binary64`, `ofFloat` and `toFloat` do the same. All four take FloatLib's other configured binary formats too, casting with `Model.cast` and, when the destination can't hold the value, rounding once in their `mode` option. The type Lean expects at each spot picks the format. Start with one tenth in `BFloat16`, a small machine-learning format, and we get

```lean
#eval ExecFloat.Binary.toFloat (0.1 : BFloat16)
-- 0.100098
#eval ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofFloat 0.1 : BFloat16)
-- 15821
#eval ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofFloat 0.1 (mode := .down) : BFloat16)
-- 15820
```

The nearest bfloat16 value is $205/2048$, greater than one tenth. Rounding down selects the preceding word, 15820. For `Binary32` and `Binary64` we prove that importing keeps the stored word and exporting gives the value back:

```lean
example (x : Float32) :
    ExecFloat.Binary.toBits32 (ExecFloat.Binary.ofFloat32 x) = x.toBits :=
  ExecFloat.Binary.toBits32_ofFloat32 x

example (x : Float) :
    ExecFloat.Binary.toBits64 (ExecFloat.Binary.ofFloat x) = x.toBits :=
  ExecFloat.Binary.toBits64_ofFloat x

example (x : Float32) :
    ExecFloat.Binary.toFloat32 (ExecFloat.Binary.ofFloat32 x : Binary32) = x :=
  ExecFloat.Binary.toFloat32_ofFloat32 x

example (x : Float) :
    ExecFloat.Binary.toFloat (ExecFloat.Binary.ofFloat x : Binary64) = x :=
  ExecFloat.Binary.toFloat_ofFloat x

example (v : Binary32) :
    ExecFloat.Binary.ofBits32 (ExecFloat.Binary.toBits32 v) = v :=
  ExecFloat.Binary.ofBits32_toBits32 v

#eval ExecFloat.Binary.toFloat32 (ExecFloat.Binary.ofBits32 0x3fc00000)
-- 1.500000
#eval hex32 (ExecFloat.Binary.toBits32 (ExecFloat.Binary.ofBits32 0x7f812345))
-- "0x7f812345"
#eval hex32 (ExecFloat.Binary.toFloat32 (ExecFloat.Binary.ofBits32 0x7f812345)).toBits
-- "0x7fc00000"
```

From the native side, nothing is lost: [[FloatLib.Floats.ExecFloat.Binary.toFloat32_ofFloat32]] covers every value, signed zeros, infinities and Lean's canonical NaN included. From a FloatLib word, though, a NaN loses its payload at the border. The last theorem keeps every bit through `ofBits32` and `toBits32`, but exporting the signaling word `0x7f812345` through `toFloat32` gives the canonical quiet NaN `0x7fc00000`, as [[FloatLib.Floats.ExecFloat.Binary.ofFloat32_toFloat32]] specifies, while the finite `0x3fc00000` comes out as 1.5.

## Integer conversions

When can we convert an integer to a float and recover it exactly? We need to check the precision on the way into the float and the range on the way back. The theorems here are stated for descriptors, FloatLib's records of a format's layout, and a conventional IEEE descriptor has the standard's encoding and exponent bias. Going into a float, Lean's integer constructors round once to nearest-even. [[FloatLib.Floats.Formats.BinaryInterchange.Model.ofModel_ofInt_eq_roundDyadic]] identifies the result word for every conventional IEEE descriptor; the native cast does not return rounding flags. For signed machine integers, [[FloatLib.Floats.Formats.BinaryInterchange.Model.ofModel_ofInt_eq_convertFromInt]] relates this result to `ExecDType.convertFromInt`. Its native instances take `Int8` through `Int64`, or `ISize`, to either float width. Unbounded `Int` uses dyadic rounding directly. For `Nat` the bridge is [[FloatLib.Floats.Formats.BinaryInterchange.Model.ofModel_ofNat_eq_ofRat]]: round the rational number with denominator one.

That's the nice part: even an input bigger than a machine word keeps its full magnitude until the final rounding. Here are three of the theorems. An `Int64` may need rounding into binary32, as in the first, and the next two take any `Int` and Lean's NaN:

```lean
open FloatLib.Numerics.Representations in
example (n : Int64) :
    ExecFloat.Binary.toModel (ExecFloat.Binary.ofFloat32 n.toFloat32 : Binary32) =
      ExecDType.convertFromInt FloatFormat.binary32
        (⟨n.toBitVec⟩ : FixedInt 64) (mode := .nearest) :=
  ExecFloat.Binary.toModel_ofFloat32_int64ToFloat32 n

example (n : Int) :
    ExecFloat.Binary.toModel (ExecFloat.Binary.ofFloat n.toFloat : Binary64) =
      Model.roundDyadic FloatFormat.binary64 (FloatLib.Numerics.Dyadic.ofScaledInt n 0) :=
  ExecFloat.Binary.toModel_ofFloat_convertFromInt n

example :
    ExecFloat.Binary.toModel (ExecFloat.Binary.ofFloat32 Float32.nan : Binary32) =
      Model.canonicalNaN FloatFormat.binary32 :=
  ExecFloat.Binary.toModel_ofFloat32_nan
```

Going back to a signed integer, Lean truncates toward zero and clamps the result to the destination's range. NaN maps to zero and each infinity to the corresponding endpoint. The range check applies to the truncated integer, so `127.75` converts to the `Int8` value 127. Here `by decide` checks each case by computing it:

```lean
example : (Float32.ofBits 0xbfe00000).toInt8 = (-1 : Int8) := by decide
example : (Float32.ofBits 0x42ff8000).toInt8 = (127 : Int8) := by decide
example : Float32.nan.toInt8 = (0 : Int8) := by decide
example : Float32.inf.toInt8 = (127 : Int8) := by decide
```

FloatLib's `ExecDType.convertToIntegerExactSaturating` follows that policy, and its agreement theorems tie it to the checked `ExecDType.convertToIntegerExact`, which returns the same integer whenever the truncated value fits and an error on overflow, infinity or NaN.

## Arithmetic refinement theorems

For arithmetic operations, each implementation computes its own result. Lean's `UnpackedFloat` algorithms, named for floats unpacked into their pieces, take a format argument, so the arithmetic bridge reaches past the two host widths to every descriptor that satisfies FloatLib's IEEE format conditions. Underneath, [[FloatLib.Floats.Formats.BinaryInterchange.Model.ieeeToDyadic?_eq_unpackedToDyadic?_toModel]] shows the two models read the same exact dyadic value, a number of the form $m \cdot 2^e$ with integers $m$ and $e$, and [[FloatLib.Floats.Formats.BinaryInterchange.Model.toReal_eq_unpackedToReal_toModel]] lifts that to real values. For addition this agreement is word equality on the imports of *any* two native operands:

```lean
example (x y : Float32) :
    (ExecFloat.Binary.ofFloat32 (x + y) : Binary32) =
      ExecFloat.Binary.ofFloat32 x + ExecFloat.Binary.ofFloat32 y :=
  ExecFloat.Binary.ofFloat32_add x y
```

This compares more than real values: it tells the two signs of zero apart and specifies the result of adding opposite infinities. Multiplication, division and fused multiply-add have the same all-input guarantee at both native widths. For finite operands `ofFloat32_sub_of_isFinite` and `ofFloat_sub_of_isFinite` give raw-word equality; in general the [subtraction row](#/chapter/lean-native-floats/which-native-operations-have-a-bridge) compares the canonicalized difference. In real values, [[FloatLib.Floats.Formats.BinaryInterchange.Model.toReal_ofModel_add_finite_eq_roundAt]] says that for finite nonzero inputs and a finite result, Lean's rounded sum has value $\operatorname{roundAt}_{\mathrm{fmt}}(\operatorname{value}(x)+\operatorname{value}(y))$, the exact sum rounded once in the format.

### Square root

Square root agrees for **every input**, negative zero, negative arguments, infinities and NaNs included. Taking FloatLib's certified square root before exporting, or Lean's logical one after, gives the same value:

```lean
example (x : Binary32) :
    ExecFloat.Binary.toFloat32 (ExecFloat.sqrt x) =
      (ExecFloat.Binary.toFloat32 x).sqrt :=
  ExecFloat.Binary.toFloat32_sqrt x
```

We get [[FloatLib.Floats.ExecFloat.Binary.toFloat32_sqrt]] and its binary64 counterpart from one theorem for every conventional IEEE descriptor. NaNs get canonicalized at the native boundary, and every other result bit agrees, sign of zero included. The compiler can also evaluate Lean's model square root through FloatLib's proved integer kernel, thanks to [[FloatLib.Floats.Formats.BinaryInterchange.Model.NativeModelSqrt.unpackedSqrt_eq_sqrt]].

### Multiplication and division

For [multiplication and division](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/Formats/BinaryInterchange/Arithmetic/LeanModel.lean) the real-valued conclusions are fussier. They need a provisional exponent, from the result Lean computes before rounding, that meets Lean's `roundWithAccuracy` precondition and, for division, a nonzero provisional quotient from `divCore`. Operands unpacked from format words always meet the first, and division doesn't need the second. So for a conventional IEEE descriptor the [format-word theorems](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/Formats/BinaryInterchange/Arithmetic/LeanModel/MulDiv.lean) need only a finite result, plus a finite divisor for division, and conclude $\operatorname{roundAt}_{\mathrm{fmt}}(\operatorname{value}(x)\cdot\operatorname{value}(y))$ and $\operatorname{roundAt}_{\mathrm{fmt}}(\operatorname{value}(x)/\operatorname{value}(y))$. The smallest positive binary64 number, a subnormal, divided by `1.5` rounds back to itself, even though its provisional quotient is zero:

```lean
example : Float.ofBits 0x0000000000000001 / 1.5 = Float.ofBits 0x0000000000000001 := rfl

example :
    (Float.ofBits 0x0000000000000001).toModel.unpack = .finite .positive 1 (-1074) (by decide) ∧
    (1.5 : Float).toModel.unpack = .finite .positive (3 * 2 ^ 51) (-52) (by decide) ∧
    (Float.Model.UnpackedFloat.divCore Float.Model.Format.binary64
      1 (-1074) (3 * 2 ^ 51) (-52)).1 = 0 :=
  ⟨rfl, rfl, by decide⟩
```

These proofs use Lean's logical definitions. They do not check the external functions or hardware instructions that a compiled native call uses.

## Formats, rounding directions and status

The preceding examples used the native widths and default rounding. FloatLib also exposes the choice of format, the rounding direction and the status returned by the operation. Each choice affects what the refinement theorem states.

### Additional formats

Lean's native types give us binary32 and binary64, and FloatLib's descriptor also covers smaller, wider and custom layouts. If we divide one by three in a few of them,

```lean
#eval (1 : Float32) / 3
-- 0.333333
#eval (1 : Binary32) / 3
-- 0.33333334
#eval (1 : Binary16) / 3
-- 0.3333
#eval (1 : Binary64) / 3
-- 0.3333333333333333
#eval hex64 ((1 : Float) / 3).toBits == hex64 (ExecFloat.Binary.toBits64 ((1 : Binary64) / 3))
-- true
```

we can see the precision of each. The host prints six decimals, which doesn't say which value it stored, while FloatLib prints the shortest decimal that reads back as the stored quotient. We can ask for the exact value with `((1 : Binary16) / 3).format (style := .exact)`, which prints $0.333251953125$. In the last line the host and FloatLib binary64 quotients are the same word.

### Choice of rounding direction

FloatLib also takes the rounding direction as an argument, right there in the call. Its named operations [[FloatLib.Floats.ExecFloat.Binary.add]], `sub`, `mul`, [[FloatLib.Floats.ExecFloat.Binary.div]], `fma` (fused multiply-add, $x \cdot y + z$ as one step with one rounding) and `sqrt` accept a `mode` of type [[FloatLib.Floats.Formats.BinaryInterchange.Model.IEEERoundingMode]], while ordinary operators use nearest-even. With `.up` we round toward $+\infty$ and with `.down` toward $-\infty$. For one third the two directed binary32 results are neighbouring words:

```lean
#eval hex32 (ExecFloat.Binary.toBits32
  (ExecFloat.Binary.div (1 : Binary32) 3 (mode := .up)))
-- "0x3eaaaaab"
#eval hex32 (ExecFloat.Binary.toBits32
  (ExecFloat.Binary.div (1 : Binary32) 3 (mode := .down)))
-- "0x3eaaaaaa"
#eval hex32 ((1 : Float32) / 3).toBits
-- "0x3eaaaaab"
```

The host returns the upper word, `0x3eaaaaab`. With directed rounding we can also obtain its lower neighbour, `0x3eaaaaaa`, without changing the process's floating-point settings. Together the words enclose the exact quotient. Written exactly, the lower word is $11184810\cdot2^{-25}$ and the upper is $11184811\cdot2^{-25}$, and their distances from one third are

$$
\begin{aligned}
\frac13-11184810\cdot2^{-25}&=\frac{2}{3\cdot2^{25}},\\
11184811\cdot2^{-25}-\frac13&=\frac{1}{3\cdot2^{25}}.
\end{aligned}
$$

The upper neighbour is half as far away, so nearest-even picks it without needing its tie rule.

### Observing exception flags

With `(status := true)`, an operation returns an `ExecFloat.Binary.IEEEOutcome` containing the result, an [[FloatLib.Numerics.IEEEStatus]] with five exception flags, and a ternary value; its `toModel` is the [[FloatLib.Floats.Formats.BinaryInterchange.Model.IEEEOutcome]] of the descriptor model. The ternary value records whether the result was rounded upward, downward or was exact, as described in the [rounding chapter](#/chapter/the-mathematics-of-rounding):

```lean
#eval (1 : Float32) / 0
-- inf
#eval (0 : Float32) / 0
-- NaN
#eval ExecFloat.Binary.div (1 : Binary32) 0 (status := true)
-- { value := inf, status := { divideByZero := true }, ternary := Ordering.eq }
#eval ExecFloat.Binary.div (0 : Binary32) 0 (status := true)
-- { value := nan, status := { invalid := true }, ternary := Ordering.eq }
#eval ExecFloat.Binary.mul (ExecFloat.Binary.ofBits32 0x7f7fffff) (2 : Binary32) (status := true)
-- { value := inf, status := { overflow := true, inexact := true }, ternary := Ordering.gt }
#eval ExecFloat.Binary.div (ExecFloat.Binary.ofBits32 0x00000001) (2 : Binary32) (status := true)
-- { value := 0, status := { underflow := true, inexact := true }, ternary := Ordering.lt }
```

The status fields distinguish division by zero from an invalid operation: $1/0$ raises `divideByZero`, while $0/0$ raises `invalid`. Doubling the largest finite value raises overflow and inexactness. Halving the smallest positive subnormal is an exact midpoint case; nearest-even returns zero and raises `underflow` and `inexact`. A subnormal result alone does not imply underflow. FloatLib detects tininess after rounding and also requires inexactness. It computes the flags from the operands, exact arithmetic and returned value, without reading the host's status register. See the [IEEE binary formats chapter](#/chapter/ieee-binary-formats) for the status and rounding contracts.

### The refinement theorem

The refinement theorem for ordinary binary32 addition applies to every pair of operands, including signed zeros, infinities and NaNs.

```lean
example (x y : Binary32) : x + y = ExecFloat.Spec.add x y :=
  ExecFloat.Proof.add_eq_spec x y

example (x y : Binary32) : x + y = Configured.Backend.wordAdd x y := rfl

example (x y : Binary32) :
    Configured.Backend.wordAdd x y = Configured.Spec.add x y :=
  Configured.Backend.wordAdd_eq_spec x y

#float_info Float32
-- Float information: Float32
--   family: Lean native Float32
--   standard: IEEE 754 binary32 runtime format through Lean's native float API
```

Here [[FloatLib.Floats.Formats.BinaryInterchange.Configured.Backend.wordAdd_eq_spec]] is used at binary32, and the same certificate covers other configured formats and carriers, the runtime representations a value can be stored in. It certifies the software word kernel and says nothing about the processor's floating-point addition. `#float_info Float32` lists the native conversion and logical-model theorems with their input conditions next to the configured software certificates, and records which operations depend on the compiler and host runtime.

## Arithmetic on the host processor

To use processor arithmetic on FloatLib values, import the [unchecked host module](https://github.com/lean-dojo/FloatLib/blob/main/FloatLib/Floats/Formats/BinaryInterchange/Configured/NativeFPU/Unchecked.lean). Its ten functions, [[FloatLib.Floats.Formats.BinaryInterchange.Configured.NativeFPU.Unchecked.add32]], `sub32`, `mul32`, `div32` and `sqrt32` and the matching `64` ones, take and return configured binary32 or binary64 values without a refinement certificate, which is what unchecked means here. A guard, a check on the operands, decides whether each call uses a host operation or the proved software fallback:

| Operation | Inputs that use the host operation |
| --- | --- |
| Addition, subtraction, multiplication | Both operands finite |
| Division | Both operands finite and the divisor nonzero |
| Square root | A finite nonnegative operand, or negative zero |

Everything else takes the software path, and negative zero reaches the host square root so it can return negative zero. There's no unchecked FMA, because multiplying and then adding through Lean's primitives would round twice. Here's the addition guard, transcribed with the public bit conversions and falling back to the certified `left + right`, on the fourteen `pairs32` inputs:

```lean
/-- Whether a binary32 word is finite: the exponent field is not all ones. -/
def binary32Finite (bits : UInt32) : Bool :=
  ((bits >>> 23) &&& 0xff) != 0xff

/-- A transcription of `NativeFPU.Unchecked.add32`: host addition on finite operands, software otherwise. -/
def guardedHostAdd32 (left right : Binary32) : Binary32 :=
  let l := ExecFloat.Binary.toBits32 left
  let r := ExecFloat.Binary.toBits32 right
  if binary32Finite l && binary32Finite r then
    ExecFloat.Binary.ofBits32 (Float32.ofBits l + Float32.ofBits r).toBits
  else
    left + right

#eval pairs32.countP fun (a, b) =>
  ExecFloat.Binary.toBits32 (guardedHostAdd32 (ExecFloat.Binary.ofBits32 a) (ExecFloat.Binary.ofBits32 b)) !=
    ExecFloat.Binary.toBits32 (ExecFloat.Binary.ofBits32 a + ExecFloat.Binary.ofBits32 b)
-- 0
```

Not one output word disagrees with FloatLib addition, where the raw comparison gave two, and the difference is one check. The guard inspects the exponent in the FloatLib word before it calls `Float32.ofBits`, so the NaN word `0x7fc12345` reaches the fallback with its payload, while the pair 1 and 2 takes the host branch.

### Scope of the runtime guard

The zero counts mismatches on these fourteen input pairs under nearest-even rounding on this machine. Compiled host calls require **round-to-nearest, ties-to-even and gradual underflow**, which keeps subnormal results. Change the rounding register, or enable flush-to-zero or denormals-are-zero (denormal is an older name for subnormal), processor modes that replace subnormal results or inputs with zero, and a host call can disagree with the software specification, because the guard checks operands and doesn't certify the process's floating-point environment.

We use these host functions by calling them explicitly. They aren't `@[implemented_by]` substitutions hiding host code behind the certified operations, and the planner, which picks the implementation each operation runs, can't select them. The fixed-format candidates and [[FloatLib.Floats.Formats.BinaryInterchange.Configured.Plan.selectCertified_binary32AddCandidates]] make sure certified binary32 selection picks proved software.

## Which native operations have a bridge?

Take the difference of zero and Lean's canonical NaN. FloatLib can keep the sign bit introduced by negating the second operand. Lean's logical model cannot: it has just one NaN. That is why subtraction and negation compare the native result with the **canonicalized FloatLib result word**. For addition, multiplication, division, fused multiply-add and square root, importing the operands suffices for bit-for-bit agreement.

The table follows the definitions in `Init/Data/Float/Model/{Float32,Float}.lean` in the pinned Lean toolchain, then the stored-bit and propositional-equality observations and the opaque calls in `Init/Data/Float/{Float32,Float}.lean`. The two theorem columns refer to `ExecFloat.Binary` unless prefixed by `Model` (`Formats.BinaryInterchange.Model`). **IEEE** means there is an underlying theorem for every descriptor with `fmt.isIEEE = true`; **Native** is a statement about the named 32- or 64-bit representation. **IEEE + bound** adds the stated fraction-width restriction. **Partial** stops at an intermediate integer; **Opaque in Lean** means the pinned declaration has an external implementation but no unfoldable logical operation. In those rows the theorem columns justify a round trip on the inputs, not the value returned by the call. None of these labels certifies a machine instruction.

| Lean operation | `Float32` theorem | `Float` theorem | Scope | What the theorem compares |
| --- | --- | --- | --- | --- |
| `unpack` | `Model.toModel_ofFloat32Model` | `Model.toModel_ofFloatModel` | Native | Reading the imported packed word gives its unpacked value. |
| `pack` | `Model.ofFloat32Model_pack` | `Model.ofFloatModel_pack` | Native | Packing then importing is FloatLib `Model.ofModel`. |
| `nan` | `toModel_ofFloat32_nan` | `toModel_ofFloat_nan` | Native | Positive canonical quiet NaN. |
| `inf` | `toModel_ofFloat32_inf` | `toModel_ofFloat_inf` | Native | Positive infinity. |
| `add` | `ofFloat32_add` | `ofFloat_add` | IEEE | `Model.canonicalizeModel_add_eq_model` for raw words; bit equality for canonical inputs (`Model.add_eq_ofModel_add`). |
| `sub` | `toModel_ofFloat32_sub` | `toModel_ofFloat_sub` | IEEE | `Model.canonicalizeModel_sub_eq_model` canonicalizes the difference. `Model.sub_eq_ofModel_sub_of_not_isNaN_right` gives word equality before canonicalization if the left word is canonical and the right word is not NaN. |
| `mul` | `ofFloat32_mul` | `ofFloat_mul` | IEEE | `Model.canonicalizeModel_mul_eq_model` for raw words; bit equality for canonical inputs (`Model.mul_eq_ofModel_mul`). |
| `div` | `ofFloat32_div` | `ofFloat_div` | IEEE | `Model.canonicalizeModel_div_eq_model` for raw words; bit equality for canonical inputs (`Model.div_eq_ofModel_div`). |
| `sqrt` | `ofFloat32_sqrt` | `ofFloat_sqrt` | IEEE | `Model.sqrt_eq_ofModel_sqrt` for canonical words; `Model.canonicalizeModel_sqrt_eq_model` for arbitrary words. Includes negative zero and invalid arguments. |
| `fma` | `ofFloat32_fma` | `ofFloat_fma` | IEEE | `Model.canonicalizeModel_fma_eq_model` for raw words; bit equality for canonical inputs (`Model.fma_eq_ofModel_fma`). |
| `neg` | `toModel_ofFloat32_neg` | `toModel_ofFloat_neg` | IEEE | `Model.toModel_neg` after unpacking; the native result agrees with the canonicalized FloatLib negation. |
| `abs` | `ofFloat32_abs` | `ofFloat_abs` | IEEE | `Model.abs_eq_ofModel_abs` gives word equality for canonical input. |
| `compare` | `compare_ofFloat32` | `compare_ofFloat` | IEEE | `Model.compare_toModel`. Unordered on NaN; signed zeros compare equal. |
| `le` | `ofFloat32_le_iff` | `ofFloat_le_iff` | IEEE | `Model.compare_toModel`. Non-strict order. |
| `lt` | `ofFloat32_lt_iff` | `ofFloat_lt_iff` | IEEE | `Model.compare_toModel`. Strict order. |
| `beq` | `ofFloat32_beq` | `ofFloat_beq` | IEEE | `Model.compare_toModel`. IEEE Boolean equality, not propositional equality. |
| `minimum` | `ofFloat32_minimum` | `ofFloat_minimum` | IEEE | `Model.minimum_eq_ofModel_minimum` gives word equality for canonical inputs. |
| `minimumNumber` | `ofFloat32_minimumNumber` | `ofFloat_minimumNumber` | IEEE | `Model.minimumNumber_eq_ofModel_minimumNumber` gives word equality for canonical inputs. |
| `maximum` | `ofFloat32_maximum` | `ofFloat_maximum` | IEEE | `Model.maximum_eq_ofModel_maximum` gives word equality for canonical inputs. |
| `maximumNumber` | `ofFloat32_maximumNumber` | `ofFloat_maximumNumber` | IEEE | `Model.maximumNumber_eq_ofModel_maximumNumber` gives word equality for canonical inputs. |
| `isFinite` | `isFinite_ofFloat32` | `isFinite_ofFloat` | IEEE | `Model.isFinite_toModel`: the Boolean tests agree. |
| `isInf` | `isInfinite_ofFloat32` | `isInfinite_ofFloat` | IEEE | `Model.isInf_toModel`: the Boolean tests agree. |
| `isNaN` | `isNaN_ofFloat32` | `isNaN_ofFloat` | IEEE | `Model.isNaN_toModel`: the Boolean tests agree. |
| `ofBits` | `toModel_ofFloat32_ofBits` | `toModel_ofFloat_ofBits` | Native | Canonicalize the raw word; all non-NaNs retain every bit. |
| `ofInt` | `toModel_ofFloat32_ofInt` | `toModel_ofFloat_ofInt` | IEEE | `Model.ofModel_ofInt_eq_roundDyadic`: round the exact integer once. |
| `Int.toFloat32` / `Int.toFloat` | `toModel_ofFloat32_convertFromInt32` | `toModel_ofFloat_convertFromInt` | IEEE | The same dyadic rounding as `ofInt`, spelled as a cast on `Int`. |
| `ofNat` | `toModel_ofFloat32_ofNat` | `toModel_ofFloat_ofNat` | IEEE | `Model.ofModel_ofNat_eq_ofRat` rounds the exact natural; the native lemmas give `roundRat` with denominator one. |
| `ofUInt8` | `toModel_ofFloat32_ofUInt8` | `toModel_ofFloat_ofUInt8` | IEEE | `Model.ofModel_ofNat_eq_ofRat` at the unsigned value; no precision bound on the integer. |
| `ofUInt16` | `toModel_ofFloat32_ofUInt16` | `toModel_ofFloat_ofUInt16` | IEEE | `Model.ofModel_ofNat_eq_ofRat` at the unsigned value; no precision bound on the integer. |
| `ofUInt32` | `toModel_ofFloat32_ofUInt32` | `toModel_ofFloat_ofUInt32` | IEEE | `Model.ofModel_ofNat_eq_ofRat` at the unsigned value; no precision bound on the integer. |
| `ofUInt64` | `toModel_ofFloat32_ofUInt64` | `toModel_ofFloat_ofUInt64` | IEEE | `Model.ofModel_ofNat_eq_ofRat` at the unsigned value; no precision bound on the integer. |
| `ofUSize` | `toModel_ofFloat32_ofUSize` | `toModel_ofFloat_ofUSize` | IEEE | `Model.ofModel_ofNat_eq_ofRat` at the unsigned value; no precision bound on the integer. |
| `ofInt8` | `toModel_ofFloat32_int8ToFloat32` | `toModel_ofFloat_int8ToFloat` | IEEE | `Model.ofModel_ofInt_eq_convertFromInt`: nearest-even from the signed integer. |
| `ofInt16` | `toModel_ofFloat32_int16ToFloat32` | `toModel_ofFloat_int16ToFloat` | IEEE | `Model.ofModel_ofInt_eq_convertFromInt`: nearest-even from the signed integer. |
| `ofInt32` | `toModel_ofFloat32_int32ToFloat32` | `toModel_ofFloat_int32ToFloat` | IEEE | `Model.ofModel_ofInt_eq_convertFromInt`: nearest-even from the signed integer. |
| `ofInt64` | `toModel_ofFloat32_int64ToFloat32` | `toModel_ofFloat_int64ToFloat` | IEEE | `Model.ofModel_ofInt_eq_convertFromInt`: nearest-even from the signed integer. |
| `ofISize` | `toModel_ofFloat32_iSizeToFloat32` | `toModel_ofFloat_iSizeToFloat` | IEEE | `Model.ofModel_ofInt_eq_convertFromInt`: nearest-even from the signed integer. |
| `toUInt8` | `Model.toInt_toModel_eq` | `Model.toInt_toModel_eq` | Partial | Unfold the native cast: endpoints at ±∞, then Lean's `toNat` and `ofNatClamp`. |
| `toUInt16` | `Model.toInt_toModel_eq` | `Model.toInt_toModel_eq` | Partial | Unfold the native cast: endpoints at ±∞, then Lean's `toNat` and `ofNatClamp`. |
| `toUInt32` | `Model.toInt_toModel_eq` | `Model.toInt_toModel_eq` | Partial | Unfold the native cast: endpoints at ±∞, then Lean's `toNat` and `ofNatClamp`. |
| `toUInt64` | `Model.toInt_toModel_eq` | `Model.toInt_toModel_eq` | Partial | Unfold the native cast: endpoints at ±∞, then Lean's `toNat` and `ofNatClamp`. |
| `toUSize` | `Model.toInt_toModel_eq` | `Model.toInt_toModel_eq` | Partial | Unfold the native cast: endpoints at ±∞, then Lean's `toNat` and `ofNatClamp`. |
| `toInt8` | `float32ToInt8_eq_convertToIntegerExactSaturating` | `convertToIntegerExact8_eq_convertToIntegerExactSaturating` | IEEE | Truncate, clamp to signed endpoints; NaN gives zero. No finite-input premise. |
| `toInt16` | `float32ToInt16_eq_convertToIntegerExactSaturating` | `convertToIntegerExact16_eq_convertToIntegerExactSaturating` | IEEE | Truncate, clamp to signed endpoints; NaN gives zero. No finite-input premise. |
| `toInt32` | `float32ToInt32_eq_convertToIntegerExactSaturating` | `convertToIntegerExact32_eq_convertToIntegerExactSaturating` | IEEE | Truncate, clamp to signed endpoints; NaN gives zero. No finite-input premise. |
| `toInt64` | `float32ToInt64_eq_convertToIntegerExactSaturating` | `convertToIntegerExact64_eq_convertToIntegerExactSaturating` | IEEE | Truncate, clamp to signed endpoints; NaN gives zero. No finite-input premise. |
| `toISize` | `float32ToISize_eq_convertToIntegerExactSaturating` | `floatToISize_eq_convertToIntegerExactSaturating` | IEEE | Truncate, clamp to signed endpoints; NaN gives zero. No finite-input premise. |
| `ofScientific` | `ofFloat32_ofScientific` | `ofFloat_ofScientific` | IEEE + bound | `Model.ofModel_ofScientific` assumes `fracWidth ≤ 2 * 2^expWidth`; both native widths satisfy it. |
| `toBits` | `toBits32_ofFloat32` | `toBits64_ofFloat` | Native | Reading a same-width import returns the stored native bits. |
| `DecidableEq` | `ofFloat32_injective` | `ofFloat_injective` | Native | Equality of imports reflects equality of native values, so the two equality decisions coincide. |
| `acos` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `acosh` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `asin` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `asinh` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `atan` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `atan2` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after round trips on both operands. |
| `atanh` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `cbrt` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `ceil` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `cos` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `cosh` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `exp` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `exp2` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `floor` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `frExp` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `log` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `log10` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `log2` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `pow` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after round trips on both operands. |
| `round` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `scaleB` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Round-trip the float; keep the exponent unchanged. |
| `sin` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `sinh` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `tan` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `tanh` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |
| `Float32.toFloat` / `Float.toFloat32` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Round-trip the input at its original width, then call the same conversion. |
| `toString` | `toFloat32_ofFloat32` | `toFloat_ofFloat` | Opaque in Lean | Same native call after an input round trip. |

For every IEEE descriptor and signed destination width, `ExecDType.convertToIntegerExactSaturating_eq_ofIntSaturating_toModel` identifies the final signed word, including saturation. The `convertToIntegerExact8_eq_…` through `convertToIntegerExact64_eq_…` names in the binary64 column specify `Float.toInt8` through `Float.toInt64`, not a checked cast. The five unsigned outputs stop one step earlier: `Model.toInt_toModel_eq` gives the truncated integer on a finite input, zero on NaN, and the chosen endpoint on an infinity. Lean's `toNat` and `ofNatClamp` do the final unsigned clamping; FloatLib has no separate unsigned cast with this policy. For an opaque call such as `sin`, the import/export round trip lets us replace its input by the same native value; it tells us nothing about the sine returned by the host.

The width bound for scientific literals is sufficient, not a characterization. On an IEEE layout with two exponent bits and 32 fraction bits, Lean's cutoff returns positive zero for `1e-5`. In units of the least subnormal the exact input is `2^32 / 100000 = 42949.67296`, so FloatLib rounds to word `42950`. The conformance test checks both stored words.

## Choosing an execution model

Reach for `Float` or `Float32` when their formats and runtime assumptions fit, and for `ExecFloat.Binary` when we need a refinement theorem, a chosen rounding direction, returned status, payload-preserving words or another layout. If we accept the remaining runtime assumptions, the unchecked module lets us call host operations on FloatLib values. To estimate their cost we need timings from our own application, since the [native C measurements](#/chapter/performance/host-arithmetic-as-a-reference) use a different calling interface.

If you're curious, FloatLib also connects directly to Kim Morrison's [lean-hardware-float](https://github.com/kim-em/lean-hardware-float), a bit-exact Lean model of x86 and ARM floating point, through an optional adapter in [`third_party/HardwareFloat`](https://github.com/lean-dojo/FloatLib/tree/main/third_party/HardwareFloat).
