/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Quantization.Deterministic -- shake: keep (public reexport)
/-!
# Shared fixed-word runtime primitives

This is the native-integer toolbox that fixed-format and fixed-limb backends share for bounded
arithmetic, and it implements nearest-even shifts and quotients, two-word arithmetic, and the
restoring square-root state, without committing to a floating-point format.

The common case stays in `UInt64` or `UInt128`, so a specialized backend doesn't pay for
arbitrary-precision arithmetic just to move a few limbs around. Every place where truncation or
overflow could matter is visible in the code, and `Core.Proof` relates these routines to their
specifications over unbounded naturals. Wider inputs go to the general numerical kernel. They never
go to an approximate host operation.
-/

@[expose] public section

universe u

namespace FloatLib.Numerics.FixedWord

/-- The low two bits after shifting a word right by `2 * index`. For `index < 32` this is the
base-four digit at that position; larger indices follow the machine shift convention. -/
@[inline] def BaseFour.readDigit (value : UInt64) (index : Nat) : UInt64 :=
  (value >>> UInt64.ofNat (2 * index)) &&& 3

/-- Encode a finite exponent as the nonnegative scale used by compact arithmetic kernels. -/
@[inline] def finiteScale (exponent : UInt64) : UInt64 :=
  if exponent == 0 then 0 else exponent - 1

/-- Round a `UInt64` divided by `2^shift` to nearest, with ties to even. -/
@[inline] def roundShiftRightEven (value : UInt64) (shift : Nat) : UInt64 :=
  if shift == 0 then
    value
  else if shift < 64 then
    let amount := UInt64.ofNat shift
    let quotient := value >>> amount
    let remainder := value &&& ((1 <<< amount) - 1)
    let half := (1 : UInt64) <<< UInt64.ofNat (shift - 1)
    if remainder < half then
      quotient
    else if remainder > half then
      quotient + 1
    else if (quotient &&& 1) == 0 then
      quotient
    else
      quotient + 1
  else if shift == 64 then
    if value > 0x8000000000000000 then 1 else 0
  else
    0

/--
Use native nearest-even shifting whenever the input fits in one machine word.

`Core.Proof.Rounding` registers this dispatcher as the `@[csimp]` replacement for
`Numerics.roundShiftRightEven`. Wider inputs retain the guard bit with the quotient and reuse
those bits to test for a discarded suffix. Only a set guard bit with an even quotient needs that
test, and no halfway marker or remainder is constructed.
-/
@[inline] def roundShiftRightEvenNat (value shift : Nat) : Nat :=
  if _hvalue : value < 2 ^ 64 then
    (roundShiftRightEven (UInt64.ofNat value) shift).toNat
  else if shift == 0 then
    value
  else
    let amount := shift - 1
    let retained := Nat.shiftRight value amount
    let quotient := Nat.shiftRight retained 1
    let lowByte := UInt8.ofNat retained
    if (lowByte &&& 1) != 0 then
      if ((lowByte >>> 1) &&& 1) != 0 || Nat.shiftLeft retained amount != value then
        quotient + 1
      else
        quotient
    else
      quotient

/--
Round the native quotient `num / den` to nearest, with ties to even.

Since `num % den < den`, comparing the remainder with `den - remainder` decides `2 * remainder`
against `den` inside the word: the subtraction can't underflow and nothing is doubled. With
`den = 0` the kernel returns `0`, but `Numerics.roundQuotientEven num 0` inherits Lean's `n / 0 = 0`
and `n % 0 = n` and returns `1` for nonzero `num`. That's why `roundQuotientEven_toNat` assumes
`den ≠ 0`.
-/
@[inline] def roundQuotientEven (num den : UInt64) : UInt64 :=
  if den == 0 then
    0
  else
    let quotient := num / den
    let remainder := num % den
    let complement := den - remainder
    if remainder < complement then
      quotient
    else if complement < remainder then
      quotient + 1
    else if quotient % 2 == 0 then
      quotient
    else
      quotient + 1

/--
Use native quotient rounding when the numerator fits in the signed-word range and the denominator
is a nonzero machine word.

The numerator bound keeps the incremented quotient below `2^64`. `Core.Proof.Rounding` registers
this dispatcher as the `@[csimp]` replacement for `Numerics.roundQuotientEven`, so the
arbitrary-precision branch repeats the logical definition instead of calling it. A call would make
compiler simplification recurse through the replacement theorem.
-/
@[inline] def roundQuotientEvenNat (num den : Nat) : Nat :=
  if _hfit : num < 2 ^ 63 ∧ 0 < den ∧ den < 2 ^ 64 then
    (roundQuotientEven (UInt64.ofNat num) (UInt64.ofNat den)).toNat
  else
    let quotient := num / den
    let remainder := num % den
    let twice := 2 * remainder
    if twice < den then
      quotient
    else if den < twice then
      quotient + 1
    else if quotient % 2 == 0 then
      quotient
    else
      quotient + 1

end FloatLib.Numerics.FixedWord

namespace FloatLib.Numerics.FixedWord

/--
Root and remainder produced by a restoring square-root loop.

The carrier is chosen by capacity. Restoring kernels over one or more native words share this
state and the same square/remainder invariant.
-/
structure RestoringRootState (α : Type u) where
  /-- Current floor-root prefix. -/
  root : α
  /-- Remainder after the consumed base-four digits. -/
  remainder : α
  deriving DecidableEq, Repr

/-! ## Representation-independent nearest-even selection -/

/--
Select one of two adjacent natural-number codes from a midpoint comparison.

The comparison is `target` versus `midpoint`. Equality uses the low bit of the lower code for
ties-to-even. Numerical formats share this decision while keeping their own decoders, candidate
construction, and exceptional-value semantics.
-/
@[inline] def selectNearestEvenNat
    (comparison : Ordering) (lower upper : Nat) : Nat :=
  match comparison with
  | .lt => lower
  | .eq => if lower % 2 = 0 then lower else upper
  | .gt => upper

/--
Machine-word sibling of `selectNearestEvenNat`.

The parity test stays in `UInt64`, so fixed-carrier rounding kernels avoid a conversion to
`Nat`.
-/
@[inline] def selectNearestEvenWord
    (comparison : Ordering) (lower upper : UInt64) : UInt64 :=
  match comparison with
  | .lt => lower
  | .eq => if (lower &&& 1) == 0 then lower else upper
  | .gt => upper

/-! ## Machine-width bit-field primitives -/

/-- Select the half containing the leading bit and add its offset to the next stage. -/
@[inline] def log2WordStep (shift : UInt64) (next : UInt64 → UInt64)
    (value : UInt64) : UInt64 :=
  let high := value >>> shift
  let offset := if high == 0 then 0 else shift
  let rest := if high == 0 then value else high
  offset + next rest

/--
Floor binary logarithm from at most four word stages and a packed lookup, with zero mapped to zero.

Zero and one return at once, other four-bit values go straight to the packed lookup, and byte-sized
values need only the final stage. On larger words each earlier stage halves the range of possible
leading-bit positions. The four-bit value that remains indexes a two-bit entry in the scalar
constant `0xffffaa50`. Everything stays in machine words, and no loop grows with the position of the
leading bit. `Core.Proof.Word` proves equality with `UInt64.log2` on the entire word range.
-/
@[inline] def log2Word (value : UInt64) : UInt64 :=
  -- 0xffffaa50 packs floor(log2 n) for n = 0..15, with the zero entry defined as zero:
  -- 0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3.
  let lookup := fun rest : UInt64 => ((0xffffaa50 : UInt64) >>> (rest <<< 1)) &&& 3
  let last := log2WordStep 4 lookup
  if value < 2 then
    0
  else if value < 16 then
    lookup value
  else if value < 256 then
    last value
  else
    log2WordStep 32 (log2WordStep 16 (log2WordStep 8 last)) value

/--
Read one bit from a machine word using a machine-word index.

Lean's `UInt64` shifts reduce their count modulo 64, so the range check is part of the
semantics: an index outside the stored word returns `false` instead of wrapping to a different
bit. Format backends should keep statically bounded field widths in this representation throughout
their hot decoder and cross to `Nat` only at an arbitrary-precision boundary.
-/
@[inline] def bitAtWord (value index : UInt64) : Bool :=
  if index < 64 then
    (((value >>> index) &&& 1) == 1)
  else
    false

/--
Mask the low `width` bits of a machine word.

The complete-width branch avoids the modulo-64 interpretation of `1 <<< 64`.
-/
@[inline] def lowMaskWord (width : UInt64) : UInt64 :=
  if width < 64 then
    ((1 : UInt64) <<< width) - 1
  else
    0xffffffffffffffff

/-- Retain the low `width` bits of a machine word. -/
@[inline] def lowBitsWord (value width : UInt64) : UInt64 :=
  value &&& lowMaskWord width

/--
Count leading zeroes in the retained low-width field without crossing through `Nat`.

For a nonzero field, `log2Word` gives its highest set-bit index, so the result is
`width - bitLength`. The retained field lies below `2 ^ width`, so the subtraction cannot
underflow.
-/
@[inline] def countLeadingZerosWord (value width : UInt64) : UInt64 :=
  let truncated := lowBitsWord value width
  if truncated == 0 then
    width
  else
    width - (log2Word truncated + 1)

/--
Count a leading equal-bit run in a low-width machine field.

Leading ones are leading zeroes after whole-word complementation. Bits above `width` are discarded
by `lowBitsWord`, so complementing the whole word gives the fixed-field count.
-/
@[inline] def countLeadingRunWord
    (value width : UInt64) (bit : Bool) : UInt64 :=
  countLeadingZerosWord (if bit then ~~~value else value) width

/--
Shift right by a machine-word amount, returning zero at and beyond the carrier width.
-/
@[inline] def shiftRightWord (value shift : UInt64) : UInt64 :=
  if shift < 64 then value >>> shift else 0

/--
The sticky quotient `shiftRightJam (A * 2^d + B) d`, or of `A * 2^d - B` when the signs differ,
from `q = B / 2^d` and whether that division was exact (`jamCombine_toNat`).
-/
@[inline] def jamCombine (sameSign exact : Bool) (A q : UInt64) : UInt64 :=
  if sameSign then
    if exact then A + q else (A + q) ||| 1
  else
    if exact then A - q else (A - q - 1) ||| 1

/-- A 128-bit unsigned value represented by two native 64-bit limbs. -/
structure UInt128 where
  /-- Bits 64 through 127. -/
  hi : UInt64
  /-- Bits 0 through 63. -/
  lo : UInt64
  deriving DecidableEq, Repr

namespace UInt128

/--
Mathematical value of a two-limb unsigned integer.

The definition is irreducible. Unfolding it during reduction would expand
`value.hi.toNat * 2 ^ 64` one successor at a time and exhaust the recursion limit, and `#eval`
reduces the type of a two-word storage code, whose bound mentions this function, while it looks
for a `ToExpr` instance. Proofs unfold it with `simp [UInt128.toNat]`, `unfold UInt128.toNat`, or
`UInt128.toNat.eq_1`, since `rfl`, `change`, `show`, and `decide` do not unfold it.
-/
@[irreducible] def toNat (value : UInt128) : Nat :=
  value.lo.toNat + value.hi.toNat * 2 ^ 64

/-- Split the residue of a natural number modulo `2^128` into two native 64-bit limbs. -/
@[inline] def ofNat (value : Nat) : UInt128 :=
  ⟨UInt64.ofNat (value >>> 64), UInt64.ofNat value⟩

end UInt128

/-- Low 32-bit half of a native word. -/
@[inline] def low32 (value : UInt64) : UInt64 :=
  value &&& 0xffffffff

/-- High 32-bit half of a native word. -/
@[inline] def high32 (value : UInt64) : UInt64 :=
  value >>> 32

/--
Full 128-bit product of two 64-bit words in native arithmetic.

The same half-word carry decomposition appears in Go 1.23.0, `math/bits.Mul64`:
https://github.com/golang/go/blob/go1.23.0/src/math/bits/bits.go#L470-L483
See also Henry S. Warren, Jr., *Hacker's Delight*, 2nd ed., §8.2,
"High-Order Half of 64-Bit Product".
-/
@[inline] def mul64 (x y : UInt64) : UInt128 :=
  let x0 := low32 x
  let x1 := high32 x
  let y0 := low32 y
  let y1 := high32 y
  let w0 := x0 * y0
  let t := x1 * y0 + high32 w0
  let w1 := low32 t
  let w2 := high32 t
  let w1 := x0 * y1 + w1
  let hi := x1 * y1 + w2 + high32 w1
  let lo := (low32 w1 <<< 32) + low32 w0
  ⟨hi, lo⟩

end FloatLib.Numerics.FixedWord
