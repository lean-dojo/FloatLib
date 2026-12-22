/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Dyadic.Decode
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Directed.Dyadic
public import FloatLib.Floats.Formats.BinaryInterchange.Status.Runtime

import FloatLib.Floats.Formats.BinaryInterchange.Analysis.DyadicOrder
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Logarithm
import FloatLib.Numerics.ShiftRightJam.Proof

/-!
# Executable policy-aware binary quantization

A format's bit patterns don't decide how a value is written into it. E4M3 has one fixed set of
bit patterns, yet it supports both saturating and non-saturating conversions, and hardware may
flush a subnormal result to zero even when the storage format can represent that subnormal. So
this module keeps the encoding policy and the operation policy apart.

`QuantizationPolicy` records the three choices you need when an exact rational is written into a
binary format:

1. integer rounding at the discarded-bit boundary,
2. behavior beyond the largest finite magnitude,
3. gradual underflow, or one of two flush-to-zero rules applied after rounding.

Everything runs in natural-number arithmetic and never passes through a host float. Given
`entropy`, the local stochastic choice in `roundQuot` is deterministic, and it is unbiased when
`entropy % den` is uniform. That alone doesn't give a global unbiasedness theorem for
quantization with saturation, overflow or flush-to-zero.

There are two engines. `roundDyadicGeneral` always runs the rational policy algorithm below. The
ordinary `roundDyadic` entry point sends the six `IEEERoundingMode` choices with native overflow
and gradual underflow to the shift-based rounders in `Rounding.Directed.Dyadic`, and every other
policy goes to the general engine. Because the two implementations are independent, the agreement
theorems in `Rounding.Policy.Agreement` and `Rounding.Policy.NearestAwayAgreement` don't hold
merely by delegation.

Compiled code runs `roundDyadicGeneral` as `Internal.roundRatScaled`, which keeps the binary
exponent apart from the significand and rounds its quotients with `Internal.roundQuotScaled`, so a
dyadic far outside the range of the format builds no power of two of the size of its exponent
(`roundDyadicGeneral_eq_internal`). `Internal.roundRatScaled_eq` shows that it gives the engine's
result at the materialized numerator and denominator under every policy and entropy, stochastic
rounding included.

Under every rounding rule but stochastic rounding, neither engine can tell a dyadic from the fold
of the low bits of its significand into a sticky bit that keeps `fracWidth + 3` bits
(`roundDyadicGeneral_shiftRightJam`, `roundDyadic_shiftRightJam`), so the policy sums of
`Arithmetic.Finite` round such a fold. The stochastic draw reads every bit of the remainder.

Both engines resolve overflow through `directedOverflow`. A finite-with-NaN encoding such as
E4M3 therefore saturates to its largest finite value in the truncating direction, and produces a
NaN word only when the direction carries the magnitude past that value.

References:

* IEEE 754-2019, Sections 4.3 and 7.4, for directed and nearest rounding and overflow behavior.
* Open Compute Project, *8-bit Floating Point Specification (OFP8), Revision 1.0*, Section 5.2,
  <https://www.opencompute.org/documents/ocp-8-bit-floating-point-specification-ofp8-revision-1-0-2023-12-01-pdf-1>.
* NVIDIA, *CUDA Math API: FP8 Conversion and Data Movement*, for `NOSAT` and `SATFINITE`,
  <https://docs.nvidia.com/cuda/cuda-math-api/cuda_math_api/group__CUDA__MATH__FP8__MISC.html>.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

open FloatLib.Numerics

namespace Policy

/--
Round `num / den` to a natural number according to `mode`.

`sign` is needed only by the two infinity-directed modes. Rounding away from zero takes the upper
integer of every inexact quotient. For stochastic rounding with `den > 0`,
`entropy % den < num % den` chooses the upper integer. A uniform `entropy % den` therefore selects
the upper value with probability equal to the fractional part of `num / den`.
-/
@[inline] def roundQuot (mode : RoundingMode) (sign : Bool) (entropy num den : Nat) : Nat :=
  let quotient := num / den
  let remainder := num % den
  if remainder == 0 then
    quotient
  else
    match mode with
    | .nearest =>
        let twice := 2 * remainder
        if twice < den then quotient
        else if twice > den then quotient + 1
        else if quotient % 2 == 0 then quotient else quotient + 1
    | .nearestAway =>
        if 2 * remainder < den then quotient else quotient + 1
    | .towardZero => quotient
    | .up => if sign then quotient else quotient + 1
    | .down => if sign then quotient + 1 else quotient
    | .away => quotient + 1
    | .stochastic => if entropy % den < remainder then quotient + 1 else quotient

/--
Under an IEEE direction, `roundQuot` is the magnitude rounding that the direction applies to a
result of sign `sign` (`IEEERoundingMode.magnitudeRounding`), for every entropy and positive `den`.
-/
theorem roundQuot_eq_roundQuotient (mode : IEEERoundingMode) (sign : Bool)
    (entropy num den : Nat) (hden : den ≠ 0) :
    roundQuot mode.toRoundingMode sign entropy num den =
      roundQuotient (mode.magnitudeRounding sign) num den := by
  have hpos : 0 < den := Nat.pos_of_ne_zero hden
  cases mode with
  | nearest =>
      change roundQuot .nearest sign entropy num den = roundQuotientEven num den
      unfold roundQuot roundQuotientEven
      by_cases hremainder : num % den = 0
      · simp [hremainder, hpos]
      · simp [hremainder]
  | nearestAway =>
      change roundQuot .nearestAway sign entropy num den = roundQuotient .nearestAway num den
      rw [roundQuotient_nearestAway_eq_div_add num den hden]
      unfold roundQuot
      by_cases hremainder : num % den = 0
      · simp [hremainder, Nat.not_le.mpr hpos]
      · by_cases hbelow : 2 * (num % den) < den
        · simp [hremainder, hbelow, Nat.not_le.mpr hbelow]
        · simp [hremainder, hbelow, Nat.le_of_not_lt hbelow]
  | towardZero =>
      simp [roundQuot, IEEERoundingMode.toRoundingMode, IEEERoundingMode.magnitudeRounding]
  | up | down | away =>
      cases sign <;>
        simp [roundQuot, IEEERoundingMode.toRoundingMode, IEEERoundingMode.magnitudeRounding,
          roundQuotient_up_eq, hden]

/--
`Numerics.Dyadic.isLessNonnegativeFields` decides `value < magnitude * 2 ^ shift`. Compiled code
runs it as the leading-position comparison `Numerics.Dyadic.Internal.compareNonzeroMagnitudes`, so
the product is formed only when its leading bit is that of `value`.
-/
private theorem isLessNonnegativeFields_shift (value magnitude shift : Nat) :
    Numerics.Dyadic.isLessNonnegativeFields value 0 magnitude shift =
      decide (value < magnitude * 2 ^ shift) := by
  unfold Numerics.Dyadic.isLessNonnegativeFields Numerics.Dyadic.compareNonnegativeFields
  by_cases hzero : value = 0 ∧ magnitude = 0
  · obtain ⟨rfl, rfl⟩ := hzero
    simp
  have hboth : (value == 0 && magnitude == 0) = false := by
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    omega
  simp only [hboth, Bool.false_eq_true, ite_false, Int.natCast_nonneg, ite_true, Int.sub_zero,
    Int.toNat_natCast, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, Nat.compare_eq_lt]

/--
`value % (modulus * 2 ^ shift)` for a positive `modulus`. A `value` whose leading bit is below that
of the product is its own remainder, so the product is formed only when it is at most twice `value`.
-/
@[inline] def Internal.modShiftLeft (value modulus shift : Nat) : Nat :=
  if value == 0 || value.log2 < modulus.log2 + shift then value
  else value % (modulus <<< shift)

private theorem modShiftLeft_eq (value modulus shift : Nat) (hmodulus : modulus ≠ 0) :
    Internal.modShiftLeft value modulus shift = value % (modulus * 2 ^ shift) := by
  unfold Internal.modShiftLeft
  by_cases hvalue : value = 0
  · simp [hvalue]
  split
  · rename_i hsmall
    have hbelow : value.log2 < modulus.log2 + shift := by simpa [hvalue] using hsmall
    symm
    apply Nat.mod_eq_of_lt
    calc value < 2 ^ (value.log2 + 1) := Nat.lt_log2_self
      _ ≤ 2 ^ (modulus.log2 + shift) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2 ^ modulus.log2 * 2 ^ shift := pow_add _ _ _
      _ ≤ modulus * 2 ^ shift := Nat.mul_le_mul_right _ (Nat.log2_self_le hmodulus)
  · simp [Nat.shiftLeft_eq]

/--
The quotient of `num * 2 ^ up` by `den * 2 ^ down`, its remainder divided by the common factor
`2 ^ min up down`, and the order of twice that reduced remainder against the reduced divisor
`den * 2 ^ (down - min up down)`. One of the two reduced shifts is zero, and a reduced divisor
above twice the numerator, which gives the quotient zero, is not formed.
-/
def Internal.scaledDivision (num den up down : Nat) : Nat × Nat × Ordering :=
  let common := min up down
  if down - common ≠ 0 ∧ num.log2 + 1 < den.log2 + (down - common) then (0, num, .lt)
  else
    let numerator := num <<< (up - common)
    let divisor := den <<< (down - common)
    (numerator / divisor, numerator % divisor, compare (2 * (numerator % divisor)) divisor)

private theorem scaledDivision_eq (num den up down : Nat) (hden : den ≠ 0) :
    Internal.scaledDivision num den up down =
      ((num * 2 ^ (up - min up down)) / (den * 2 ^ (down - min up down)),
        (num * 2 ^ (up - min up down)) % (den * 2 ^ (down - min up down)),
        compare (2 * ((num * 2 ^ (up - min up down)) % (den * 2 ^ (down - min up down))))
          (den * 2 ^ (down - min up down))) := by
  unfold Internal.scaledDivision
  dsimp only
  split
  · rename_i hsmall
    obtain ⟨hdown, hleading⟩ := hsmall
    have hup : up - min up down = 0 := by omega
    rw [hup, pow_zero, Nat.mul_one]
    by_cases hnum : num = 0
    · subst hnum
      have hpositive : 0 < den * 2 ^ (down - min up down) :=
        Nat.mul_pos (Nat.pos_of_ne_zero hden) (Nat.two_pow_pos _)
      simp [compare_lt_iff_lt.mpr hpositive]
    have hbelow : 2 * num < den * 2 ^ (down - min up down) := calc
      2 * num < 2 * 2 ^ (num.log2 + 1) := by have := Nat.lt_log2_self (n := num); omega
      _ = 2 ^ (num.log2 + 2) := by rw [pow_succ 2 (num.log2 + 1)]; ring
      _ ≤ 2 ^ (den.log2 + (down - min up down)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2 ^ den.log2 * 2 ^ (down - min up down) := pow_add _ _ _
      _ ≤ den * 2 ^ (down - min up down) := Nat.mul_le_mul_right _ (Nat.log2_self_le hden)
    have hlt : num < den * 2 ^ (down - min up down) := by omega
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, compare_lt_iff_lt.mpr hbelow]
  · simp only [Nat.shiftLeft_eq]

/--
`roundQuot mode sign entropy (num * 2 ^ up) (den * 2 ^ down)` for a positive `den`
(`Internal.roundQuotScaled_eq`), computed without building either power of two beyond what the
rounding reads. The common power of two of numerator and denominator is cancelled
(`Internal.scaledDivision`), and the stochastic draw reduces the entropy with
`Internal.modShiftLeft` and compares it with the remainder by
`Numerics.Dyadic.isLessNonnegativeFields`. So the integers it builds are about as wide as the
quotient, `num`, `den` and `entropy`.
-/
def Internal.roundQuotScaled (mode : RoundingMode) (sign : Bool) (entropy num den up down : Nat) :
    Nat :=
  let division := Internal.scaledDivision num den up down
  let quotient := division.1
  if division.2.1 == 0 then
    quotient
  else
    match mode with
    | .nearest =>
        match division.2.2 with
        | .lt => quotient
        | .gt => quotient + 1
        | .eq => if quotient % 2 == 0 then quotient else quotient + 1
    | .nearestAway => if division.2.2 == .lt then quotient else quotient + 1
    | .towardZero => quotient
    | .up => if sign then quotient else quotient + 1
    | .down => if sign then quotient + 1 else quotient
    | .away => quotient + 1
    | .stochastic =>
        if Numerics.Dyadic.isLessNonnegativeFields (Internal.modShiftLeft entropy den down) 0
            division.2.1 ((min up down : Nat) : Int) then
          quotient + 1
        else
          quotient

/--
`Internal.roundQuotScaled` is `roundQuot` of `num * 2 ^ up` over `den * 2 ^ down`, for every
rounding rule, sign, entropy, shift pair and positive `den`.
-/
theorem Internal.roundQuotScaled_eq (mode : RoundingMode) (sign : Bool)
    (entropy num den up down : Nat) (hden : den ≠ 0) :
    Internal.roundQuotScaled mode sign entropy num den up down =
      roundQuot mode sign entropy (num * 2 ^ up) (den * 2 ^ down) := by
  unfold Internal.roundQuotScaled
  rw [scaledDivision_eq num den up down hden]
  dsimp only
  generalize hcommon : min up down = common
  have hupSplit : num * 2 ^ up = num * 2 ^ (up - common) * 2 ^ common := by
    rw [Nat.mul_assoc, ← pow_add, show up - common + common = up by omega]
  have hdownSplit : den * 2 ^ down = den * 2 ^ (down - common) * 2 ^ common := by
    rw [Nat.mul_assoc, ← pow_add, show down - common + common = down by omega]
  generalize hnumerator : num * 2 ^ (up - common) = numerator
  generalize hdivisor : den * 2 ^ (down - common) = divisor
  rw [hnumerator] at hupSplit
  rw [hdivisor] at hdownSplit
  have hpow : 0 < 2 ^ common := Nat.two_pow_pos common
  unfold roundQuot
  rw [hupSplit, hdownSplit, Nat.mul_div_mul_right _ _ hpow, Nat.mul_mod_mul_right]
  dsimp only
  have hzero : (numerator % divisor * 2 ^ common == 0) = (numerator % divisor == 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Nat.mul_eq_zero]
    exact or_iff_left (Nat.two_pow_pos common).ne'
  rw [hzero]
  split
  · rfl
  have hlt : 2 * (numerator % divisor * 2 ^ common) < divisor * 2 ^ common ↔
      2 * (numerator % divisor) < divisor := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_right hpow
  have hgt : divisor * 2 ^ common < 2 * (numerator % divisor * 2 ^ common) ↔
      divisor < 2 * (numerator % divisor) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_right hpow
  cases mode with
  | nearest =>
      dsimp only
      rcases lt_trichotomy (2 * (numerator % divisor)) divisor with h | h | h
      · rw [compare_lt_iff_lt.mpr h]
        simp [hlt.mpr h]
      · rw [h, compare_eq_iff_eq.mpr rfl]
        have hnotLt : ¬2 * (numerator % divisor * 2 ^ common) < divisor * 2 ^ common := by
          rw [hlt, h]; exact Nat.lt_irrefl _
        have hnotGt : ¬divisor * 2 ^ common < 2 * (numerator % divisor * 2 ^ common) := by
          rw [hgt, h]; exact Nat.lt_irrefl _
        simp [hnotLt, hnotGt]
      · rw [compare_gt_iff_gt.mpr h]
        have hnotLt : ¬2 * (numerator % divisor * 2 ^ common) < divisor * 2 ^ common := by
          rw [hlt]; omega
        simp [hnotLt, hgt.mpr h]
  | nearestAway =>
      dsimp only
      rcases lt_trichotomy (2 * (numerator % divisor)) divisor with h | h | h
      · rw [compare_lt_iff_lt.mpr h]
        simp [hlt.mpr h]
      · rw [h, compare_eq_iff_eq.mpr rfl]
        have hnotLt : ¬2 * (numerator % divisor * 2 ^ common) < divisor * 2 ^ common := by
          rw [hlt, h]; exact Nat.lt_irrefl _
        simp [hnotLt]
      · rw [compare_gt_iff_gt.mpr h]
        have hnotLt : ¬2 * (numerator % divisor * 2 ^ common) < divisor * 2 ^ common := by
          rw [hlt]; omega
        simp [hnotLt]
  | towardZero | up | down | away => rfl
  | stochastic =>
      dsimp only
      rw [isLessNonnegativeFields_shift, modShiftLeft_eq entropy den down hden, hdownSplit]
      simp only [decide_eq_true_eq]

/--
The `IEEERoundingMode` constructor with the same direction as `mode`, when available.

That type has no stochastic constructor, so stochastic rounding maps to `none`.
-/
def ieeeRoundingMode? : RoundingMode → Option IEEERoundingMode
  | .nearest => some .nearest
  | .nearestAway => some .nearestAway
  | .towardZero => some .towardZero
  | .up => some .up
  | .down => some .down
  | .away => some .away
  | .stochastic => none

/-- Embedding an IEEE direction into the policy vocabulary and back is the identity. -/
@[simp] theorem ieeeRoundingMode?_toRoundingMode (mode : IEEERoundingMode) :
    ieeeRoundingMode? mode.toRoundingMode = some mode := by
  cases mode <;> rfl

/--
The `IEEERoundingMode` direction that `policy` reduces to, if any.

This returns a direction when overflow is native, underflow is gradual, and the rounding mode
has an `IEEERoundingMode` constructor. `roundDyadic` executes such policies with the directed
rounders instead of the general engine.
-/
def policyIEEERoundingMode? (policy : QuantizationPolicy) : Option IEEERoundingMode :=
  match policy.overflow, policy.underflow with
  | .native, .gradual => ieeeRoundingMode? policy.rounding
  | .native, .flushToZero | .native, .flushTinyAfterRounding | .saturate, _ => none

/--
Whether an overflowing magnitude of sign `sign` is carried upward under `mode`.

This is the direction test of IEEE 754-2019 Section 7.4 on the policy vocabulary, as in
`directedOverflow`. Rounding away from zero carries every magnitude upward, and stochastic rounding
overflows as the nearest modes do.
-/
@[inline] def overflowRoundsMagnitudeUp (mode : RoundingMode) (sign : Bool) : Bool :=
  match mode with
  | .towardZero => false
  | .up => !sign
  | .down => sign
  | .nearest | .nearestAway | .away | .stochastic => true

/--
Whether a positive magnitude below half the least subnormal rounds up to that subnormal.

The answer is `none` for stochastic rounding, where it depends on the entropy. Nearest modes and
toward-zero rounding take such a magnitude to zero. Rounding away from zero takes it to the least
subnormal, and so do the two infinity-directed modes when the direction carries the magnitude away
from zero.
-/
@[inline] def tinyRoundsMagnitudeUp? (mode : RoundingMode) (sign : Bool) : Option Bool :=
  match mode with
  | .up => some (!sign)
  | .down => some sign
  | .away => some true
  | .nearest | .nearestAway | .towardZero => some false
  | .stochastic => none

/--
Result selected by a magnitude overflow.

With `.saturate` the result is the largest finite value of the requested sign. With `.native` the
direction rule of `directedOverflow` applies: a magnitude carried upward becomes the format's
native overflow value for the requested sign (signed infinity for the IEEE encoding, the NaN word
of that sign for the maximum-NaN encoding and the one NaN word of the FNUZ encoding, the largest
finite value of that sign for the fully finite encoding) and a magnitude carried downward becomes
the largest finite value of the requested sign.
-/
@[inline] def overflowResult (fmt : FloatFormat) (mode : OverflowMode)
    (rounding : RoundingMode) (sign : Bool) : Model fmt :=
  match mode with
  | .saturate => Model.maxFinite fmt sign
  | .native => directedOverflow fmt sign (overflowRoundsMagnitudeUp rounding sign)

/--
Apply output flush-to-zero after gradual rounding has selected the encoding `x`.

`.flushToZero` replaces a subnormal `x` with the zero of its sign. `.flushTinyAfterRounding`
replaces `x` with that zero when `tiny` holds. The caller passes as `tiny` whether the exact value
is tiny after rounding (`tinyAfterRounding`); the default judges the delivered encoding alone.
-/
@[inline] def applyUnderflow (fmt : FloatFormat) (mode : UnderflowMode)
    (x : Model fmt) (tiny : Bool := isTinyAfterRounding x) : Model fmt :=
  match mode with
  | .gradual => x
  | .flushToZero =>
      if Model.isSubnormal x then Model.zero fmt (Model.signBit x) else x
  | .flushTinyAfterRounding =>
      if tiny then Model.zero fmt (Model.signBit x) else x

/--
The magnitude `num / den` aligned to the discarded-bit boundary of its gradual rounding, as a
numerator and a denominator: below the normal range at the subnormal spacing, and within it at
the precision of its binade. This is the quotient that `roundQuot` rounds.
-/
def alignedRatio (fmt : FloatFormat) (num den : Nat) : Nat × Nat :=
  let exponent := Numerics.RationalBinary.floorLog2 num den
  if exponent < fmt.minNormalExponent then
    (Nat.shiftLeft num fmt.subnormalAlignExp, den)
  else Numerics.RationalBinary.scaleByPowerOfTwo num den (Int.ofNat fmt.fracWidth - exponent)

/--
Whether the stochastic draw of `entropy` rounds the magnitude `num / den` up, away from zero:
`entropy % d < n % d` for its aligned ratio `n / d` (`alignedRatio`), the choice of
`roundQuot .stochastic`. Otherwise the draw truncates it.
-/
@[inline] def stochasticRoundsUp (fmt : FloatFormat) (entropy num den : Nat) : Bool :=
  let ratio := alignedRatio fmt num den
  entropy % ratio.2 < ratio.1 % ratio.2

/--
Whether the exact magnitude `num / den` of sign `sign` is tiny after rounding under `rounding`,
given its gradually rounded encoding `rounded`.

For the six `IEEERoundingMode` directions this is IEEE 754-2019 tininess after rounding,
`rationalIsTinyAfterRoundingScaled`, for a nonzero magnitude: rounding to the destination precision
with an unbounded exponent range gives a magnitude below the smallest normal. A stochastic rounding
is the rounding away from zero or toward zero that its draw of `entropy` chose
(`stochasticRoundsUp`), and it is tiny after rounding exactly when that direction is: the one draw
chooses `rounded` and rounds the magnitude on the unbounded grid. So a flushed result is free of
subnormals, and the flush and the underflow flag agree. Under every rule an exact zero, which is
delivered as a zero, counts as tiny, and flushing it gives the same zero.
-/
@[inline] def tinyAfterRounding (fmt : FloatFormat) (rounding : RoundingMode) (sign : Bool)
    (entropy num den : Nat) (rounded : Model fmt) : Bool :=
  match ieeeRoundingMode? rounding with
  | some mode => rationalIsTinyAfterRoundingScaled fmt mode sign num den 0 rounded
  | none =>
      rationalIsTinyAfterRoundingScaled fmt
        (if stochasticRoundsUp fmt entropy num den then .away else .towardZero) sign num den 0
        rounded

/-- A rounding direction other than stochastic decides tininess without the entropy. -/
theorem tinyAfterRounding_entropy {rounding : RoundingMode} (h : rounding ≠ .stochastic)
    (fmt : FloatFormat) (sign : Bool) (entropy num den : Nat) (rounded : Model fmt) :
    tinyAfterRounding fmt rounding sign entropy num den rounded =
      tinyAfterRounding fmt rounding sign 0 num den rounded := by
  cases rounding <;> simp_all [tinyAfterRounding, ieeeRoundingMode?]

/--
Round the nonnegative rational magnitude `num / den` into `fmt` with the requested sign.

This is the statically checked arithmetic core, used once a caller has established `den > 0`.
Below half the least subnormal the rounding direction alone decides the result, so the subnormal
alignment shift is never built for such inputs. Stochastic rounding is the exception. Its outcome
depends on the exact remainder, so it does shift `num` by the full alignment
`fmt.exponentBias + fmt.fracWidth - 1`.
-/
def roundRatGeneralOfDenNeZero (fmt : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (sign : Bool) (num den : Nat) (_hden : den ≠ 0) : Model fmt :=
  let precision := fmt.fracWidth
  let minNormal := fmt.minNormalExponent
  let maxNormal := fmt.maxNormalExponent
  let overflow := overflowResult fmt policy.overflow policy.rounding sign
  let gradual : Model fmt :=
    if num == 0 then
      Model.zero fmt sign
    else
      let exponent := Numerics.RationalBinary.floorLog2 num den
      if exponent > maxNormal then
        overflow
      else if exponent < minNormal then
        let tiny :=
          if exponent + 1 < fmt.minSubnormalExponent then
            tinyRoundsMagnitudeUp? policy.rounding sign
          else
            none
        match tiny with
        | some true => Model.ofFields fmt sign 0 1
        | some false => Model.zero fmt sign
        | none =>
            let shift := fmt.subnormalAlignExp
            let fraction :=
              roundQuot policy.rounding sign entropy (Nat.shiftLeft num shift) den
            Model.packRoundedSubnormal fmt sign (Model.zero fmt sign) fraction
      else
        let shift : Int := Int.ofNat precision - exponent
        let rounded := Numerics.RationalBinary.applyScaled (roundQuot policy.rounding sign entropy)
          num den shift
        Model.packRoundedNormal fmt sign overflow exponent rounded
  applyUnderflow fmt policy.underflow gradual
    (tinyAfterRounding fmt policy.rounding sign entropy num den gradual)

/--
Round the nonnegative rational magnitude `num / den` into `fmt` with the requested sign.

A zero denominator returns `none`. Otherwise the function first performs gradual quantization and
then applies `policy.underflow`. The order matters at the normal/subnormal boundary, where a value
below the smallest normal can still round up to that normal value: `.flushToZero` keeps that
value, and `.flushTinyAfterRounding` flushes it when the value is tiny after rounding.
-/
def roundRatGeneral (fmt : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (sign : Bool) (num den : Nat) : Option (Model fmt) :=
  if hden : den = 0 then
    none
  else
    some (roundRatGeneralOfDenNeZero fmt policy entropy sign num den hden)

/--
Round an exact rational magnitude into `fmt` under `policy`.

Nearest-even with native overflow and gradual underflow is the canonical `Model.roundRat`
operation for every complete format descriptor. Other rounding, overflow, or underflow policies
use the general algorithm above. A zero denominator returns `none` uniformly, including for
finite-only formats that have no NaN encoding.
-/
def roundRat (fmt : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (sign : Bool) (num den : Nat) : Option (Model fmt) :=
  if hden : den = 0 then
    none
  else if policy == QuantizationPolicy.nearest then
    some (Model.roundRat fmt sign num den)
  else
    some (roundRatGeneralOfDenNeZero fmt policy entropy sign num den hden)

/--
The shifts `(up, down)` that align `(num / den) * 2 ^ exponent` to the discarded-bit boundary of its
gradual rounding, as `num * 2 ^ up` over `den * 2 ^ down`: below the normal range at the subnormal
spacing, and within it at the precision of its binade. These are the shifts of the quotients that
`Internal.roundRatScaled` rounds, and for a nonzero `num` the pair is `alignedRatio` of the
numerator and denominator that `scaleByPowerOfTwo` builds.
-/
def Internal.alignedShifts (fmt : FloatFormat) (num den : Nat) (exponent : Int) : Nat × Nat :=
  let leading := Numerics.RationalBinary.floorLog2 num den + exponent
  if leading < fmt.minNormalExponent then
    (exponent.toNat + fmt.subnormalAlignExp, (-exponent).toNat)
  else
    let shift : Int := Int.ofNat fmt.fracWidth - leading
    (exponent.toNat + shift.toNat, (-exponent).toNat + (-shift).toNat)

/--
`stochasticRoundsUp` at `(num / den) * 2 ^ exponent` for a positive `den`, computed without
building the numerator and denominator that `scaleByPowerOfTwo` builds: the draw of
`Internal.roundQuotScaled` at the shifts of `Internal.alignedShifts`, which compares the entropy
reduced by `Internal.modShiftLeft` with the reduced remainder of `Internal.scaledDivision`.
-/
@[inline] def Internal.stochasticRoundsUpScaled (fmt : FloatFormat) (entropy num den : Nat)
    (exponent : Int) : Bool :=
  let shifts := Internal.alignedShifts fmt num den exponent
  Numerics.Dyadic.isLessNonnegativeFields (Internal.modShiftLeft entropy den shifts.2) 0
    (Internal.scaledDivision num den shifts.1 shifts.2).2.1 ((min shifts.1 shifts.2 : Nat) : Int)

/--
The policy engine `roundRatGeneralOfDenNeZero` at the exact rational `(num / den) * 2 ^ exponent`,
the pair `(num * 2 ^ exponent.toNat, den * 2 ^ (-exponent).toNat)` that `scaleByPowerOfTwo` builds
(`Internal.roundRatScaled_eq`), computed without building that pair. The leading exponent is read
from `num / den` and `exponent`, the quotients go through `Internal.roundQuotScaled`, and tininess
compares the scaled rational with its boundary by `compareDyadicScaled?`, for stochastic rounding
in the direction that its draw takes (`Internal.stochasticRoundsUpScaled`). So for a dyadic or a
quotient of dyadics the integers it builds are about as wide as the significands, the precision of
`fmt` and the entropy, whatever the exponents.
-/
def Internal.roundRatScaled (fmt : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (sign : Bool) (num den : Nat) (exponent : Int) : Model fmt :=
  let overflow := overflowResult fmt policy.overflow policy.rounding sign
  let gradual : Model fmt :=
    if num == 0 then
      Model.zero fmt sign
    else
      let leading := Numerics.RationalBinary.floorLog2 num den + exponent
      if leading > fmt.maxNormalExponent then
        overflow
      else if leading < fmt.minNormalExponent then
        let tiny :=
          if leading + 1 < fmt.minSubnormalExponent then
            tinyRoundsMagnitudeUp? policy.rounding sign
          else
            none
        match tiny with
        | some true => Model.ofFields fmt sign 0 1
        | some false => Model.zero fmt sign
        | none =>
            let fraction := Internal.roundQuotScaled policy.rounding sign entropy num den
              (exponent.toNat + fmt.subnormalAlignExp) (-exponent).toNat
            Model.packRoundedSubnormal fmt sign (Model.zero fmt sign) fraction
      else
        let shift : Int := Int.ofNat fmt.fracWidth - leading
        let rounded := Internal.roundQuotScaled policy.rounding sign entropy num den
          (exponent.toNat + shift.toNat) ((-exponent).toNat + (-shift).toNat)
        Model.packRoundedNormal fmt sign overflow leading rounded
  applyUnderflow fmt policy.underflow gradual
    (match ieeeRoundingMode? policy.rounding with
      | some mode => rationalIsTinyAfterRoundingScaled fmt mode sign num den exponent gradual
      | none =>
          rationalIsTinyAfterRoundingScaled fmt
            (if Internal.stochasticRoundsUpScaled fmt entropy num den exponent then .away
              else .towardZero)
            sign num den exponent gradual)

/-- Scaling the numerator and the denominator by their powers of two leaves the comparison of the
scaled rational with a dyadic unchanged. -/
private theorem compareDyadicScaled?_mul_two_pow (negative : Bool) (num den : Nat)
    (exponent : Int) (value : Numerics.Dyadic) (hden : den ≠ 0) :
    RationalBinary.compareDyadicScaled? negative (num * 2 ^ exponent.toNat)
        (den * 2 ^ (-exponent).toNat) 0 value =
      RationalBinary.compareDyadicScaled? negative num den exponent value := by
  have hscaled : den * 2 ^ (-exponent).toNat ≠ 0 :=
    Nat.mul_ne_zero hden (Nat.two_pow_pos _).ne'
  rw [compareDyadicScaled?_eq_compare _ _ _ _ _ hscaled,
    compareDyadicScaled?_eq_compare _ _ _ _ _ hden]
  have hreal : scaledRatToReal (num * 2 ^ exponent.toNat) (den * 2 ^ (-exponent).toNat) 0 =
      scaledRatToReal num den exponent := by
    have := scaleByPowerOfTwo_real num den exponent
    simp only [RationalBinary.scaleByPowerOfTwo_eq_shifts, Nat.shiftLeft_eq] at this
    rw [← this]
    simp [scaledRatToReal]
  simp only [signedScaledRatToReal, hreal]

/-- Scaling the numerator and the denominator by their powers of two leaves tininess after
rounding unchanged, in every direction. -/
private theorem rationalIsTinyAfterRoundingScaled_mul_two_pow (fmt : FloatFormat)
    (mode : IEEERoundingMode) (sign : Bool) (num den : Nat) (exponent : Int) (hden : den ≠ 0)
    (rounded : Model fmt) :
    rationalIsTinyAfterRoundingScaled fmt mode sign (num * 2 ^ exponent.toNat)
        (den * 2 ^ (-exponent).toNat) 0 rounded =
      rationalIsTinyAfterRoundingScaled fmt mode sign num den exponent rounded := by
  unfold rationalIsTinyAfterRoundingScaled
  simp only [compareDyadicScaled?_mul_two_pow _ _ _ _ _ hden]

/-- The draw of `Internal.roundQuotScaled` at the shifts `up` and `down` compares the entropy with
the remainder of `num * 2 ^ up` over `den * 2 ^ down`, both modulo `den * 2 ^ down`. -/
private theorem isLessNonnegativeFields_scaledDivision (entropy num den up down : Nat)
    (hden : den ≠ 0) :
    Numerics.Dyadic.isLessNonnegativeFields (Internal.modShiftLeft entropy den down) 0
        (Internal.scaledDivision num den up down).2.1 ((min up down : Nat) : Int) =
      decide (entropy % (den * 2 ^ down) < num * 2 ^ up % (den * 2 ^ down)) := by
  rw [isLessNonnegativeFields_shift, modShiftLeft_eq entropy den down hden,
    scaledDivision_eq num den up down hden]
  dsimp only
  have hup : num * 2 ^ up = num * 2 ^ (up - min up down) * 2 ^ min up down := by
    rw [Nat.mul_assoc, ← pow_add, show up - min up down + min up down = up by omega]
  have hdown : den * 2 ^ down = den * 2 ^ (down - min up down) * 2 ^ min up down := by
    rw [Nat.mul_assoc, ← pow_add, show down - min up down + min up down = down by omega]
  rw [hup, hdown, Nat.mul_mod_mul_right]

/-- For a nonzero `num`, `alignedRatio` of the pair that `scaleByPowerOfTwo` builds is `num` and
`den` shifted by `Internal.alignedShifts`. -/
private theorem alignedRatio_mul_two_pow (fmt : FloatFormat) (num den : Nat) (exponent : Int)
    (hnum : num ≠ 0) (hden : den ≠ 0) :
    alignedRatio fmt (num * 2 ^ exponent.toNat) (den * 2 ^ (-exponent).toNat) =
      (num * 2 ^ (Internal.alignedShifts fmt num den exponent).1,
        den * 2 ^ (Internal.alignedShifts fmt num den exponent).2) := by
  have hleading :
      RationalBinary.floorLog2 (num * 2 ^ exponent.toNat) (den * 2 ^ (-exponent).toNat) =
        RationalBinary.floorLog2 num den + exponent := by
    have := floorLog2_scaleByPowerOfTwo num den exponent hnum hden
    simpa only [RationalBinary.scaleByPowerOfTwo_eq_shifts, Nat.shiftLeft_eq] using this
  unfold alignedRatio Internal.alignedShifts
  simp only [hleading]
  by_cases hbelow : RationalBinary.floorLog2 num den + exponent < fmt.minNormalExponent
  · simp only [hbelow, ↓reduceIte, Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.mul_assoc, ← pow_add]
  · simp only [hbelow, ↓reduceIte, RationalBinary.scaleByPowerOfTwo_eq_shifts, Nat.shiftLeft_eq,
      Nat.mul_assoc, ← pow_add]

/-- `Internal.stochasticRoundsUpScaled` is `stochasticRoundsUp` at the pair that
`scaleByPowerOfTwo num den exponent` builds. -/
private theorem stochasticRoundsUpScaled_eq_mul (fmt : FloatFormat) (entropy num den : Nat)
    (exponent : Int) (hden : den ≠ 0) :
    Internal.stochasticRoundsUpScaled fmt entropy num den exponent =
      stochasticRoundsUp fmt entropy (num * 2 ^ exponent.toNat) (den * 2 ^ (-exponent).toNat) := by
  unfold Internal.stochasticRoundsUpScaled stochasticRoundsUp
  dsimp only
  rw [isLessNonnegativeFields_scaledDivision _ _ _ _ _ hden]
  by_cases hnum : num = 0
  · subst hnum
    have hzero (den' : Nat) : (alignedRatio fmt 0 den').1 = 0 := by
      unfold alignedRatio
      dsimp only
      split <;> simp [RationalBinary.scaleByPowerOfTwo_eq_shifts]
    simp [hzero]
  · rw [alignedRatio_mul_two_pow fmt num den exponent hnum hden]

private theorem roundRatScaled_eq_mul (fmt : FloatFormat) (policy : QuantizationPolicy)
    (entropy : Nat) (sign : Bool) (num den : Nat) (exponent : Int) (hden : den ≠ 0)
    (hscaled : den * 2 ^ (-exponent).toNat ≠ 0) :
    Internal.roundRatScaled fmt policy entropy sign num den exponent =
      roundRatGeneralOfDenNeZero fmt policy entropy sign (num * 2 ^ exponent.toNat)
        (den * 2 ^ (-exponent).toNat) hscaled := by
  have hleading (hnum : num ≠ 0) :
      RationalBinary.floorLog2 (num * 2 ^ exponent.toNat) (den * 2 ^ (-exponent).toNat) =
        RationalBinary.floorLog2 num den + exponent := by
    have := floorLog2_scaleByPowerOfTwo num den exponent hnum hden
    simpa only [RationalBinary.scaleByPowerOfTwo_eq_shifts, Nat.shiftLeft_eq] using this
  have hsubnormal :
      roundQuot policy.rounding sign entropy
          (Nat.shiftLeft (num * 2 ^ exponent.toNat) fmt.subnormalAlignExp)
          (den * 2 ^ (-exponent).toNat) =
        Internal.roundQuotScaled policy.rounding sign entropy num den
          (exponent.toNat + fmt.subnormalAlignExp) (-exponent).toNat := by
    rw [Internal.roundQuotScaled_eq _ _ _ _ _ _ _ hden, Nat.shiftLeft_eq', Nat.shiftLeft_eq,
      Nat.mul_assoc, ← pow_add]
  have hnormal (shift : Int) :
      RationalBinary.applyScaled (roundQuot policy.rounding sign entropy)
          (num * 2 ^ exponent.toNat) (den * 2 ^ (-exponent).toNat) shift =
        Internal.roundQuotScaled policy.rounding sign entropy num den
          (exponent.toNat + shift.toNat) ((-exponent).toNat + (-shift).toNat) := by
    simp only [RationalBinary.applyScaled, RationalBinary.scaleByPowerOfTwo_eq_shifts,
      Nat.shiftLeft_eq]
    rw [Internal.roundQuotScaled_eq _ _ _ _ _ _ _ hden, pow_add, pow_add, Nat.mul_assoc,
      Nat.mul_assoc]
  have htiny (rounded : Model fmt) :
      tinyAfterRounding fmt policy.rounding sign entropy (num * 2 ^ exponent.toNat)
          (den * 2 ^ (-exponent).toNat) rounded =
        match ieeeRoundingMode? policy.rounding with
        | some mode => rationalIsTinyAfterRoundingScaled fmt mode sign num den exponent rounded
        | none =>
            rationalIsTinyAfterRoundingScaled fmt
              (if Internal.stochasticRoundsUpScaled fmt entropy num den exponent then .away
                else .towardZero)
              sign num den exponent rounded := by
    unfold tinyAfterRounding
    rw [stochasticRoundsUpScaled_eq_mul fmt entropy num den exponent hden]
    cases ieeeRoundingMode? policy.rounding <;>
      exact rationalIsTinyAfterRoundingScaled_mul_two_pow _ _ _ _ _ _ hden _
  -- `applyUnderflow`'s optional tininess argument depends on the rounded value, which keeps `simp`
  -- from rewriting that value under it, so it is unfolded first.
  unfold Internal.roundRatScaled roundRatGeneralOfDenNeZero applyUnderflow
  simp only [htiny]
  by_cases hnum : num = 0
  · subst hnum
    rw [Nat.zero_mul]
    rfl
  · have hcondition : (num * 2 ^ exponent.toNat == 0) = (num == 0) := by simp [hnum]
    rw [hcondition]
    simp only [hleading hnum, hsubnormal, hnormal]

/-- Two rational inputs with the same numerator and denominator round alike. -/
private theorem roundRatGeneralOfDenNeZero_congr (fmt : FloatFormat) (policy : QuantizationPolicy)
    (entropy : Nat) (sign : Bool) {num num' den den' : Nat} (hnum : num = num')
    (hden : den = den') (hd : den ≠ 0) (hd' : den' ≠ 0) :
    roundRatGeneralOfDenNeZero fmt policy entropy sign num den hd =
      roundRatGeneralOfDenNeZero fmt policy entropy sign num' den' hd' := by
  subst hnum hden
  rfl

/--
The bounded engine `Internal.roundRatScaled` is the policy engine at the pair that
`scaleByPowerOfTwo num den exponent` builds, for every policy, entropy and nonzero `den`.
-/
theorem Internal.roundRatScaled_eq (fmt : FloatFormat) (policy : QuantizationPolicy)
    (entropy : Nat) (sign : Bool) (num den : Nat) (exponent : Int) (hden : den ≠ 0) :
    Internal.roundRatScaled fmt policy entropy sign num den exponent =
      roundRatGeneralOfDenNeZero fmt policy entropy sign
        (RationalBinary.scaleByPowerOfTwo num den exponent).1
        (RationalBinary.scaleByPowerOfTwo num den exponent).2
        (RationalBinary.scaleByPowerOfTwo_snd_ne_zero num den exponent hden) := by
  rw [roundRatScaled_eq_mul fmt policy entropy sign num den exponent hden
    (Nat.mul_ne_zero hden (Nat.two_pow_pos _).ne')]
  exact roundRatGeneralOfDenNeZero_congr _ _ _ _
    (by simp only [RationalBinary.scaleByPowerOfTwo_eq_shifts, Nat.shiftLeft_eq])
    (by simp only [RationalBinary.scaleByPowerOfTwo_eq_shifts, Nat.shiftLeft_eq]) _ _

/--
Round an exact signed dyadic with the independent rational policy algorithm.

It never dispatches to the directed dyadic rounders. It serves the policies outside the directed
dispatch, and `Rounding.Policy.Agreement` compares it with `Internal.Directed.roundDyadic`.
-/
def roundDyadicGeneral (fmt : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (value : Numerics.Dyadic) : Model fmt :=
  match value.exponent with
  | .ofNat shift =>
      roundRatGeneralOfDenNeZero fmt policy entropy value.negative
        (Nat.shiftLeft value.significand shift) 1 (by decide)
  | .negSucc shift =>
      roundRatGeneralOfDenNeZero fmt policy entropy value.negative value.significand
        (Nat.shiftLeft 1 (shift + 1)) (by simp)

/--
`roundDyadicGeneral` as compiled code runs it: `Internal.roundRatScaled` of the significand over
one, scaled by the exponent, so an exponent far outside the range of `fmt` builds no power of two
of its size.
-/
@[inline] def Internal.roundDyadicGeneral (fmt : FloatFormat) (policy : QuantizationPolicy)
    (entropy : Nat) (value : Numerics.Dyadic) : Model fmt :=
  Internal.roundRatScaled fmt policy entropy value.negative value.significand 1 value.exponent

/-- Compiled general dyadic rounding scales the exponent instead of shifting it in. -/
@[csimp] theorem roundDyadicGeneral_eq_internal :
    @roundDyadicGeneral = @Internal.roundDyadicGeneral := by
  funext fmt policy entropy value
  unfold Internal.roundDyadicGeneral roundDyadicGeneral
  rw [Internal.roundRatScaled_eq _ _ _ _ _ _ _ one_ne_zero]
  rcases value with ⟨negative, significand, exponent⟩
  cases exponent <;> rfl

/-! ## Sticky folds under a deterministic rounding rule

Every rounding rule but stochastic rounding reads a magnitude down to the bit below its guard bit
only, and tininess compares it with boundaries of at most `fracWidth + 2` significant bits. So the
general engine cannot tell a magnitude from the fold of its low bits into a sticky bit that keeps
`fracWidth + 3` bits (`roundDyadicGeneral_shiftRightJam`). The stochastic draw reads every bit of
the remainder, so it can.
-/

/-- A deterministic rule rounds `value * 2 ^ up` over `2 ^ down`, for `up ≤ down`, as `value` over
`2 ^ (down - up)`. -/
private theorem roundQuotScaled_one (mode : IEEERoundingMode) (sign : Bool)
    (entropy value up down : Nat) (hle : up ≤ down) :
    Internal.roundQuotScaled mode.toRoundingMode sign entropy value 1 up down =
      roundQuot mode.toRoundingMode sign entropy value (2 ^ (down - up)) := by
  have hdivision : Internal.scaledDivision value 1 up down =
      Internal.scaledDivision value 1 0 (down - up) := by
    unfold Internal.scaledDivision
    simp only [Nat.min_eq_left hle, Nat.zero_min, Nat.sub_self, Nat.sub_zero]
  have hshift : Internal.roundQuotScaled mode.toRoundingMode sign entropy value 1 up down =
      Internal.roundQuotScaled mode.toRoundingMode sign entropy value 1 0 (down - up) := by
    unfold Internal.roundQuotScaled
    rw [hdivision]
    cases mode <;> rfl
  rw [hshift, Internal.roundQuotScaled_eq _ _ _ _ _ _ _ one_ne_zero, pow_zero, Nat.mul_one,
    Nat.one_mul]

/-- A deterministic rule rounds the fold of the low `discard` bits of `value` over
`2 ^ (shift - discard)` as it rounds `value` over `2 ^ shift`, when the guard bit stays above the
fold. -/
private theorem roundQuot_shiftRightJam (mode : IEEERoundingMode) (sign : Bool)
    (entropy value discard shift : Nat) (hguard : discard + 2 ≤ shift) :
    roundQuot mode.toRoundingMode sign entropy (Numerics.shiftRightJam value discard)
        (2 ^ (shift - discard)) =
      roundQuot mode.toRoundingMode sign entropy value (2 ^ shift) := by
  rw [roundQuot_eq_roundQuotient _ _ _ _ _ (Nat.two_pow_pos _).ne',
    roundQuot_eq_roundQuotient _ _ _ _ _ (Nat.two_pow_pos _).ne',
    ← roundShiftRight_eq_roundQuotient, ← roundShiftRight_eq_roundQuotient]
  exact roundShiftRight_shiftRightJam _ value discard shift hguard

/-- A quotient site of `Internal.roundRatScaled` over one that shifts right by at least
`discard + 2` cannot tell a magnitude from the fold of its low `discard` bits. -/
private theorem roundQuotScaled_shiftRightJam (mode : IEEERoundingMode) (sign : Bool)
    (entropy magnitude discard up down up' down' : Nat)
    (hshift : (up' : Int) - down' = up - down + discard) (hguard : up + discard + 2 ≤ down) :
    Internal.roundQuotScaled mode.toRoundingMode sign entropy
        (Numerics.shiftRightJam magnitude discard) 1 up' down' =
      Internal.roundQuotScaled mode.toRoundingMode sign entropy magnitude 1 up down := by
  rw [roundQuotScaled_one mode sign entropy _ up' down' (by omega),
    roundQuotScaled_one mode sign entropy _ up down (by omega),
    show down' - up' = down - up - discard by omega]
  exact roundQuot_shiftRightJam mode sign entropy magnitude discard (down - up) (by omega)

/-- Tininess of a magnitude over one cannot tell it from the fold of its low `discard` bits when
`fracWidth + 2` bits stay above the fold: its boundaries have at most `fracWidth + 2` significant
bits (`cmpDyadic_shiftRightJam`). -/
private theorem rationalIsTinyAfterRoundingScaled_shiftRightJam (fmt : FloatFormat)
    (mode : IEEERoundingMode) (sign : Bool) (magnitude : Nat) (exponent : Int) (discard : Nat)
    (hleading : discard + (fmt.fracWidth + 2) ≤ magnitude.log2) (rounded : Model fmt) :
    rationalIsTinyAfterRoundingScaled fmt mode sign (Numerics.shiftRightJam magnitude discard) 1
        (exponent + discard) rounded =
      rationalIsTinyAfterRoundingScaled fmt mode sign magnitude 1 exponent rounded := by
  have hreal (value : Nat) (scale : Int) : scaledRatToReal value 1 scale =
      ({ negative := false, significand := value, exponent := scale } :
        Numerics.Dyadic).toReal := by
    simp [scaledRatToReal, bpow, FloatLib.Floats.Formats.Flocq.bpow, Numerics.binaryRadix,
      Numerics.Radix.toReal]
  have hswap (left right : ℝ) : compare left right = (compare right left).swap := by
    rw [← cmp_eq_compare, ← cmp_eq_compare, cmp_swap]
  have hcompare (boundary : Numerics.Dyadic)
      (hboundary : boundary.significand < 2 ^ (fmt.fracWidth + 2)) :
      RationalBinary.compareDyadicScaled? false (Numerics.shiftRightJam magnitude discard) 1
          (exponent + discard) boundary =
        RationalBinary.compareDyadicScaled? false magnitude 1 exponent boundary := by
    have hfold := cmpDyadic_shiftRightJam boundary false magnitude exponent discard _ hboundary
      hleading
    rw [cmpDyadic_eq_compare, cmpDyadic_eq_compare] at hfold
    rw [compareDyadicScaled?_false_eq_compare _ _ _ _ one_ne_zero,
      compareDyadicScaled?_false_eq_compare _ _ _ _ one_ne_zero, hreal, hreal, hswap, hfold,
      ← hswap]
  have hpow : pow2 fmt.fracWidth = 2 ^ fmt.fracWidth := pow2_eq_two_pow _
  have hgrow : 2 ^ (fmt.fracWidth + 2) = 4 * 2 ^ fmt.fracWidth := by
    rw [pow_add, Nat.mul_comm]; rfl
  have hpositive := Nat.two_pow_pos fmt.fracWidth
  have hnormal := hcompare (minNormalDyadic fmt) (by simp only [minNormalDyadic, hpow]; omega)
  have hpredecessor := hcompare (underflowPredecessor fmt)
    (by simp only [underflowPredecessor, hpow]; omega)
  have hmidpoint := hcompare (underflowMidpoint fmt)
    (by simp only [underflowMidpoint, hpow]; omega)
  unfold rationalIsTinyAfterRoundingScaled
  cases mode <;> cases sign <;>
    simp only [IEEERoundingMode.roundsAwayFromZero, hnormal, hpredecessor, hmidpoint,
      Bool.false_eq_true, ite_true, ite_false, Bool.not_false, Bool.not_true]

/-- Under a deterministic rule, `Internal.roundRatScaled` over one cannot tell a magnitude from the
fold of its low `discard` bits when `fracWidth + 2` bits stay above the fold, under every overflow
and underflow policy. -/
private theorem roundRatScaled_shiftRightJam (fmt : FloatFormat) (mode : IEEERoundingMode)
    (overflow : OverflowMode) (underflow : UnderflowMode) (entropy : Nat) (sign : Bool)
    (magnitude : Nat) (exponent : Int) (discard : Nat)
    (hleading : discard + fmt.fracWidth + 2 ≤ magnitude.log2) :
    Internal.roundRatScaled fmt { rounding := mode.toRoundingMode, overflow, underflow } entropy
        sign (Numerics.shiftRightJam magnitude discard) 1 (exponent + discard) =
      Internal.roundRatScaled fmt { rounding := mode.toRoundingMode, overflow, underflow } entropy
        sign magnitude 1 exponent := by
  have hmagnitude : magnitude ≠ 0 := by
    rintro rfl
    simp at hleading
  have hfold : Numerics.shiftRightJam magnitude discard ≠ 0 :=
    Numerics.shiftRightJam_ne_zero magnitude discard
      ((Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.log2_self_le hmagnitude))
  have hlog := Numerics.log2_shiftRightJam magnitude discard
  have hleadingEq : RationalBinary.floorLog2 (Numerics.shiftRightJam magnitude discard) 1 +
      (exponent + discard) = RationalBinary.floorLog2 magnitude 1 + exponent := by
    rw [floorLog2_den_one _ hfold, floorLog2_den_one _ hmagnitude, hlog]
    omega
  have hsubnormal
      (hbelow : RationalBinary.floorLog2 magnitude 1 + exponent < fmt.minNormalExponent) :
      Internal.roundQuotScaled mode.toRoundingMode sign entropy
          (Numerics.shiftRightJam magnitude discard) 1
          ((exponent + discard).toNat + fmt.subnormalAlignExp) (-(exponent + discard)).toNat =
        Internal.roundQuotScaled mode.toRoundingMode sign entropy magnitude 1
          (exponent.toNat + fmt.subnormalAlignExp) (-exponent).toNat := by
    rw [floorLog2_den_one _ hmagnitude] at hbelow
    have halign := fmt.subnormalAlignExp_add_one
    simp only [FloatFormat.minNormalExponent, Int.ofNat_eq_natCast] at hbelow
    apply roundQuotScaled_shiftRightJam <;> omega
  have hnormal (shift : Int) (hshift : shift =
        Int.ofNat fmt.fracWidth - (RationalBinary.floorLog2 magnitude 1 + exponent)) :
      Internal.roundQuotScaled mode.toRoundingMode sign entropy
          (Numerics.shiftRightJam magnitude discard) 1
          ((exponent + discard).toNat + shift.toNat)
          ((-(exponent + discard)).toNat + (-shift).toNat) =
        Internal.roundQuotScaled mode.toRoundingMode sign entropy magnitude 1
          (exponent.toNat + shift.toNat) ((-exponent).toNat + (-shift).toNat) := by
    rw [floorLog2_den_one _ hmagnitude] at hshift
    simp only [Int.ofNat_eq_natCast] at hshift
    apply roundQuotScaled_shiftRightJam <;> omega
  unfold Internal.roundRatScaled applyUnderflow
  simp only [ieeeRoundingMode?_toRoundingMode, beq_iff_eq, hmagnitude, hfold, ite_false,
    hleadingEq, hnormal _ rfl,
    rationalIsTinyAfterRoundingScaled_shiftRightJam fmt mode sign magnitude exponent discard
      (by omega)]
  by_cases hbelow : RationalBinary.floorLog2 magnitude 1 + exponent < fmt.minNormalExponent
  · simp only [hsubnormal hbelow]
  · simp only [hbelow, ite_false]

/--
Under every policy whose rounding rule is not stochastic, the general engine cannot tell a dyadic
from the fold of the low `discard` bits of its significand into a sticky bit, when
`fracWidth + 2` bits stay above the fold. Its quotients read the significand down to the bit below
their guard bit (`roundShiftRight_shiftRightJam`), and tininess compares it with boundaries of at
most `fracWidth + 2` significant bits (`cmpDyadic_shiftRightJam`).
-/
theorem roundDyadicGeneral_shiftRightJam (fmt : FloatFormat) (policy : QuantizationPolicy)
    (entropy : Nat) (hrounding : policy.rounding ≠ .stochastic) (negative : Bool)
    (magnitude : Nat) (exponent : Int) (discard : Nat)
    (hleading : discard + fmt.fracWidth + 2 ≤ magnitude.log2) :
    roundDyadicGeneral fmt policy entropy
        { negative, significand := Numerics.shiftRightJam magnitude discard
          exponent := exponent + discard } =
      roundDyadicGeneral fmt policy entropy { negative, significand := magnitude, exponent } := by
  rcases policy with ⟨rounding, overflow, underflow⟩
  obtain ⟨mode, rfl⟩ : ∃ mode : IEEERoundingMode, rounding = mode.toRoundingMode := by
    cases rounding with
    | nearest => exact ⟨.nearest, rfl⟩
    | nearestAway => exact ⟨.nearestAway, rfl⟩
    | towardZero => exact ⟨.towardZero, rfl⟩
    | up => exact ⟨.up, rfl⟩
    | down => exact ⟨.down, rfl⟩
    | away => exact ⟨.away, rfl⟩
    | stochastic => exact absurd rfl hrounding
  rw [roundDyadicGeneral_eq_internal]
  exact roundRatScaled_shiftRightJam fmt mode overflow underflow entropy negative magnitude
    exponent discard hleading

/--
Round an exact signed dyadic into a policy-aware format.

The six `IEEERoundingMode` directions with native overflow and gradual underflow use the dedicated
dyadic rounders of `Internal.Directed.roundDyadic`. Other policies use `roundDyadicGeneral`,
including stochastic, saturating, and flush-to-zero policies.
-/
@[inline] def roundDyadic (fmt : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (value : Numerics.Dyadic) : Model fmt :=
  match policyIEEERoundingMode? policy with
  | some mode => Internal.Directed.roundDyadic fmt mode value
  | none => roundDyadicGeneral fmt policy entropy value

/--
Under every policy whose rounding rule is not stochastic, `roundDyadic` cannot tell a dyadic from
the fold of the low `discard` bits of its significand into a sticky bit, when `fracWidth + 2` bits
stay above the fold: the directed rounders cannot (`Internal.Directed.roundDyadic_shiftRightJam`),
and neither can the general engine (`roundDyadicGeneral_shiftRightJam`).
-/
theorem roundDyadic_shiftRightJam (fmt : FloatFormat) (policy : QuantizationPolicy)
    (entropy : Nat) (hrounding : policy.rounding ≠ .stochastic) (negative : Bool)
    (magnitude : Nat) (exponent : Int) (discard : Nat)
    (hleading : discard + fmt.fracWidth + 2 ≤ magnitude.log2) :
    roundDyadic fmt policy entropy
        { negative, significand := Numerics.shiftRightJam magnitude discard
          exponent := exponent + discard } =
      roundDyadic fmt policy entropy { negative, significand := magnitude, exponent } := by
  unfold roundDyadic
  cases policyIEEERoundingMode? policy with
  | some mode =>
      exact Internal.Directed.roundDyadic_shiftRightJam fmt mode negative magnitude exponent discard
        hleading
  | none =>
      exact roundDyadicGeneral_shiftRightJam fmt policy entropy hrounding negative magnitude
        exponent discard hleading

/-- Quantize a finite source value. NaN and infinity give `none` and need a cast policy. -/
def castFinite? (src dst : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (x : Model src) : Option (Model dst) :=
  (Model.toDyadic? x).map (roundDyadic dst policy entropy)

end Policy

end FloatLib.Floats.Formats.BinaryInterchange.Model
