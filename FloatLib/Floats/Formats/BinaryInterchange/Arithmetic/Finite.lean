/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Proof
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Policy.Proof

import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Logarithm
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.NearestEven
import FloatLib.Floats.Formats.BinaryInterchange.Model.Packing.Special
public import FloatLib.Numerics.Exact.Dyadic.Arithmetic.Runtime
meta import Mathlib.Tactic.DSimpPercent

/-!
# Executable exact-intermediate finite arithmetic

Storage and accumulation may use different precisions. `mulAddFinite?`, for example, can read FP8
operands and accumulate their product in FP32. These operations keep the exact intermediate
calculation apart from destination rounding. Inputs are decoded to exact dyadics, addition and
multiplication happen in the exact integer intermediate, and the result is rounded once into the
selected destination format and policy.

The checked operations return `Option`, where `none` means that an input was NaN or infinity, or
that division met a zero denominator. A successful result can still overflow according to the
selected output policy. Returning `none` keeps us from inventing arithmetic rules for storage
formats whose standards specify encodings and conversions but no standalone arithmetic. A
hardware-specific layer can add its documented exceptional-value behavior and prove refinement to
these finite paths.

Compiled code keeps every intermediate about as wide as the significands, the destination
precision and the entropy, except a sum under stochastic rounding. Division keeps the exponent
difference apart from the quotient of the significands (`divFinite_eq_internal`). Under every other
rounding rule, with every overflow and underflow policy, a sum is formed with
`addDyadicForRounding`, which folds an operand far below the other into a sticky bit
(`addFinite_eq_internal` and its siblings). The stochastic draw reads every bit of the exact sum, so
under stochastic rounding a sum is as wide as the exponent gap of its operands.

A sum, difference or fused multiply-add whose exact value is zero has no rounding to give its zero
a sign. So `Policy.addDyadic` takes the sign from the rounding rule and the signs of the two
summands, as IEEE 754-2019 Section 6.3 does for its rounding directions. In a format with signed
zero, `+1 + (-1)` is `-0` when the policy rounds toward negative infinity and `+0` under every
other rule. A format without negative zero returns its one zero, and a policy's overflow and
underflow choices never apply to an exact zero.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

open FloatLib.Numerics

/-- Exact dyadic product used before destination-format rounding. -/
@[inline] def mulDyadic (x y : Numerics.Dyadic) : Numerics.Dyadic :=
  dsimp% only [Numerics.Dyadic.mul, Numerics.Dyadic.mulFields] Numerics.Dyadic.mul x y

namespace Policy

/--
Sign of the zero of a sum whose exact value is zero, from the summand signs `leftSign` and
`rightSign` and the rounding rule `mode`.

For the five IEEE 754-2019 rounding directions (`.nearest`, `.nearestAway`, `.towardZero`, `.up`
and `.down`) this is the rule of Section 6.3. An exact zero sum of operands with opposite signs is
positive except toward negative infinity, where it is negative, and two zeros of the same sign keep
that sign. The other two rules go beyond the IEEE directions, so their signs are our choice.
`.away` is MPFR's `MPFR_RNDA`, rounding away from zero (not the IEEE `.nearestAway`), and gives
`+0` on cancellation as MPFR does. `.stochastic` takes the sign of nearest rounding, since an
exact zero leaves it nothing to randomize. `zeroSumSign_toRoundingMode` shows this agrees with
`IEEERoundingMode.zeroSumSign`.
-/
@[inline] def zeroSumSign (mode : RoundingMode) (leftSign rightSign : Bool) : Bool :=
  match mode with
  | .down => leftSign || rightSign
  | .nearest | .nearestAway | .towardZero | .up | .away | .stochastic =>
      leftSign && rightSign

/-- On an IEEE direction, the policy sign of an exact zero sum is that direction's sign. -/
@[simp] theorem zeroSumSign_toRoundingMode (mode : IEEERoundingMode) (leftSign rightSign : Bool) :
    zeroSumSign mode.toRoundingMode leftSign rightSign = mode.zeroSumSign leftSign rightSign := by
  cases mode <;> rfl

/--
Exact dyadic sum under the rounding rule `mode`. It is `Model.addDyadic`, except that a sum whose
exact value is zero gets the sign `zeroSumSign mode` of the two summand signs.

`Model.addDyadic` gives every exact zero sum the nearest-even sign, so the two agree except for
cancellation under rounding toward negative infinity.
-/
@[inline] def addDyadic (mode : RoundingMode) (left right : Numerics.Dyadic) : Numerics.Dyadic :=
  let exact := Model.addDyadic left right
  if exact.significand == 0 then
    { exact with negative := zeroSumSign mode left.negative right.negative }
  else
    exact

/--
The sum that compiled code rounds into `fmt` under `policy`. Under a policy whose rounding rule is
not stochastic, the operands are added with `Model.addDyadicForRounding (fmt.fracWidth + 3)`, so
operands far apart in exponent build no integer as wide as their exponent gap, and an exact zero
sum gets the sign of `addDyadic`. Under stochastic rounding it is `addDyadic`, the exact sum, whose
width grows with the exponent gap: the stochastic draw reads every bit of it.
`roundDyadic_addDyadicForRounding` shows that `roundDyadic` cannot tell the two apart.
-/
@[inline] def addDyadicForRounding (fmt : FloatFormat) (policy : QuantizationPolicy)
    (left right : Numerics.Dyadic) : Numerics.Dyadic :=
  match ieeeRoundingMode? policy.rounding with
  | some _ =>
      let sum := Model.addDyadicForRounding (fmt.fracWidth + 3) left right
      if sum.significand == 0 then
        { sum with negative := zeroSumSign policy.rounding left.negative right.negative }
      else
        sum
  | none => addDyadic policy.rounding left right

/--
Policy rounding of `addDyadicForRounding` is policy rounding of the exact sum, under every policy
and entropy (`roundDyadic_shiftRightJam`).
-/
theorem roundDyadic_addDyadicForRounding (fmt : FloatFormat) (policy : QuantizationPolicy)
    (entropy : Nat) (left right : Numerics.Dyadic) :
    roundDyadic fmt policy entropy (addDyadicForRounding fmt policy left right) =
      roundDyadic fmt policy entropy (addDyadic policy.rounding left right) := by
  unfold addDyadicForRounding addDyadic
  cases hmode : ieeeRoundingMode? policy.rounding with
  | none => rfl
  | some mode =>
      have hrounding : policy.rounding ≠ .stochastic := by
        intro hstochastic
        simp [hstochastic, ieeeRoundingMode?] at hmode
      dsimp only
      rcases Model.addDyadicForRounding_eq (fmt.fracWidth + 3) left right with
        h | ⟨discard, hzero, hlog, h⟩
      · rw [h]
      · have hfold : (Model.addDyadicForRounding (fmt.fracWidth + 3) left right).significand ≠ 0 :=
          fun hfold => hzero
            ((Model.addDyadicForRounding_significand_eq_zero_iff _ (by omega) _ _).1 hfold)
        simp only [beq_iff_eq, hfold, hzero, ite_false]
        rw [h, roundDyadic_shiftRightJam fmt policy entropy hrounding _ _ _ _ (by omega)]

end Policy

/--
Form the exact sum of two finite values and round it once into their common format.

A sum whose exact value is zero gives the format's zero, with the sign `Policy.zeroSumSign` gives
the policy's rounding rule and the two summand signs (`addFinite?_eq_zero_of_toRat_add_eq_zero`).
-/
def addFinite? (fmt : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (x y : Model fmt) : Option (Model fmt) := do
  let dx ← Model.toDyadic? x
  let dy ← Model.toDyadic? y
  pure (Policy.roundDyadic fmt policy entropy (Policy.addDyadic policy.rounding dx dy))

/-- `addFinite?` as compiled code runs it, with the sum `Policy.addDyadicForRounding`. -/
@[inline] def Internal.addFinite? (fmt : FloatFormat) (policy : QuantizationPolicy)
    (entropy : Nat) (x y : Model fmt) : Option (Model fmt) := do
  let dx ← Model.toDyadic? x
  let dy ← Model.toDyadic? y
  pure (Policy.roundDyadic fmt policy entropy (Policy.addDyadicForRounding fmt policy dx dy))

/-- Compiled policy addition folds far operands where the rounding cannot see it. -/
@[csimp] theorem addFinite_eq_internal : @addFinite? = @Internal.addFinite? := by
  funext fmt policy entropy x y
  simp only [addFinite?, Internal.addFinite?, Policy.roundDyadic_addDyadicForRounding]

/--
Form the exact difference of two finite values and round it once into their common format.

This is `addFinite?` of the negated right operand, so in a format with signed zero `x - x` is `-0`
when the policy rounds toward negative infinity and `+0` otherwise. A format without negative zero
returns its one zero.
-/
@[inline] def subFinite? (fmt : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (x y : Model fmt) : Option (Model fmt) :=
  addFinite? fmt policy entropy x (Model.neg y)

/--
Logical specification of finite multiplication.

Compiled format-specific dispatchers may replace the public entry point, but tables and proofs call
this definition itself, so their initialization cannot recurse through the compiled dispatcher.
-/
def mulFiniteSpec? (fmt : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (x y : Model fmt) : Option (Model fmt) := do
  let dx ← Model.toDyadic? x
  let dy ← Model.toDyadic? y
  pure (Policy.roundDyadic fmt policy entropy (mulDyadic dx dy))

private theorem mulFiniteSpec_isSome
    (fmt : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (x y : Model fmt) :
    (mulFiniteSpec? fmt policy entropy x y).isSome =
      (Model.isFinite x && Model.isFinite y) := by
  unfold mulFiniteSpec?
  rw [← Model.toDyadic?_isSome_eq_isFinite x,
    ← Model.toDyadic?_isSome_eq_isFinite y]
  cases Model.toDyadic? x <;> cases Model.toDyadic? y <;> rfl

/--
Every policy rounds an exact zero to the format's zero of the same sign. `Model.zero` gives
positive zero instead in a format without a signed zero.
-/
theorem Policy.roundDyadic_significand_zero (fmt : FloatFormat) (policy : QuantizationPolicy)
    (entropy : Nat) (sign : Bool) (exponent : Int) :
    Policy.roundDyadic fmt policy entropy { negative := sign, significand := 0, exponent } =
      Model.zero fmt sign := by
  unfold Policy.roundDyadic
  cases Policy.policyIEEERoundingMode? policy with
  | some mode =>
      cases mode <;>
        simp [Internal.Directed.roundDyadic, Model.roundDyadic_significand_zero,
          roundDyadicNearestAway, roundDyadicTowardZero, roundDyadicUp, roundDyadicDown,
          roundDyadicAway]
  | none =>
      have hzero : Model.isSubnormal (Model.zero fmt sign) = false := by
        unfold Model.zero
        split <;> simp [Model.isSubnormal]
      have hkeep : Model.zero fmt (sign && fmt.supportsSignedZero) = Model.zero fmt sign := by
        cases sign <;> cases hsigned : fmt.supportsSignedZero <;> simp [Model.zero, hsigned]
      rcases policy with ⟨rounding, overflow, underflow⟩
      cases exponent <;> cases underflow <;>
        simp [Policy.roundDyadicGeneral, Policy.roundRatGeneralOfDenNeZero,
          Policy.applyUnderflow, hzero, hkeep]

private theorem mulFiniteSpec_nearest_eq_mul_of_finite
    (fmt : FloatFormat) (entropy : Nat) (x y : Model fmt)
    (hx : Model.isFinite x = true) (hy : Model.isFinite y = true) :
    mulFiniteSpec? fmt QuantizationPolicy.nearest entropy x y =
      some (Model.mul x y) := by
  obtain ⟨dx, hdx⟩ := Model.exists_toDyadic?_of_isFinite hx
  obtain ⟨dy, hdy⟩ := Model.exists_toDyadic?_of_isFinite hy
  unfold mulFiniteSpec?
  rw [hdx, hdy]
  change some (Policy.roundDyadic fmt .nearest entropy (mulDyadic dx dy)) =
    some (Model.mul x y)
  apply congrArg some
  rw [Policy.roundDyadic_nearest_eq_execFloat]
  rw [show Model.mul x y = Model.Spec.mul x y by
    exact Model.Proof.mul_eq_spec x y]
  unfold Model.Spec.mul
  rw [hdx, hdy]
  unfold mulDyadic
  by_cases hxzero : dx.significand = 0
  · simpa [hxzero] using
      Model.roundDyadic_significand_zero fmt (Bool.xor dx.negative dy.negative)
        (dx.exponent + dy.exponent)
  · by_cases hyzero : dy.significand = 0
    · simpa [hyzero] using
        Model.roundDyadic_significand_zero fmt (Bool.xor dx.negative dy.negative)
          (dx.exponent + dy.exponent)
    · simp [hxzero, hyzero]

/--
Compiled finite multiplication.

Nearest-even finite multiplication reuses the canonical `Model.mul`, including its native
word and exhaustive tiny-table backends. Every other policy keeps the generic exact dyadic
implementation.
-/
@[inline] def Internal.mulFinite? (fmt : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (x y : Model fmt) : Option (Model fmt) :=
  if _hpolicy : policy = .nearest then
    if Model.isFinite x && Model.isFinite y then
      some (Model.mul x y)
    else
      none
  else
    mulFiniteSpec? fmt policy entropy x y

/-- Form the exact product of two finite values and round it once into their common format. -/
@[inline] def mulFinite? (fmt : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (x y : Model fmt) : Option (Model fmt) :=
  mulFiniteSpec? fmt policy entropy x y

/--
The compiled nearest-even finite path is extensionally equal to generic exact multiplication.

This theorem installs the canonical operation in generated code while proofs continue to unfold
`mulFinite?` to the format-independent policy specification.
-/
@[csimp] theorem mulFinite_eq_internal :
    @mulFinite? = @Internal.mulFinite? := by
  funext fmt policy entropy x y
  unfold mulFinite? Internal.mulFinite?
  split <;> rename_i _hpolicy
  · subst policy
    split <;> rename_i hfinite
    · exact mulFiniteSpec_nearest_eq_mul_of_finite fmt entropy x y
        ((Bool.and_eq_true _ _).mp hfinite).1 ((Bool.and_eq_true _ _).mp hfinite).2
    · cases hspec :
        mulFiniteSpec? fmt QuantizationPolicy.nearest entropy x y with
      | none => rfl
      | some result =>
          exfalso
          apply hfinite
          rw [← mulFiniteSpec_isSome fmt QuantizationPolicy.nearest entropy x y]
          simp [hspec]
  · rfl

/--
Exact finite `x * y + z`, followed by one rounding step.

When the exact value of `x * y + z` is zero, the zero takes the sign `Policy.zeroSumSign` gives the
policy's rounding rule, the sign of the exact product and the sign of `z`
(`fmaFinite?_eq_zero_of_toRat_add_eq_zero`).
-/
def fmaFinite? (fmt : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (x y z : Model fmt) : Option (Model fmt) := do
  let dx ← Model.toDyadic? x
  let dy ← Model.toDyadic? y
  let dz ← Model.toDyadic? z
  pure (Policy.roundDyadic fmt policy entropy
    (Policy.addDyadic policy.rounding (mulDyadic dx dy) dz))

/-- `fmaFinite?` as compiled code runs it, with the sum `Policy.addDyadicForRounding`. -/
@[inline] def Internal.fmaFinite? (fmt : FloatFormat) (policy : QuantizationPolicy)
    (entropy : Nat) (x y z : Model fmt) : Option (Model fmt) := do
  let dx ← Model.toDyadic? x
  let dy ← Model.toDyadic? y
  let dz ← Model.toDyadic? z
  pure (Policy.roundDyadic fmt policy entropy
    (Policy.addDyadicForRounding fmt policy (mulDyadic dx dy) dz))

/-- Compiled policy FMA folds an addend far from the product where the rounding cannot see it. -/
@[csimp] theorem fmaFinite_eq_internal : @fmaFinite? = @Internal.fmaFinite? := by
  funext fmt policy entropy x y z
  simp only [fmaFinite?, Internal.fmaFinite?, Policy.roundDyadic_addDyadicForRounding]

/-- Divide two finite values and round the exact rational quotient once. -/
def divFinite? (fmt : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (x y : Model fmt) : Option (Model fmt) := do
  let dx ← Model.toDyadic? x
  let dy ← Model.toDyadic? y
  if dy.significand == 0 then
    none
  else
    let sign := Bool.xor dx.negative dy.negative
    let exponentDifference := dx.exponent - dy.exponent
    let (numerator, denominator) :=
      match exponentDifference with
      | .ofNat shift => (Nat.shiftLeft dx.significand shift, dy.significand)
      | .negSucc shift => (dx.significand, Nat.shiftLeft dy.significand (shift + 1))
    Policy.roundRat fmt policy entropy sign numerator denominator

/--
Nearest-even rounding of `(num / den) * 2 ^ exponent` does not depend on whether the exponent is
kept apart or moved into the numerator or the denominator.
-/
private theorem roundRatScaled_scaleByPowerOfTwo (fmt : FloatFormat) (sign : Bool)
    (num den : Nat) (exponent : Int) (hden : den ≠ 0) :
    roundRatScaled fmt sign (RationalBinary.scaleByPowerOfTwo num den exponent).1
        (RationalBinary.scaleByPowerOfTwo num den exponent).2 0 =
      roundRatScaled fmt sign num den exponent := by
  have hscaledDen := RationalBinary.scaleByPowerOfTwo_snd_ne_zero num den exponent hden
  have hdenZero : ((RationalBinary.scaleByPowerOfTwo num den exponent).2 == 0) = (den == 0) := by
    simp [hden, hscaledDen]
  by_cases hnum : num = 0
  · subst hnum
    have hzero : (RationalBinary.scaleByPowerOfTwo 0 den exponent).1 = 0 := by
      cases exponent <;> simp [RationalBinary.scaleByPowerOfTwo]
    rw [hzero, roundRatScaled_num_zero fmt sign _ 0 hscaledDen,
      roundRatScaled_num_zero fmt sign den exponent hden]
  have hscaledNum := RationalBinary.scaleByPowerOfTwo_fst_ne_zero num den exponent hnum
  have hnumZero : ((RationalBinary.scaleByPowerOfTwo num den exponent).1 == 0) = (num == 0) := by
    simp [hnum, hscaledNum]
  have hleading := floorLog2_scaleByPowerOfTwo num den exponent hnum hden
  have hcombine (shift : Int) :
      roundQuotientEven
          (RationalBinary.scaleByPowerOfTwo (RationalBinary.scaleByPowerOfTwo num den exponent).1
            (RationalBinary.scaleByPowerOfTwo num den exponent).2 shift).1
          (RationalBinary.scaleByPowerOfTwo (RationalBinary.scaleByPowerOfTwo num den exponent).1
            (RationalBinary.scaleByPowerOfTwo num den exponent).2 shift).2 =
        roundQuotientEven (RationalBinary.scaleByPowerOfTwo num den (exponent + shift)).1
          (RationalBinary.scaleByPowerOfTwo num den (exponent + shift)).2 :=
    roundQuotientEven_scaleByPowerOfTwo_add num den exponent shift hden
  unfold roundRatScaled
  split
  · rename_i hfmt
    unfold ieeeRoundRatScaled
    simp -zeta only [hdenZero, hnumZero, hleading, Int.add_zero, zero_add, hcombine]
    simp only [show exponent + (Int.ofNat fmt.fracWidth - (RationalBinary.floorLog2 num den +
      exponent)) = Int.ofNat fmt.fracWidth - RationalBinary.floorLog2 num den by omega]
  · unfold roundRatScaledGeneral
    simp -zeta only [hdenZero, hnumZero, hleading, Int.add_zero, zero_add, hcombine]
    simp only [show exponent + (Int.ofNat fmt.fracWidth - (RationalBinary.floorLog2 num den +
      exponent)) = Int.ofNat fmt.fracWidth - RationalBinary.floorLog2 num den by omega]

/--
`divFinite?` as compiled code runs it. The quotient of the two significands is rounded with the
exponent difference kept apart, by `Model.roundRatScaled` under the nearest-even policy and by
`Policy.Internal.roundRatScaled` under every other one, so operands far apart in exponent build no
integer as wide as their exponent difference.
-/
@[inline] def Internal.divFinite? (fmt : FloatFormat) (policy : QuantizationPolicy)
    (entropy : Nat) (x y : Model fmt) : Option (Model fmt) := do
  let dx ← Model.toDyadic? x
  let dy ← Model.toDyadic? y
  if dy.significand == 0 then
    none
  else
    let sign := Bool.xor dx.negative dy.negative
    let exponentDifference := dx.exponent - dy.exponent
    if policy == QuantizationPolicy.nearest then
      some (Model.roundRatScaled fmt sign dx.significand dy.significand exponentDifference)
    else
      some (Policy.Internal.roundRatScaled fmt policy entropy sign dx.significand dy.significand
        exponentDifference)

/-- Compiled finite division keeps the exponent difference apart, with the same result. -/
@[csimp] theorem divFinite_eq_internal : @divFinite? = @Internal.divFinite? := by
  funext fmt policy entropy x y
  unfold divFinite? Internal.divFinite?
  cases Model.toDyadic? x with
  | none => rfl
  | some dx =>
      cases Model.toDyadic? y with
      | none => rfl
      | some dy =>
          simp only [Option.bind_eq_bind, Option.bind_some]
          by_cases hzero : dy.significand = 0
          · simp [hzero]
          simp only [beq_iff_eq, hzero, ite_false]
          have hscaledDen := RationalBinary.scaleByPowerOfTwo_snd_ne_zero dx.significand
            dy.significand (dx.exponent - dy.exponent) hzero
          have hnearest := roundRatScaled_scaleByPowerOfTwo fmt (Bool.xor dx.negative dy.negative)
            dx.significand dy.significand (dx.exponent - dy.exponent) hzero
          have hgeneral := Policy.Internal.roundRatScaled_eq fmt policy entropy
            (Bool.xor dx.negative dy.negative) dx.significand dy.significand
            (dx.exponent - dy.exponent) hzero
          generalize dx.exponent - dy.exponent = difference at hscaledDen hnearest hgeneral ⊢
          unfold Policy.roundRat
          cases difference <;> dsimp only <;> simp only [beq_iff_eq] <;>
            split_ifs with hden <;>
            first
              | exact absurd hden hscaledDen
              | exact congrArg some hnearest
              | exact congrArg some hgeneral.symm

/--
Fused multiply-add from one storage format into a potentially wider accumulator format.

For example, `x` and `y` may be FP8 while `acc` is BF16, FP16, FP32, or a custom wider format.
There is no intermediate rounding of the product. A result whose exact value is zero is signed as
in `fmaFinite?`, from the product sign and the accumulator sign
(`mulAddFinite?_eq_zero_of_toRat_add_eq_zero`).
-/
def mulAddFinite? (storage accumulator : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (x y : Model storage) (acc : Model accumulator) : Option (Model accumulator) := do
  let dx ← Model.toDyadic? x
  let dy ← Model.toDyadic? y
  let da ← Model.toDyadic? acc
  pure (Policy.roundDyadic accumulator policy entropy
    (Policy.addDyadic policy.rounding (mulDyadic dx dy) da))

/-- `mulAddFinite?` as compiled code runs it, with the sum `Policy.addDyadicForRounding`. -/
@[inline] def Internal.mulAddFinite? (storage accumulator : FloatFormat)
    (policy : QuantizationPolicy) (entropy : Nat) (x y : Model storage)
    (acc : Model accumulator) : Option (Model accumulator) := do
  let dx ← Model.toDyadic? x
  let dy ← Model.toDyadic? y
  let da ← Model.toDyadic? acc
  pure (Policy.roundDyadic accumulator policy entropy
    (Policy.addDyadicForRounding accumulator policy (mulDyadic dx dy) da))

/-- Compiled mixed-format FMA folds an accumulator far from the product where the rounding cannot
see it. -/
@[csimp] theorem mulAddFinite_eq_internal : @mulAddFinite? = @Internal.mulAddFinite? := by
  funext storage accumulator policy entropy x y acc
  simp only [mulAddFinite?, Internal.mulAddFinite?, Policy.roundDyadic_addDyadicForRounding]

end FloatLib.Floats.Formats.BinaryInterchange.Model
