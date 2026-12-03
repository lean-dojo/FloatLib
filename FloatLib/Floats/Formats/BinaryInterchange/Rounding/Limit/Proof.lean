/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.LimitProof
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Comparison.Proof
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Limit.Runtime

/-!
# What a function of `LimitRounding` returns

`Rule.Denotes rule v` says that the rule `rule` delivers the real `v`: an exact zero for `v = 0`,
a rational equal to `v`, or enclosures that converge to `v`, with the sign they claim. For an
IEEE descriptor, a rule that denotes `v` and every rounding direction:

* `Rule.deliver_eq_roundReal`: a certified result is `v` rounded once, `Model.roundReal`.
* `Rule.exists_deliver_eq_roundReal`: every result is the rounding of a real within half of
  `limitTolerance fmt` of `v`.
* `Rule.deliver_rounding`: a finite result to nearest is within `u |v| + 2 η` of `v`.
  `Rule.deliver_finite_rounding`: in every direction, a rule whose values stay within the largest
  finite magnitude (`Rule.Bounded`) gives a finite result with that bound.

`unary_eq_roundReal`, `unary_roundsTo`, `unary_rounding` and `unary_finite_rounding` are the same
statements for a function at a finite operand. `unary_roundsTo` is the contract `RoundsTo` that
the correctly rounded functions of FloatLib meet, so a certified result can be used wherever one
of theirs can, for instance in `Model.through_roundsTo`.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model.LimitRounding

open FloatLib.Numerics
open ComparisonRounding (Operand)
open AlgebraicRounding (SignOf limitTolerance)

variable {fmt : FloatFormat}

namespace Rule

/-- The rule delivers the real `v`: an exact zero for `v = 0`, a rational equal to `v`, or
enclosures that converge to `v` with the sign they claim. An infinity and the invalid result
deliver no real. -/
def Denotes : Rule → ℝ → Prop
  | .zero _, v => v = 0
  | .infinity _, _ => False
  | .invalid, _ => False
  | .rational value, v => v = value
  | .limit intervals _ sign, v => RationalInterval.Converges intervals v ∧ SignOf sign v

/-- A bound on what the rule delivers: a rational of at most that magnitude, or enclosures with
endpoints of at most that magnitude. A zero is accepted with every `bound`, also a negative one,
so the delivered value is within `bound` in magnitude where `0 ≤ bound`. An infinity and the
invalid result are accepted with none. -/
def Bounded : Rule → ℚ → Prop
  | .zero _, _ => True
  | .infinity _, _ => False
  | .invalid, _ => False
  | .rational value, bound => |value| ≤ bound
  | .limit intervals _ _, bound => ∀ n, -bound ≤ (intervals n).lo ∧ (intervals n).hi ≤ bound

/--
**A certified result is the real rounded once.** For an IEEE descriptor and a rule that delivers
`v`, a result with its certificate is `Model.roundReal` of `v` in the direction `mode`.
-/
theorem deliver_eq_roundReal (hfmt : fmt.isIEEE = true) (mode : IEEERoundingMode) {rule : Rule}
    {v : ℝ} (hrule : rule.Denotes v) (hcertified : (rule.deliver fmt mode).2 = true) :
    (rule.deliver fmt mode).1 = roundReal fmt mode v rule.zeroSign := by
  cases rule with
  | zero negative =>
      rw [show v = 0 from hrule, roundReal_zero]
      rfl
  | infinity negative => exact absurd hrule id
  | invalid => exact absurd hrule id
  | rational value =>
      rw [show v = (value : ℝ) from hrule]
      exact AlgebraicRounding.roundRat_eq_roundReal fmt mode value
  | limit intervals converges sign =>
      exact (AlgebraicRounding.roundReal_eq_of_roundLimit hfmt mode hrule.1 hrule.2 converges _
        hcertified).symm

/--
**Every result is the rounding of a real next to the exact one.** For an IEEE descriptor and a
rule that delivers `v`, the result is `Model.roundReal` of a real within half of
`limitTolerance fmt` of `v`, with or without a certificate.
-/
theorem exists_deliver_eq_roundReal (hfmt : fmt.isIEEE = true) (mode : IEEERoundingMode)
    {rule : Rule} {v : ℝ} (hrule : rule.Denotes v) :
    ∃ m : ℝ, |m - v| ≤ (limitTolerance fmt : ℝ) / 2 ∧
      (rule.deliver fmt mode).1 = roundReal fmt mode m rule.zeroSign := by
  have htolerance : (0 : ℝ) ≤ (limitTolerance fmt : ℝ) / 2 := by
    have h : (0 : ℝ) < (limitTolerance fmt : ℝ) := by
      exact_mod_cast AlgebraicRounding.limitTolerance_pos fmt
    linarith
  cases rule with
  | zero negative =>
      refine ⟨v, by simpa using htolerance, ?_⟩
      rw [show v = 0 from hrule, roundReal_zero]
      rfl
  | infinity negative => exact absurd hrule id
  | invalid => exact absurd hrule id
  | rational value =>
      refine ⟨v, by simpa using htolerance, ?_⟩
      rw [show v = (value : ℝ) from hrule]
      exact AlgebraicRounding.roundRat_eq_roundReal fmt mode value
  | limit intervals converges sign =>
      obtain ⟨m, -, -, hm, hresult⟩ :=
        AlgebraicRounding.exists_roundReal_eq_roundLimit hfmt mode hrule.1 hrule.2 converges
          (fmt.fracWidth + 32)
      exact ⟨m, hm, hresult.symm⟩

/-- The unit roundoff of a direction is nonnegative. -/
private theorem unitRoundoffIn_nonneg (fmt : FloatFormat) (mode : IEEERoundingMode) :
    0 ≤ unitRoundoffIn fmt mode :=
  mul_nonneg (Nat.cast_nonneg _) (unitRoundoffAt_pos fmt).le

/-- The underflow allowance of a direction is nonnegative. -/
private theorem underflowErrorIn_nonneg (fmt : FloatFormat) (mode : IEEERoundingMode) :
    0 ≤ underflowErrorIn fmt mode :=
  mul_nonneg (Nat.cast_nonneg _) (underflowErrorAt_pos fmt).le

/--
**The error of a result, to nearest.** For an IEEE descriptor and a rule that delivers `v`, a
finite result in one of the two directions to nearest is within `u |v| + 2 η` of `v`, with the
unit roundoff `u` and the underflow allowance `η` of the direction, with or without a
certificate.
-/
theorem deliver_rounding (hfmt : fmt.isIEEE = true) {mode : IEEERoundingMode}
    (hmode : mode = .nearest ∨ mode = .nearestAway) {rule : Rule} {v : ℝ}
    (hrule : rule.Denotes v) (hfinite : isFinite (rule.deliver fmt mode).1 = true) :
    MixedError (toReal (rule.deliver fmt mode).1) v (unitRoundoffIn fmt mode)
      (2 * underflowErrorIn fmt mode) := by
  have hu := unitRoundoffIn_nonneg fmt mode
  have hη := underflowErrorIn_nonneg fmt mode
  cases rule with
  | zero negative =>
      rw [show v = 0 from hrule]
      refine ⟨hu, by linarith, ?_⟩
      change |toReal (Model.zero fmt negative) - 0| ≤ _
      rw [toReal_zero]
      simp only [sub_zero, abs_zero, mul_zero, zero_add]
      linarith
  | infinity negative => exact absurd hrule id
  | invalid => exact absurd hrule id
  | rational value =>
      rw [show v = (value : ℝ) from hrule]
      change isFinite (AlgebraicRounding.roundRat fmt mode value) = true at hfinite
      change MixedError (toReal (AlgebraicRounding.roundRat fmt mode value)) _ _ _
      rw [AlgebraicRounding.roundRat_eq_roundReal] at hfinite ⊢
      have hencoding : fmt.encoding ≠ .finite := by
        simp [FloatFormat.encoding_eq_ieee_of_isIEEE fmt hfmt]
      rw [toReal_roundReal_of_isFinite hencoding hmode hfinite]
      exact ⟨hu, by linarith, (abs_roundAt_sub_le_mode fmt _ mode).trans (by linarith)⟩
  | limit intervals converges sign =>
      exact AlgebraicRounding.roundLimit_rounding hfmt hmode hrule.1 hrule.2 converges _ hfinite

/--
**A result within the range.** For an IEEE descriptor, a rule that delivers `v` and whose values
lie within a bound of at most the largest finite magnitude, and every direction: the result is
finite and within `u |v| + 2 η` of `v`.
-/
theorem deliver_finite_rounding (hfmt : fmt.isIEEE = true) (mode : IEEERoundingMode)
    {rule : Rule} {v : ℝ} (hrule : rule.Denotes v) {bound : ℚ} (hbounded : rule.Bounded bound)
    (hbound : (bound : ℝ) ≤ toReal (posMaxFinite fmt)) :
    isFinite (rule.deliver fmt mode).1 = true ∧
      MixedError (toReal (rule.deliver fmt mode).1) v (unitRoundoffIn fmt mode)
        (2 * underflowErrorIn fmt mode) := by
  have hu := unitRoundoffIn_nonneg fmt mode
  have hη := underflowErrorIn_nonneg fmt mode
  cases rule with
  | zero negative =>
      rw [show v = 0 from hrule]
      refine ⟨isFinite_eq_true_of_isZero_eq_true _ (isZero_zero fmt negative), hu,
        by linarith, ?_⟩
      change |toReal (Model.zero fmt negative) - 0| ≤ _
      rw [toReal_zero]
      simp only [sub_zero, abs_zero, mul_zero, zero_add]
      linarith
  | infinity negative => exact absurd hrule id
  | invalid => exact absurd hrule id
  | rational value =>
      rw [show v = (value : ℝ) from hrule]
      have hrange : |(value : ℝ)| ≤ toReal (posMaxFinite fmt) := by
        have h : ((|value| : ℚ) : ℝ) ≤ (bound : ℝ) := by exact_mod_cast hbounded
        rw [Rat.cast_abs] at h
        exact h.trans hbound
      obtain ⟨hfinite, hvalue⟩ := roundReal_finite_roundAt (fmt := fmt) mode hrange
      change isFinite (AlgebraicRounding.roundRat fmt mode value) = true ∧
        MixedError (toReal (AlgebraicRounding.roundRat fmt mode value)) _ _ _
      rw [AlgebraicRounding.roundRat_eq_roundReal]
      refine ⟨hfinite, ?_⟩
      rw [hvalue]
      exact ⟨hu, by linarith, (abs_roundAt_sub_le_mode fmt _ mode).trans (by linarith)⟩
  | limit intervals converges sign =>
      refine AlgebraicRounding.roundLimit_finite_rounding hfmt mode hrule.1 hrule.2 converges _
        fun n => ?_
      have hlo : ((-bound : ℚ) : ℝ) ≤ (intervals n).lo := by exact_mod_cast (hbounded n).1
      have hhi : ((intervals n).hi : ℝ) ≤ (bound : ℝ) := by exact_mod_cast (hbounded n).2
      push_cast at hlo
      exact ⟨by linarith, hhi.trans hbound⟩

/--
**A result for a value within the range.** For an IEEE descriptor, a rule that delivers a real
`v` whose magnitude is at least half of `limitTolerance fmt` below the largest finite number,
and every direction: the result is finite and within `u |v| + 2 η` of `v`.
-/
theorem deliver_finite_rounding_of_abs_le (hfmt : fmt.isIEEE = true) (mode : IEEERoundingMode)
    {rule : Rule} {v : ℝ} (hrule : rule.Denotes v)
    (hrange : |v| + (limitTolerance fmt : ℝ) / 2 ≤ toReal (posMaxFinite fmt)) :
    isFinite (rule.deliver fmt mode).1 = true ∧
      MixedError (toReal (rule.deliver fmt mode).1) v (unitRoundoffIn fmt mode)
        (2 * underflowErrorIn fmt mode) := by
  have hu := unitRoundoffIn_nonneg fmt mode
  have hη := underflowErrorIn_nonneg fmt mode
  have htolerance : (0 : ℝ) ≤ (limitTolerance fmt : ℝ) / 2 := by
    have h : (0 : ℝ) < (limitTolerance fmt : ℝ) := by
      exact_mod_cast AlgebraicRounding.limitTolerance_pos fmt
    linarith
  cases rule with
  | zero negative =>
      rw [show v = 0 from hrule]
      refine ⟨isFinite_eq_true_of_isZero_eq_true _ (isZero_zero fmt negative), hu,
        by linarith, ?_⟩
      change |toReal (Model.zero fmt negative) - 0| ≤ _
      rw [toReal_zero]
      simp only [sub_zero, abs_zero, mul_zero, zero_add]
      linarith
  | infinity negative => exact absurd hrule id
  | invalid => exact absurd hrule id
  | rational value =>
      have hvalue : v = (value : ℝ) := hrule
      obtain ⟨hfinite, hround⟩ := roundReal_finite_roundAt (fmt := fmt) mode
        (x := (value : ℝ)) (by rw [← hvalue]; linarith)
      change isFinite (AlgebraicRounding.roundRat fmt mode value) = true ∧
        MixedError (toReal (AlgebraicRounding.roundRat fmt mode value)) _ _ _
      rw [AlgebraicRounding.roundRat_eq_roundReal, hvalue]
      refine ⟨hfinite, ?_⟩
      rw [hround]
      exact ⟨hu, by linarith, (abs_roundAt_sub_le_mode fmt _ mode).trans (by linarith)⟩
  | limit intervals converges sign =>
      exact AlgebraicRounding.roundLimit_finite_rounding_of_abs_le hfmt mode hrule.1 hrule.2
        converges _ hrange

end Rule

/-- At a finite operand a function is what the rule of that operand delivers. -/
theorem unary_of_toRat? (rule : Operand → Rule) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (mode : IEEERoundingMode) :
    unary rule x mode = (rule (.finite (signBit x) q)).deliver fmt mode := by
  simp [unary, ComparisonRounding.Operand.of?_of_toRat? hq]

/--
**A certified result of a function is its real result rounded once.** For an IEEE descriptor, a
finite operand with the exact value `q` whose rule delivers `v`, and every direction.
-/
theorem unary_eq_roundReal (hfmt : fmt.isIEEE = true) {rule : Operand → Rule} {x : Model fmt}
    {q : ℚ} (hq : toRat? x = some q) {v : ℝ} (hrule : (rule (.finite (signBit x) q)).Denotes v)
    (mode : IEEERoundingMode) (hcertified : (unary rule x mode).2 = true) :
    (unary rule x mode).1 = roundReal fmt mode v (rule (.finite (signBit x) q)).zeroSign := by
  rw [unary_of_toRat? rule hq] at hcertified ⊢
  exact Rule.deliver_eq_roundReal hfmt mode hrule hcertified

/-- A certified result of a function at a finite operand meets the contract `RoundsTo` of one
rounding of its real result `v`, with the sign of `v`, where `v` is not zero or the rule delivers
a positive zero for an exact zero. -/
theorem unary_roundsTo (hfmt : fmt.isIEEE = true) {rule : Operand → Rule} {x : Model fmt}
    {q : ℚ} (hq : toRat? x = some q) {v : ℝ} (hrule : (rule (.finite (signBit x) q)).Denotes v)
    (hv : v ≠ 0 ∨ (rule (.finite (signBit x) q)).zeroSign = false) (mode : IEEERoundingMode)
    (hcertified : (unary rule x mode).2 = true) :
    RoundsTo fmt mode v (decide (v < 0)) (unary rule x mode).1 := by
  rw [unary_eq_roundReal hfmt hq hrule mode hcertified]
  rcases hv with hv | hzero
  · exact roundReal_roundsTo mode hv _
  · rw [hzero]
    exact roundReal_roundsTo_positiveZero mode v

/-- A finite result of a function at a finite operand, to nearest, is within `u |v| + 2 η` of
its real result `v`, with or without a certificate. -/
theorem unary_rounding (hfmt : fmt.isIEEE = true) {mode : IEEERoundingMode}
    (hmode : mode = .nearest ∨ mode = .nearestAway) {rule : Operand → Rule} {x : Model fmt}
    {q : ℚ} (hq : toRat? x = some q) {v : ℝ} (hrule : (rule (.finite (signBit x) q)).Denotes v)
    (hfinite : isFinite (unary rule x mode).1 = true) :
    MixedError (toReal (unary rule x mode).1) v (unitRoundoffIn fmt mode)
      (2 * underflowErrorIn fmt mode) := by
  rw [unary_of_toRat? rule hq] at hfinite ⊢
  exact Rule.deliver_rounding hfmt hmode hrule hfinite

/-- In every direction, a function at a finite operand whose rule stays within the largest finite
magnitude returns a finite result within `u |v| + 2 η` of its real result `v`. -/
theorem unary_finite_rounding (hfmt : fmt.isIEEE = true) (mode : IEEERoundingMode)
    {rule : Operand → Rule} {x : Model fmt} {q : ℚ} (hq : toRat? x = some q) {v : ℝ}
    (hrule : (rule (.finite (signBit x) q)).Denotes v) {bound : ℚ}
    (hbounded : (rule (.finite (signBit x) q)).Bounded bound)
    (hbound : (bound : ℝ) ≤ toReal (posMaxFinite fmt)) :
    isFinite (unary rule x mode).1 = true ∧
      MixedError (toReal (unary rule x mode).1) v (unitRoundoffIn fmt mode)
        (2 * underflowErrorIn fmt mode) := by
  rw [unary_of_toRat? rule hq]
  exact Rule.deliver_finite_rounding hfmt mode hrule hbounded hbound

/-- In every direction, a function at a finite operand whose real result `v` is at least half of
`limitTolerance fmt` below the largest finite number in magnitude returns a finite result
within `u |v| + 2 η` of `v`. -/
theorem unary_finite_rounding_of_abs_le (hfmt : fmt.isIEEE = true) (mode : IEEERoundingMode)
    {rule : Operand → Rule} {x : Model fmt} {q : ℚ} (hq : toRat? x = some q) {v : ℝ}
    (hrule : (rule (.finite (signBit x) q)).Denotes v)
    (hrange : |v| + (limitTolerance fmt : ℝ) / 2 ≤ toReal (posMaxFinite fmt)) :
    isFinite (unary rule x mode).1 = true ∧
      MixedError (toReal (unary rule x mode).1) v (unitRoundoffIn fmt mode)
        (2 * underflowErrorIn fmt mode) := by
  rw [unary_of_toRat? rule hq]
  exact Rule.deliver_finite_rounding_of_abs_le hfmt mode hrule hrange

/-! ## A function of two operands

The statements of `unary` for a function of two operands: at finite operands it is what its rule
delivers, so every statement about `Rule.deliver` holds for it.
-/

/-- At finite operands a function of two operands is what its rule delivers. -/
theorem binary_of_toRat? (rule : Operand → Operand → Rule) {x y : Model fmt} {p q : ℚ}
    (hp : toRat? x = some p) (hq : toRat? y = some q) (mode : IEEERoundingMode) :
    binary rule x y mode =
      (rule (.finite (signBit x) p) (.finite (signBit y) q)).deliver fmt mode := by
  simp [binary, ComparisonRounding.Operand.of?_of_toRat? hp,
    ComparisonRounding.Operand.of?_of_toRat? hq]

/-- A certified result of a function of two operands is its real result rounded once, for an
IEEE descriptor, finite operands whose rule delivers `v`, and every direction. -/
theorem binary_eq_roundReal (hfmt : fmt.isIEEE = true) {rule : Operand → Operand → Rule}
    {x y : Model fmt} {p q : ℚ} (hp : toRat? x = some p) (hq : toRat? y = some q) {v : ℝ}
    (hrule : (rule (.finite (signBit x) p) (.finite (signBit y) q)).Denotes v)
    (mode : IEEERoundingMode) (hcertified : (binary rule x y mode).2 = true) :
    (binary rule x y mode).1 =
      roundReal fmt mode v (rule (.finite (signBit x) p) (.finite (signBit y) q)).zeroSign := by
  rw [binary_of_toRat? rule hp hq] at hcertified ⊢
  exact Rule.deliver_eq_roundReal hfmt mode hrule hcertified

/-- A certified result of a function of two operands meets the contract `RoundsTo` of one
rounding of its real result `v`, where `v` is not zero or the rule delivers a positive zero for
an exact zero. -/
theorem binary_roundsTo (hfmt : fmt.isIEEE = true) {rule : Operand → Operand → Rule}
    {x y : Model fmt} {p q : ℚ} (hp : toRat? x = some p) (hq : toRat? y = some q) {v : ℝ}
    (hrule : (rule (.finite (signBit x) p) (.finite (signBit y) q)).Denotes v)
    (hv : v ≠ 0 ∨ (rule (.finite (signBit x) p) (.finite (signBit y) q)).zeroSign = false)
    (mode : IEEERoundingMode) (hcertified : (binary rule x y mode).2 = true) :
    RoundsTo fmt mode v (decide (v < 0)) (binary rule x y mode).1 := by
  rw [binary_eq_roundReal hfmt hp hq hrule mode hcertified]
  rcases hv with hv | hzero
  · exact roundReal_roundsTo mode hv _
  · rw [hzero]
    exact roundReal_roundsTo_positiveZero mode v

/-- Finite arguments have rational values, and a function of two operands at them is what its
rule delivers at those values. -/
theorem exists_binary_eq_deliver (rule : Operand → Operand → Rule) {x y : Model fmt}
    (hx : isFinite x = true) (hy : isFinite y = true) (mode : IEEERoundingMode) :
    ∃ p q : ℚ, toRat? x = some p ∧ toRat? y = some q ∧ toReal x = (p : ℝ) ∧
      toReal y = (q : ℝ) ∧ binary rule x y mode =
        (rule (.finite (signBit x) p) (.finite (signBit y) q)).deliver fmt mode := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
    (by rw [Algebraic.toRat?_isSome_eq_isFinite, hx] : (toRat? x).isSome)
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
    (by rw [Algebraic.toRat?_isSome_eq_isFinite, hy] : (toRat? y).isSome)
  exact ⟨p, q, hp, hq, Algebraic.toReal_of_toRat?_eq_some hp,
    Algebraic.toReal_of_toRat?_eq_some hq, binary_of_toRat? rule hp hq mode⟩

/-- In every direction, a function of two operands that computes `F` at finite arguments, with
rules that stay within the largest finite magnitude, returns a finite result within
`u |F x y| + 2 η` of `F x y`. -/
theorem binary_toReal_finite_rounding (hfmt : fmt.isIEEE = true) (mode : IEEERoundingMode)
    {rule : Operand → Operand → Rule} {F : ℝ → ℝ → ℝ} {x y : Model fmt}
    (hx : isFinite x = true) (hy : isFinite y = true) {bound : ℚ}
    (hrule : ∀ p q : ℚ, toRat? x = some p → toRat? y = some q →
      (rule (.finite (signBit x) p) (.finite (signBit y) q)).Denotes (F p q) ∧
        (rule (.finite (signBit x) p) (.finite (signBit y) q)).Bounded bound)
    (hbound : (bound : ℝ) ≤ toReal (posMaxFinite fmt)) :
    isFinite (binary rule x y mode).1 = true ∧
      MixedError (toReal (binary rule x y mode).1) (F (toReal x) (toReal y))
        (unitRoundoffIn fmt mode) (2 * underflowErrorIn fmt mode) := by
  obtain ⟨p, q, hp, hq, hxreal, hyreal, h⟩ := exists_binary_eq_deliver rule hx hy mode
  rw [hxreal, hyreal, h]
  exact Rule.deliver_finite_rounding hfmt mode (hrule p q hp hq).1 (hrule p q hp hq).2 hbound

/-- In every direction, a function of two operands that computes `F` at finite arguments returns
a finite result within `u |F x y| + 2 η` of `F x y` where `F x y` is at least half of
`limitTolerance fmt` below the largest finite number in magnitude. -/
theorem binary_toReal_finite_rounding_of_abs_le (hfmt : fmt.isIEEE = true)
    (mode : IEEERoundingMode) {rule : Operand → Operand → Rule} {F : ℝ → ℝ → ℝ}
    {x y : Model fmt} (hx : isFinite x = true) (hy : isFinite y = true)
    (hrule : ∀ p q : ℚ, toRat? x = some p → toRat? y = some q →
      (rule (.finite (signBit x) p) (.finite (signBit y) q)).Denotes (F p q))
    (hrange : |F (toReal x) (toReal y)| + (limitTolerance fmt : ℝ) / 2 ≤
      toReal (posMaxFinite fmt)) :
    isFinite (binary rule x y mode).1 = true ∧
      MixedError (toReal (binary rule x y mode).1) (F (toReal x) (toReal y))
        (unitRoundoffIn fmt mode) (2 * underflowErrorIn fmt mode) := by
  obtain ⟨p, q, hp, hq, hxreal, hyreal, h⟩ := exists_binary_eq_deliver rule hx hy mode
  rw [hxreal, hyreal] at hrange ⊢
  rw [h]
  exact Rule.deliver_finite_rounding_of_abs_le hfmt mode (hrule p q hp hq) hrange

/-- A finite result to nearest even of a function of two operands that computes `F` at finite
arguments is within `u |F x y| + 2 η` of `F x y`, with or without a certificate. -/
theorem binary_toReal_rounding (hfmt : fmt.isIEEE = true) {rule : Operand → Operand → Rule}
    {F : ℝ → ℝ → ℝ} {x y : Model fmt} (hx : isFinite x = true) (hy : isFinite y = true)
    (hrule : ∀ p q : ℚ, toRat? x = some p → toRat? y = some q →
      (rule (.finite (signBit x) p) (.finite (signBit y) q)).Denotes (F p q))
    (hout : isFinite (binary rule x y).1 = true) :
    MixedError (toReal (binary rule x y).1) (F (toReal x) (toReal y)) (unitRoundoffAt fmt)
      (2 * underflowErrorAt fmt) := by
  obtain ⟨p, q, hp, hq, hxreal, hyreal, h⟩ := exists_binary_eq_deliver rule hx hy .nearest
  rw [h] at hout
  rw [hxreal, hyreal, h]
  simpa using Rule.deliver_rounding hfmt (Or.inl rfl) (hrule p q hp hq) hout

/-! ## A function of three operands

The statements of `binary` for a function of three operands.
-/

/-- At finite operands a function of three operands is what its rule delivers. -/
theorem ternary_of_toRat? (rule : Operand → Operand → Operand → Rule) {x y z : Model fmt}
    {p q r : ℚ} (hp : toRat? x = some p) (hq : toRat? y = some q) (hr : toRat? z = some r)
    (mode : IEEERoundingMode) :
    ternary rule x y z mode = (rule (.finite (signBit x) p) (.finite (signBit y) q)
      (.finite (signBit z) r)).deliver fmt mode := by
  simp [ternary, ComparisonRounding.Operand.of?_of_toRat? hp,
    ComparisonRounding.Operand.of?_of_toRat? hq, ComparisonRounding.Operand.of?_of_toRat? hr]

/-- A certified result of a function of three operands is its real result rounded once, for an
IEEE descriptor, finite operands whose rule delivers `v`, and every direction. -/
theorem ternary_eq_roundReal (hfmt : fmt.isIEEE = true)
    {rule : Operand → Operand → Operand → Rule} {x y z : Model fmt} {p q r : ℚ}
    (hp : toRat? x = some p) (hq : toRat? y = some q) (hr : toRat? z = some r) {v : ℝ}
    (hrule : (rule (.finite (signBit x) p) (.finite (signBit y) q)
      (.finite (signBit z) r)).Denotes v)
    (mode : IEEERoundingMode) (hcertified : (ternary rule x y z mode).2 = true) :
    (ternary rule x y z mode).1 = roundReal fmt mode v
      (rule (.finite (signBit x) p) (.finite (signBit y) q) (.finite (signBit z) r)).zeroSign := by
  rw [ternary_of_toRat? rule hp hq hr] at hcertified ⊢
  exact Rule.deliver_eq_roundReal hfmt mode hrule hcertified

/-- A certified result of a function of three operands meets the contract `RoundsTo` of one
rounding of its real result `v`, where `v` is not zero or the rule delivers a positive zero for
an exact zero. -/
theorem ternary_roundsTo (hfmt : fmt.isIEEE = true) {rule : Operand → Operand → Operand → Rule}
    {x y z : Model fmt} {p q r : ℚ} (hp : toRat? x = some p) (hq : toRat? y = some q)
    (hr : toRat? z = some r) {v : ℝ}
    (hrule : (rule (.finite (signBit x) p) (.finite (signBit y) q)
      (.finite (signBit z) r)).Denotes v)
    (hv : v ≠ 0 ∨ (rule (.finite (signBit x) p) (.finite (signBit y) q)
      (.finite (signBit z) r)).zeroSign = false)
    (mode : IEEERoundingMode) (hcertified : (ternary rule x y z mode).2 = true) :
    RoundsTo fmt mode v (decide (v < 0)) (ternary rule x y z mode).1 := by
  rw [ternary_eq_roundReal hfmt hp hq hr hrule mode hcertified]
  rcases hv with hv | hzero
  · exact roundReal_roundsTo mode hv _
  · rw [hzero]
    exact roundReal_roundsTo_positiveZero mode v

/-- Finite arguments have rational values, and a function of three operands at them is what
its rule delivers at those values. -/
theorem exists_ternary_eq_deliver (rule : Operand → Operand → Operand → Rule) {x y z : Model fmt}
    (hx : isFinite x = true) (hy : isFinite y = true) (hz : isFinite z = true)
    (mode : IEEERoundingMode) :
    ∃ p q r : ℚ, toRat? x = some p ∧ toRat? y = some q ∧ toRat? z = some r ∧
      toReal x = (p : ℝ) ∧ toReal y = (q : ℝ) ∧ toReal z = (r : ℝ) ∧
      ternary rule x y z mode = (rule (.finite (signBit x) p) (.finite (signBit y) q)
        (.finite (signBit z) r)).deliver fmt mode := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
    (by rw [Algebraic.toRat?_isSome_eq_isFinite, hx] : (toRat? x).isSome)
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
    (by rw [Algebraic.toRat?_isSome_eq_isFinite, hy] : (toRat? y).isSome)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
    (by rw [Algebraic.toRat?_isSome_eq_isFinite, hz] : (toRat? z).isSome)
  exact ⟨p, q, r, hp, hq, hr, Algebraic.toReal_of_toRat?_eq_some hp,
    Algebraic.toReal_of_toRat?_eq_some hq, Algebraic.toReal_of_toRat?_eq_some hr,
    ternary_of_toRat? rule hp hq hr mode⟩

/-- In every direction, a function of three operands that computes `F` at finite arguments,
with rules that stay within the largest finite magnitude, returns a finite result within
`u |F x y z| + 2 η` of `F x y z`. -/
theorem ternary_toReal_finite_rounding (hfmt : fmt.isIEEE = true) (mode : IEEERoundingMode)
    {rule : Operand → Operand → Operand → Rule} {F : ℝ → ℝ → ℝ → ℝ} {x y z : Model fmt}
    (hx : isFinite x = true) (hy : isFinite y = true) (hz : isFinite z = true) {bound : ℚ}
    (hrule : ∀ p q r : ℚ, toRat? x = some p → toRat? y = some q → toRat? z = some r →
      (rule (.finite (signBit x) p) (.finite (signBit y) q) (.finite (signBit z) r)).Denotes
          (F p q r) ∧
        (rule (.finite (signBit x) p) (.finite (signBit y) q) (.finite (signBit z) r)).Bounded
          bound)
    (hbound : (bound : ℝ) ≤ toReal (posMaxFinite fmt)) :
    isFinite (ternary rule x y z mode).1 = true ∧
      MixedError (toReal (ternary rule x y z mode).1) (F (toReal x) (toReal y) (toReal z))
        (unitRoundoffIn fmt mode) (2 * underflowErrorIn fmt mode) := by
  obtain ⟨p, q, r, hp, hq, hr, hxreal, hyreal, hzreal, h⟩ :=
    exists_ternary_eq_deliver rule hx hy hz mode
  rw [hxreal, hyreal, hzreal, h]
  exact Rule.deliver_finite_rounding hfmt mode (hrule p q r hp hq hr).1 (hrule p q r hp hq hr).2
    hbound

/-! ## A function of a real argument

The same statements for a real function `F` whose rule at every finite operand with the exact
value `q` delivers `F q`, in terms of the real value of the argument. These are the forms that
the rules of `roundoff` take, so a function states each of its rules in one line.
-/

/-- A finite result to nearest even of a function that computes `F` at a finite argument is
within `u |F x| + 2 η` of `F x`, with or without a certificate. -/
theorem unary_toReal_rounding (hfmt : fmt.isIEEE = true) {rule : Operand → Rule} {F : ℝ → ℝ}
    {x : Model fmt} (hx : isFinite x = true)
    (hrule : ∀ q : ℚ, toRat? x = some q → (rule (.finite (signBit x) q)).Denotes (F q))
    (hout : isFinite (unary rule x).1 = true) :
    MixedError (toReal (unary rule x).1) (F (toReal x)) (unitRoundoffAt fmt)
      (2 * underflowErrorAt fmt) := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
    (by rw [Algebraic.toRat?_isSome_eq_isFinite, hx] : (toRat? x).isSome)
  rw [Algebraic.toReal_of_toRat?_eq_some hq]
  simpa using unary_rounding hfmt (Or.inl rfl) hq (hrule q hq) hout

/-- In every direction, a function that computes `F` at a finite argument returns a finite
result within `u |F x| + 2 η` of `F x` where `F x` is at least half of `limitTolerance fmt`
below the largest finite number in magnitude. -/
theorem unary_toReal_finite_rounding (hfmt : fmt.isIEEE = true) (mode : IEEERoundingMode)
    {rule : Operand → Rule} {F : ℝ → ℝ} {x : Model fmt} (hx : isFinite x = true)
    (hrule : ∀ q : ℚ, toRat? x = some q → (rule (.finite (signBit x) q)).Denotes (F q))
    (hrange : |F (toReal x)| + (limitTolerance fmt : ℝ) / 2 ≤ toReal (posMaxFinite fmt)) :
    isFinite (unary rule x mode).1 = true ∧
      MixedError (toReal (unary rule x mode).1) (F (toReal x)) (unitRoundoffIn fmt mode)
        (2 * underflowErrorIn fmt mode) := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
    (by rw [Algebraic.toRat?_isSome_eq_isFinite, hx] : (toRat? x).isSome)
  rw [Algebraic.toReal_of_toRat?_eq_some hq] at hrange ⊢
  exact unary_finite_rounding_of_abs_le hfmt mode hq (hrule q hq) hrange

/-- A function that computes `F` at a finite argument returns a finite result to nearest even
when an enclosure of `F x` stays one below the largest finite number. -/
theorem isFinite_unary_of_mixedError (hfmt : fmt.isIEEE = true) {rule : Operand → Rule}
    {F : ℝ → ℝ} {x : Model fmt} (hx : isFinite x = true)
    (hrule : ∀ q : ℚ, toRat? x = some q → (rule (.finite (signBit x) q)).Denotes (F q))
    {x₀ r a : ℝ} (bound : MixedError (F (toReal x)) x₀ r a)
    (range : (1 + r) * |x₀| + a + 1 ≤ toReal (posMaxFinite fmt)) :
    isFinite (unary rule x).1 = true := by
  have htolerance := AlgebraicRounding.limitTolerance_le_one fmt
  exact (unary_toReal_finite_rounding hfmt .nearest hx hrule
    (by linarith [bound.abs_le])).1

end FloatLib.Floats.Formats.BinaryInterchange.Model.LimitRounding
