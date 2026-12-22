/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Tactic.Roundoff.Extension -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Limit.Proof
public import FloatLib.Numerics.Enclosure.Special.Erf
public import FloatLib.Numerics.ErrorBound.Algebra
public import FloatLib.Numerics.MixedError.Basic
public import FloatLib.Tactic.Roundoff.Extension

/-!
# The error function and its complement

`Model.erf x mode` and `Model.erfc x mode` are the error function `Numerics.erf` and
`Numerics.erfc x = 1 - erf x` for every binary `FloatFormat` and every rounding direction. They
are functions of `LimitRounding`: the real result is known by the convergent enclosures
`Enclosure.erf`, and it is rounded once when an enclosure decides the rounding.

For an IEEE descriptor and a finite argument (for `erf_eq_roundReal` and `erf_roundsTo` other than
a zero, whose sign the result keeps):

* `erf_eq_roundReal`, `erfc_eq_roundReal`: a certified result (`erfCertified`, `erfcCertified`)
  is the real result rounded once in the direction `mode`. `erf_roundsTo` and `erfc_roundsTo`
  state it as the contract `RoundsTo` of FloatLib's correctly rounded functions.
* `erf_finite_rounding`: every result of `erf`, certified or not, is finite and within
  `u |erf x| + 2 η` of `erf x`, in every direction. `erfc_finite_rounding` is the same for `erfc`
  in a format whose largest finite number is at least two.
* `erf_rounding`, `abs_toReal_erf_sub_le`, `isFinite_erf` and the same three for `erfc`: those
  bounds to nearest even, as rules that `roundoff` reads in its mixed and its absolute analysis.
  `erf_error`, `erfc_error`, `MixedError.erf` and `MixedError.erfc` propagate the error of a
  computed argument: both functions are Lipschitz with the constant `2 / √π`.

Whether a result is certified is decided by evaluation. Some finite arguments have no
certificate: in binary32, `erf 100` rounded downward is one of them. The bound holds there too.

Special values (C23 F.10.8.1 and F.10.8.2): `erf (±0) = ±0`, `erf (±∞) = ±1`, `erfc (0) = 1`,
`erfc (+∞) = +0`, `erfc (-∞)` is `2` rounded in the direction `mode`, which is `2` in every
format that represents it, and a NaN gives that NaN quieted.

Next to `±1` an enclosure of `erf x` can keep an end at `±1`, and then it does not decide a
rounding toward zero. A certificate is not promised there, nor needed for the bound.
-/

@[expose] public section

namespace FloatLib.Numerics

/-- The error function does not amplify the error of its argument by more than `2 / √π`. -/
@[roundoff_rule] theorem erf_error {a x result inputError localError : ℝ}
    (hinput : |a - x| ≤ inputError) (hlocal : |result - erf a| ≤ localError) :
    |result - erf x| ≤ 2 / √Real.pi * inputError + localError :=
  compose_error hlocal ((abs_erf_sub_erf_le a x).trans
    (mul_le_mul_of_nonneg_left hinput (by positivity)))

/-- The complementary error function does not amplify the error of its argument by more than
`2 / √π`. -/
@[roundoff_rule] theorem erfc_error {a x result inputError localError : ℝ}
    (hinput : |a - x| ≤ inputError) (hlocal : |result - erfc a| ≤ localError) :
    |result - erfc x| ≤ 2 / √Real.pi * inputError + localError := by
  refine compose_error hlocal ?_
  have h := abs_erf_sub_erf_le x a
  rw [abs_sub_comm x a] at h
  calc |erfc a - erfc x| = |erf x - erf a| := by simp only [erfc]; ring_nf
    _ ≤ 2 / √Real.pi * |a - x| := h
    _ ≤ 2 / √Real.pi * inputError := mul_le_mul_of_nonneg_left hinput (by positivity)

/-- The error function turns a mixed error of its argument into the absolute error
`2 / √π (r |x₀| + a)`. -/
@[roundoff_rule] theorem MixedError.erf {x x₀ r a : ℝ} (h : MixedError x x₀ r a) :
    MixedError (Numerics.erf x) (Numerics.erf x₀) 0 (2 / √Real.pi * (r * |x₀| + a)) :=
  MixedError.of_abs_sub_le ((abs_erf_sub_erf_le x x₀).trans
    (mul_le_mul_of_nonneg_left h.bound (by positivity)))

/-- The complementary error function turns a mixed error of its argument into the absolute error
`2 / √π (r |x₀| + a)`. -/
@[roundoff_rule] theorem MixedError.erfc {x x₀ r a : ℝ} (h : MixedError x x₀ r a) :
    MixedError (Numerics.erfc x) (Numerics.erfc x₀) 0 (2 / √Real.pi * (r * |x₀| + a)) := by
  refine MixedError.of_abs_sub_le ?_
  have hbound := abs_erf_sub_erf_le x₀ x
  rw [abs_sub_comm x₀ x] at hbound
  calc |Numerics.erfc x - Numerics.erfc x₀| = |Numerics.erf x₀ - Numerics.erf x| := by
        simp only [Numerics.erfc]; ring_nf
    _ ≤ 2 / √Real.pi * |x - x₀| := hbound
    _ ≤ 2 / √Real.pi * (r * |x₀| + a) := mul_le_mul_of_nonneg_left h.bound (by positivity)

end FloatLib.Numerics

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics
open ComparisonRounding (Operand)
open LimitRounding (Rule unary)

variable {fmt : FloatFormat}

/-! ## The error function -/

/--
The rules of the error function (C23 F.10.8.1): `erf (±0) = ±0`, `erf (±∞) = ±1`, and at every other
finite operand the enclosures `Enclosure.erf` of `erf x`. From enclosures the result is the real
result rounded once where it is certified, and within the bound of a limit rounding otherwise.
-/
def erfRule : Operand → Rule
  | .finite negative value =>
      if value = 0 then .zero negative
      else .limit (Enclosure.erf value) ⟨_, Enclosure.converges_erf value⟩
        (some (decide (value < 0)))
  | .infinite negative => .rational (if negative then -1 else 1)

/--
The error function with its certificate: the value and a flag. For an IEEE descriptor and a finite
argument, a true flag makes the value `erf x` rounded once (`erf_eq_roundReal`). The rules of the
special values return `true` too.
-/
def erfChecked (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt × Bool :=
  unary erfRule x mode

/--
The error function `erf x`, rounded in the direction `mode`.

For an IEEE descriptor and a finite argument, a certified result is `erf x` rounded once
(`erf_eq_roundReal`), and every result is finite and within `u |erf x| + 2 η` of it
(`erf_finite_rounding`). `erf (±0) = ±0`, `erf (±∞) = ±1`, and a NaN gives that NaN quieted.
-/
def erf (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt :=
  (erfChecked x mode).1

/--
The flag of `erfChecked`: for an IEEE descriptor and a finite argument, `true` makes `erf x mode`
`erf x` rounded once.
-/
def erfCertified (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Bool :=
  (erfChecked x mode).2

/-- At every finite operand the rule of the error function delivers `erf` of its value. -/
theorem erfRule_denotes (negative : Bool) (q : ℚ) :
    (erfRule (.finite negative q)).Denotes (Numerics.erf q) := by
  simp only [erfRule]
  split_ifs with hq
  · change Numerics.erf (q : ℝ) = 0
    rw [hq, Rat.cast_zero, Numerics.erf_zero]
  · refine ⟨Enclosure.converges_erf q, ?_⟩
    rcases lt_or_gt_of_ne hq with hneg | hpos
    · have hreal : (q : ℝ) < 0 := by exact_mod_cast hneg
      rw [decide_eq_true hneg]
      exact AlgebraicRounding.signOf_of_neg (Numerics.erf_neg_iff.mpr hreal)
    · have hreal : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hpos
      rw [decide_eq_false (not_lt.mpr hpos.le)]
      exact AlgebraicRounding.signOf_of_pos (Numerics.erf_pos hreal)

/-- The rule of the error function at a finite operand stays within one in magnitude. -/
theorem erfRule_bounded (negative : Bool) (q : ℚ) : (erfRule (.finite negative q)).Bounded 1 := by
  simp only [erfRule]
  split_ifs
  · trivial
  · exact fun n => Enclosure.erf_bounds q n

/--
**A certified `erf` is correctly rounded.** For an IEEE descriptor and a finite argument with
the exact value `q`, a certified result is `erf q` rounded once in the direction `mode`, with the
sign of the argument on a zero.
-/
theorem erf_eq_roundReal (hfmt : fmt.isIEEE = true) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (mode : IEEERoundingMode := .nearest)
    (hcertified : erfCertified x mode = true) :
    erf x mode = roundReal fmt mode (Numerics.erf q) (signBit x) := by
  have h := LimitRounding.unary_eq_roundReal hfmt hq (erfRule_denotes (signBit x) q) mode
    hcertified
  rw [erf, erfChecked, h]
  by_cases hzero : q = 0
  · simp [erfRule, hzero, Rule.zeroSign]
  · have hne : Numerics.erf (q : ℝ) ≠ 0 := fun hvalue =>
      hzero (by exact_mod_cast Numerics.erf_eq_zero_iff.mp hvalue)
    exact (roundReal_of_ne_zero fmt mode hne _).trans (roundReal_of_ne_zero fmt mode hne _).symm

/-- A certified `erf` of a nonzero finite argument meets the contract `RoundsTo` of one rounding
of `erf q`, with the sign of the argument. -/
theorem erf_roundsTo (hfmt : fmt.isIEEE = true) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hne : q ≠ 0) (mode : IEEERoundingMode := .nearest)
    (hcertified : erfCertified x mode = true) :
    RoundsTo fmt mode (Numerics.erf q) (decide (q < 0)) (erf x mode) := by
  have hvalue : Numerics.erf (q : ℝ) ≠ 0 := fun hzero =>
    hne (by exact_mod_cast Numerics.erf_eq_zero_iff.mp hzero)
  have h := LimitRounding.unary_roundsTo hfmt hq (erfRule_denotes (signBit x) q)
    (Or.inl hvalue) mode hcertified
  have hsign : decide (Numerics.erf (q : ℝ) < 0) = decide (q < 0) := by
    rw [decide_eq_decide, Numerics.erf_neg_iff]
    exact_mod_cast Iff.rfl
  rwa [hsign] at h

/--
**Every `erf` of a finite argument is finite and accurate.** For an IEEE descriptor, a finite
argument and every direction, the result is finite and within `u |erf x| + 2 η` of `erf x`, with
the unit roundoff `u` and the underflow allowance `η` of the direction, certified or not.
-/
theorem erf_finite_rounding (hfmt : fmt.isIEEE = true) {x : Model fmt}
    (hx : isFinite x = true) (mode : IEEERoundingMode := .nearest) :
    isFinite (erf x mode) = true ∧
      MixedError (toReal (erf x mode)) (Numerics.erf (toReal x)) (unitRoundoffIn fmt mode)
        (2 * underflowErrorIn fmt mode) := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
    (by rw [Algebraic.toRat?_isSome_eq_isFinite, hx] : (toRat? x).isSome)
  rw [Algebraic.toReal_of_toRat?_eq_some hq]
  exact LimitRounding.unary_finite_rounding hfmt mode hq (erfRule_denotes (signBit x) q)
    (erfRule_bounded (signBit x) q) (by simpa using one_le_toReal_posMaxFinite fmt)

/-- The error function of a finite argument, to nearest even, is within `u |erf x| + 2 η` of
`erf x`, with no premise on the range and with or without a certificate. -/
@[roundoff_rule] theorem erf_rounding (x : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) :
    MixedError (toReal (erf x)) (Numerics.erf (toReal x)) (unitRoundoffAt fmt)
      (2 * underflowErrorAt fmt) := by
  simpa using (erf_finite_rounding hfmt hx .nearest).2

/-- The same bound as an absolute error, for the absolute analysis of `roundoff`. -/
@[roundoff_rule] theorem abs_toReal_erf_sub_le (x : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) :
    |toReal (erf x) - Numerics.erf (toReal x)| ≤
      unitRoundoffAt fmt * |Numerics.erf (toReal x)| + 2 * underflowErrorAt fmt :=
  (erf_rounding x hfmt hx).bound

/-- The error function of a finite argument is finite. -/
@[roundoff_rule] theorem isFinite_erf (x : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) : isFinite (erf x) = true :=
  (erf_finite_rounding hfmt hx .nearest).1

/-! ## The complementary error function -/

/--
The rules of the complementary error function (C23 F.10.8.2): `erfc 0 = 1`, `erfc (+∞) = +0`,
`erfc (-∞)` the rounding of `2`, and at every other finite operand the enclosures `Enclosure.erfc`
of `erfc x`, a positive real. From enclosures the result is the real result rounded once where it is
certified, and within the bound of a limit rounding otherwise.
-/
def erfcRule : Operand → Rule
  | .finite _ value =>
      if value = 0 then .rational 1
      else .limit (Enclosure.erfc value) ⟨_, Enclosure.converges_erfc value⟩ (some false)
  | .infinite negative => if negative then .rational 2 else .zero false

/--
The complementary error function with its certificate: the value and a flag. For an IEEE descriptor
and a finite argument, a true flag makes the value `erfc x` rounded once (`erfc_eq_roundReal`). The
rules of the special values return `true` too.
-/
def erfcChecked (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt × Bool :=
  unary erfcRule x mode

/--
The complementary error function `erfc x = 1 - erf x`, rounded in the direction `mode`.

For an IEEE descriptor and a finite argument, a certified result is `erfc x` rounded once
(`erfc_eq_roundReal`), also where `erfc x` is far below the least positive number, and every
finite result is within `u |erfc x| + 2 η` of it (`erfc_finite_rounding`). `erfc 0 = 1`,
`erfc (+∞) = +0`, `erfc (-∞)` is `2` rounded in the direction `mode`, and a NaN gives that NaN
quieted.
-/
def erfc (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt :=
  (erfcChecked x mode).1

/--
The flag of `erfcChecked`: for an IEEE descriptor and a finite argument, `true` makes `erfc x mode`
`erfc x` rounded once.
-/
def erfcCertified (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Bool :=
  (erfcChecked x mode).2

/-- At every finite operand the rule of the complementary error function delivers `erfc` of its
value. -/
theorem erfcRule_denotes (negative : Bool) (q : ℚ) :
    (erfcRule (.finite negative q)).Denotes (Numerics.erfc q) := by
  simp only [erfcRule]
  split_ifs with hq
  · change Numerics.erfc (q : ℝ) = ((1 : ℚ) : ℝ)
    rw [hq, Rat.cast_zero, Numerics.erfc, Numerics.erf_zero]
    norm_num
  · exact ⟨Enclosure.converges_erfc q, AlgebraicRounding.signOf_of_pos (Numerics.erfc_pos _)⟩

/-- The rule of the complementary error function at a finite operand stays within two in
magnitude. -/
theorem erfcRule_bounded (negative : Bool) (q : ℚ) :
    (erfcRule (.finite negative q)).Bounded 2 := by
  simp only [erfcRule]
  split_ifs
  · change |(1 : ℚ)| ≤ 2
    norm_num
  · exact fun n => ⟨by linarith [(Enclosure.erfc_bounds q n).1], (Enclosure.erfc_bounds q n).2⟩

/--
**A certified `erfc` is correctly rounded.** For an IEEE descriptor and a finite argument with
the exact value `q`, a certified result is `erfc q` rounded once in the direction `mode`.
-/
theorem erfc_eq_roundReal (hfmt : fmt.isIEEE = true) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (mode : IEEERoundingMode := .nearest)
    (hcertified : erfcCertified x mode = true) :
    erfc x mode = roundReal fmt mode (Numerics.erfc q) := by
  have h := LimitRounding.unary_eq_roundReal hfmt hq (erfcRule_denotes (signBit x) q) mode
    hcertified
  rw [erfc, erfcChecked, h]
  exact roundReal_of_ne_zero fmt mode (Numerics.erfc_pos _).ne' _

/-- A certified `erfc` of a finite argument meets the contract `RoundsTo` of one rounding of
`erfc q`, with a clear sign bit: the value is positive. -/
theorem erfc_roundsTo (hfmt : fmt.isIEEE = true) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (mode : IEEERoundingMode := .nearest)
    (hcertified : erfcCertified x mode = true) :
    RoundsTo fmt mode (Numerics.erfc q) false (erfc x mode) := by
  have hpos := Numerics.erfc_pos (q : ℝ)
  have h := LimitRounding.unary_roundsTo hfmt hq (erfcRule_denotes (signBit x) q)
    (Or.inl hpos.ne') mode hcertified
  rwa [decide_eq_false (not_lt.mpr hpos.le)] at h

/--
**Every `erfc` of a finite argument is finite and accurate.** For an IEEE descriptor whose
largest finite number is at least two, a finite argument and every direction, the result is
finite and within `u |erfc x| + 2 η` of `erfc x`, certified or not.
-/
theorem erfc_finite_rounding (hfmt : fmt.isIEEE = true) {x : Model fmt}
    (hx : isFinite x = true) (hrange : 2 ≤ toReal (posMaxFinite fmt))
    (mode : IEEERoundingMode := .nearest) :
    isFinite (erfc x mode) = true ∧
      MixedError (toReal (erfc x mode)) (Numerics.erfc (toReal x)) (unitRoundoffIn fmt mode)
        (2 * underflowErrorIn fmt mode) := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
    (by rw [Algebraic.toRat?_isSome_eq_isFinite, hx] : (toRat? x).isSome)
  rw [Algebraic.toReal_of_toRat?_eq_some hq]
  exact LimitRounding.unary_finite_rounding hfmt mode hq (erfcRule_denotes (signBit x) q)
    (erfcRule_bounded (signBit x) q) (by simpa using hrange)

/-- The complementary error function of a finite argument, to nearest even, is within
`u |erfc x| + 2 η` of `erfc x` in a format whose largest finite number is at least two, with or
without a certificate. -/
@[roundoff_rule] theorem erfc_rounding (x : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) (hrange : 2 ≤ toReal (posMaxFinite fmt)) :
    MixedError (toReal (erfc x)) (Numerics.erfc (toReal x)) (unitRoundoffAt fmt)
      (2 * underflowErrorAt fmt) := by
  simpa using (erfc_finite_rounding hfmt hx hrange .nearest).2

/-- The same bound as an absolute error, for the absolute analysis of `roundoff`. -/
@[roundoff_rule] theorem abs_toReal_erfc_sub_le (x : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) (hrange : 2 ≤ toReal (posMaxFinite fmt)) :
    |toReal (erfc x) - Numerics.erfc (toReal x)| ≤
      unitRoundoffAt fmt * |Numerics.erfc (toReal x)| + 2 * underflowErrorAt fmt :=
  (erfc_rounding x hfmt hx hrange).bound

/-- The complementary error function of a finite argument is finite in a format whose largest
finite number is at least two. -/
@[roundoff_rule] theorem isFinite_erfc (x : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) (hrange : 2 ≤ toReal (posMaxFinite fmt)) :
    isFinite (erfc x) = true :=
  (erfc_finite_rounding hfmt hx hrange .nearest).1

end Model
end FloatLib.Floats.Formats.BinaryInterchange
