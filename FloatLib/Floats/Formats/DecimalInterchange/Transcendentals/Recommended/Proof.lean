/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.Recommended.Runtime
public import FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.Enclosure.Proof
public import FloatLib.Numerics.Enclosure.Expression.ClosedProof
public import FloatLib.Floats.Formats.DecimalInterchange.Projection.Zero
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Recommended.Proof -- shake: keep (public reexport)

/-!
# The certified decimal functions return correctly rounded results

For every decimal format and every member of `Function`, a result that `Certified.apply`
returns is valid in the format and finite (`valid_of_apply_eq_some`,
`isFinite_of_apply_eq_some`), and its real value is the nearest-even rounding of the real
function at the real value of the operand (`toReal_of_apply_eq_some`), so it is within half a
unit in the last place of it (`error_le_half_ulp_of_apply_eq_some`). The statements say
nothing about when a result is returned: `none` is always allowed.

All of these follow from three theorems about `unary`, the function of one operand that an
expression gives (`unary_cases`, `valid_of_unary_eq_some`, `isFinite_of_unary_eq_some`,
`toReal_of_unary_eq_some`). `toReal_of_exp_eq_some`, `toReal_of_log_eq_some`,
`toReal_of_compound_eq_some` and `toReal_of_powr_eq_some` are the same statement for `exp`,
`log`, `compound` and `powr`. A result at a valid zero operand of a function that is zero at
zero is the zero of its sign at quantum exponent `0` brought into the quantum range of the format
(`apply_cases`).

The proof is the one for binary formats with the decimal acceptance test: `UnaryFunction.eval_expr`
shows that the enclosed expression denotes the function, and the enclosure of
`Interval.Expr.gridEnclosure?` contains its value (`Interval.Expr.contains_gridEnclosure?`).
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.Certified

open FloatLib.Numerics
open BinaryInterchange.Model.Transcendentals.CorrectlyRounded (Function UnaryFunction)
open BinaryInterchange.Model.ComparisonRounding (Rule)

/-- An enclosure that settles encloses the number its expression denotes. -/
theorem exists_enclosure_of_settle_eq_some {f : Format} {expression : Interval.Expr}
    {target : ℝ} (htarget : expression.eval (fun _ => 0) = target)
    {config : Interval.Backend.Config} {result : Datum}
    (h : settle f expression config = some result) :
    ∃ interval : RationalInterval, interval.Contains target ∧
      Enclosure.round? f interval = some result := by
  obtain ⟨interval, hinterval, hround⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨interval, htarget ▸ Interval.Expr.contains_gridEnclosure? hinterval, hround⟩

/-- A successful operand check either gave a valid zero the zero of its sign at quantum exponent
`0` brought into the quantum range of the format, or decoded a valid operand whose exact rational
value the kernel accepted. -/
theorem onFinite_cases {f : Format} {keepZero : Bool} {kernel : ℚ → Option Datum}
    {input result : Datum} (h : onFinite f keepZero kernel input = some result) :
    input.Valid f ∧ (keepZero = true ∧ input.isZero = true ∧
        result = .finite input.isSignMinus 0 (max f.minQuantum (min 0 f.maxQuantum)) ∨
      ∃ argument : ℚ, input.toRat? = some argument ∧ kernel argument = some result) := by
  unfold onFinite at h
  split_ifs at h with hvalid hzero
  · exact ⟨hvalid, .inl ⟨hzero.1, hzero.2, by rw [← Option.some.inj h, preferredCohort_zero]⟩⟩
  · exact ⟨hvalid, .inr (Option.bind_eq_some_iff.mp h)⟩

/-- The cohort that `exactCohort` picks has the value of the settled datum. -/
theorem toRat?_exactCohort (f : Format) (preferred : Int) (exact : ℚ → Bool) (datum : Datum) :
    (exactCohort f preferred exact datum).toRat? = datum.toRat? := by
  cases datum with
  | finite s c q =>
      simp only [exactCohort]
      split_ifs
      · rw [preferredCohort_toRat?, Datum.toRat?_eq]
      · rfl
  | infinity s => rfl
  | nan s t p => rfl

/-- The cohort that `exactCohort` picks denotes the settled datum's real number. -/
theorem toReal_exactCohort (f : Format) (preferred : Int) (exact : ℚ → Bool) (datum : Datum) :
    toReal (exactCohort f preferred exact datum) = toReal datum := by
  simp only [toReal, toRat?_exactCohort]

/-- The cohort that `exactCohort` picks of a datum of the format is a datum of the format. -/
theorem valid_exactCohort {f : Format} (preferred : Int) (exact : ℚ → Bool) {datum : Datum}
    (h : datum.Valid f) : (exactCohort f preferred exact datum).Valid f := by
  cases datum with
  | finite s c q =>
      simp only [exactCohort]
      split_ifs
      · exact preferredCohort_valid f s c q preferred h
      · exact h
  | infinity s => exact h
  | nan s t p => exact h

/-- The cohort that `exactCohort` picks of a finite datum is finite. -/
theorem isFinite_exactCohort (f : Format) (preferred : Int) (exact : ℚ → Bool) (datum : Datum) :
    (exactCohort f preferred exact datum).isFinite = datum.isFinite := by
  cases datum with
  | finite s c q =>
      simp only [exactCohort]
      split_ifs <;> rfl
  | infinity s => rfl
  | nan s t p => rfl

/--
A result of `unary` came from an enclosure of the expression at the exact value of a valid
operand: for an expression that denotes `real argument` wherever it is given, an interval that
contains `real argument` settled a datum, and the result is its cohort member that
`exactCohort` picks.
-/
theorem unary_cases {f : Format} {preferred : Int} {rule : ℚ → Rule}
    {expression : ℚ → Option (Interval.Expr × Bool)} {real : ℚ → ℝ}
    (hreal : ∀ argument enclosed slow, expression argument = some (enclosed, slow) →
      enclosed.eval (fun _ => 0) = real argument)
    {input result : Datum} (h : unary f preferred rule expression input = some result) :
    input.Valid f ∧ ∃ argument : ℚ, input.toRat? = some argument ∧
      (expression argument).isSome = true ∧
      ∃ settled : Datum, ∃ interval : RationalInterval, interval.Contains (real argument) ∧
        Enclosure.round? f interval = some settled ∧
        result = exactCohort f preferred (ruleIsExactAt (rule argument)) settled := by
  obtain ⟨hvalid, hzero | ⟨argument, hargument, hsettled⟩⟩ := onFinite_cases h
  · exact Bool.noConfusion hzero.1
  · obtain ⟨settled, hnearestSome, hresult⟩ := Option.map_eq_some_iff.mp hsettled
    subst hresult
    obtain ⟨⟨enclosed, slow⟩, hexpression, hnearest⟩ := Option.bind_eq_some_iff.mp hnearestSome
    obtain ⟨config, -, hconfig⟩ := List.exists_of_findSome?_eq_some hnearest
    obtain ⟨interval, hcontains, hround⟩ :=
      exists_enclosure_of_settle_eq_some (hreal argument enclosed slow hexpression) hconfig
    exact ⟨hvalid, argument, hargument, by simp [hexpression], settled, interval, hcontains,
      hround, rfl⟩

/-- A result of `unary` is representable in the format. -/
theorem valid_of_unary_eq_some {f : Format} {preferred : Int} {rule : ℚ → Rule}
    {expression : ℚ → Option (Interval.Expr × Bool)}
    {input result : Datum} (h : unary f preferred rule expression input = some result) :
    result.Valid f := by
  obtain ⟨_, _, _, _, _, _, _, hround, rfl⟩ :=
    unary_cases (real := fun argument =>
      ((expression argument).map fun pair => pair.1.eval fun _ => 0).getD 0)
      (fun _ _ _ hexpression => by simp [hexpression]) h
  exact valid_exactCohort _ _ (Enclosure.valid_of_round?_eq_some hround)

/-- A result of `unary` is finite. -/
theorem isFinite_of_unary_eq_some {f : Format} {preferred : Int} {rule : ℚ → Rule}
    {expression : ℚ → Option (Interval.Expr × Bool)}
    {input result : Datum} (h : unary f preferred rule expression input = some result) :
    result.isFinite = true := by
  obtain ⟨_, _, _, _, _, _, _, hround, rfl⟩ :=
    unary_cases (real := fun argument =>
      ((expression argument).map fun pair => pair.1.eval fun _ => 0).getD 0)
      (fun _ _ _ hexpression => by simp [hexpression]) h
  rw [isFinite_exactCohort]
  exact Enclosure.isFinite_of_round?_eq_some hround

/--
**A certified function of one operand is correctly rounded.** For an expression that denotes
`real argument` wherever it is given, the real value of a result of `unary` is the nearest-even
rounding into the format of `real` at the real value of the operand.
-/
theorem toReal_of_unary_eq_some {f : Format} {preferred : Int} {rule : ℚ → Rule}
    {expression : ℚ → Option (Interval.Expr × Bool)} {real : ℝ → ℝ}
    (hreal : ∀ argument enclosed slow, expression argument = some (enclosed, slow) →
      enclosed.eval (fun _ => 0) = real argument)
    {input result : Datum} (h : unary f preferred rule expression input = some result) :
    toReal result = roundAt f (real (toReal input)) := by
  obtain ⟨_, argument, hargument, _, _, _, hcontains, hround, rfl⟩ :=
    unary_cases (real := fun argument => real argument) hreal h
  rw [toReal_exactCohort, toReal_of_toRat?_eq_some hargument]
  exact Enclosure.toReal_eq_roundAt_of_round?_eq_some hcontains hround

/-- A zero datum, an operand or the zero that a certified function gives it, is finite and
denotes zero. -/
theorem zero_facts {input : Datum} (hzero : input.isZero = true) :
    input.isFinite = true ∧ toReal input = 0 := by
  cases input with
  | finite s c q =>
      have hc : c = 0 := by simpa [Datum.isZero] using hzero
      simp [hc, Datum.isFinite, toReal, Datum.toRat?]
  | infinity s => simp [Datum.isZero] at hzero
  | nan s t p => simp [Datum.isZero] at hzero

/-- The cosine of `π` times a half-integer is zero. -/
private theorem cos_mul_pi_of_den_eq_two {q : ℚ} (hden : q.den = 2) :
    Real.cos (q * Real.pi) = 0 := by
  obtain ⟨k, hk⟩ : Odd q.num := by
    have hcop := q.reduced
    rw [hden] at hcop
    exact Int.natAbs_odd.mp (Nat.coprime_two_right.mp hcop)
  have hq : (q : ℝ) = ((2 * k + 1 : ℤ) : ℝ) / 2 := by
    have hcast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
      rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
    rw [hcast, hk, hden]
    push_cast
    ring
  rw [hq, Real.cos_eq_zero_iff]
  exact ⟨k, by push_cast; ring⟩

/-- Where the rule table of a function gives an exact zero at a finite argument, the function is
zero there: on the domain of the enclosure by `UnaryFunction.locates`, and `cosPi` at a
half-integer, the one exact zero outside it. -/
theorem real_eq_zero_of_rule_eq_zero {function : UnaryFunction} {levels : Nat}
    {sign negative : Bool} {argument : ℚ}
    (h : function.rule levels (.finite sign argument) = .zero negative) :
    function.real argument = 0 := by
  by_cases hdomain : function.Domain argument
  · have hlocates := UnaryFunction.locates function levels sign hdomain
    rw [h] at hlocates
    exact hlocates
  · by_cases h0 : argument = 0
    · subst h0
      cases function with
      | recommended member =>
          cases member <;> simp_all [UnaryFunction.Domain, Function.Domain, UnaryFunction.rule,
            Function.rule, Function.logarithm, Function.onUnitInterval, ite_eq_iff]
      | _ =>
          simp_all [UnaryFunction.Domain, UnaryFunction.rule,
            BinaryInterchange.Model.Transcendentals.Directed.logRule]
    · cases function with
      | recommended member =>
          cases member <;> simp_all [UnaryFunction.Domain, Function.Domain, UnaryFunction.rule,
            Function.rule, Function.logarithm, Function.onUnitInterval, Rule.oddAt, ite_eq_iff,
            dite_eq_iff, UnaryFunction.real, Function.real, cos_mul_pi_of_den_eq_two]
      | _ =>
          simp_all [UnaryFunction.Domain, UnaryFunction.rule,
            BinaryInterchange.Model.Transcendentals.Directed.logRule, ite_eq_iff, dite_eq_iff]

/--
A result of `applyExpr` is the zero of the sign of a valid zero operand of a function that is
zero at zero, at quantum exponent `0` brought into the quantum range of the format; the zero
that the rule table gives at the argument, at the same quantum exponent; or the cohort member
that `exactCohort` picks of a datum that an enclosure of the function settled on its domain.
-/
private theorem applyExpr_cases {f : Format} {function : UnaryFunction} {input result : Datum}
    (h : applyExpr f function input = some result) :
    input.Valid f ∧
      ((input.isZero = true ∧ function.vanishesAtZero = true ∧
          result = .finite input.isSignMinus 0 (max f.minQuantum (min 0 f.maxQuantum))) ∨
        ∃ argument : ℚ, input.toRat? = some argument ∧
          ((∃ negative, function.rule (CorrectlyRounded.levels f)
              (.finite input.isSignMinus argument) = .zero negative ∧
            result = .finite negative 0 (max f.minQuantum (min 0 f.maxQuantum))) ∨
          (function.Domain argument ∧ ∃ settled : Datum, ∃ interval : RationalInterval,
            interval.Contains (function.real argument) ∧
            Enclosure.round? f interval = some settled ∧
            result = exactCohort f 0 (ruleIsExactAt (function.rule (CorrectlyRounded.levels f)
              (.finite input.isSignMinus argument))) settled))) := by
  obtain ⟨hvalid, ⟨hkeep, hzero, hzeroResult⟩ | ⟨argument, harg, hkernel⟩⟩ := onFinite_cases h
  · exact ⟨hvalid, .inl ⟨hzero, hkeep, hzeroResult⟩⟩
  · refine ⟨hvalid, .inr ⟨argument, harg, ?_⟩⟩
    split at hkernel
    · next negative hrule =>
        exact .inl ⟨negative, hrule, by rw [← Option.some.inj hkernel, preferredCohort_zero]⟩
    · refine .inr ?_
      split_ifs at hkernel with hdomain
      obtain ⟨settled, hnearest, hresult⟩ := Option.map_eq_some_iff.mp hkernel
      subst hresult
      obtain ⟨config, -, hconfig⟩ := List.exists_of_findSome?_eq_some hnearest
      obtain ⟨interval, hcontains, hround⟩ := exists_enclosure_of_settle_eq_some
        (UnaryFunction.eval_expr function hdomain.1 _) hconfig
      exact ⟨hdomain.1, settled, interval, hcontains, hround, rfl⟩

/--
A result of `apply` is the zero of the sign of a valid zero operand of a function that is zero at
zero, at quantum exponent `0` brought into the quantum range of the format; the zero that the
rule table gives at the argument, as `cosPi` at a half-integer, at the same quantum exponent; or
the cohort member that `exactCohort` picks of a datum that an enclosure of the function settled
on its domain.
-/
theorem apply_cases {f : Format} {function : Function} {input result : Datum}
    (h : apply f function input = some result) :
    input.Valid f ∧
      ((input.isZero = true ∧ function.vanishesAtZero = true ∧
          result = .finite input.isSignMinus 0 (max f.minQuantum (min 0 f.maxQuantum))) ∨
        ∃ argument : ℚ, input.toRat? = some argument ∧
          ((∃ negative, function.rule (CorrectlyRounded.levels f)
              (.finite input.isSignMinus argument) = .zero negative ∧
            result = .finite negative 0 (max f.minQuantum (min 0 f.maxQuantum))) ∨
          (function.Domain argument ∧ ∃ settled : Datum, ∃ interval : RationalInterval,
            interval.Contains (function.real argument) ∧
            Enclosure.round? f interval = some settled ∧
            result = exactCohort f 0 (ruleIsExactAt (function.rule (CorrectlyRounded.levels f)
              (.finite input.isSignMinus argument))) settled))) :=
  applyExpr_cases (function := .recommended function) h

/-- A successful expression certificate gives a valid finite datum whose denotation is the
nearest-even rounding. It need not succeed for every argument on the domain. -/
theorem applyExpr_spec {f : Format} {function : UnaryFunction} {input result : Datum}
    (h : applyExpr f function input = some result) :
    result.Valid f ∧ result.isFinite = true ∧
      toReal result = roundAt f (function.real (toReal input)) := by
  obtain ⟨-, ⟨hzero, hvanishes, rfl⟩ | ⟨argument, harg, ⟨negative, hrule, rfl⟩ |
    ⟨-, settled, interval, hcontains, hround, rfl⟩⟩⟩ := applyExpr_cases h
  · refine ⟨Datum.valid_clampedZero f _ 0, rfl, ?_⟩
    rw [(zero_facts (input := .finite _ 0 _) rfl).2, (zero_facts hzero).2,
      UnaryFunction.real_zero_of_vanishesAtZero hvanishes, roundAt_zero]
  · refine ⟨Datum.valid_clampedZero f _ 0, rfl, ?_⟩
    rw [(zero_facts (input := .finite _ 0 _) rfl).2, toReal_of_toRat?_eq_some harg,
      real_eq_zero_of_rule_eq_zero hrule, roundAt_zero]
  · refine ⟨valid_exactCohort _ _ (Enclosure.valid_of_round?_eq_some hround),
      (isFinite_exactCohort ..).trans (Enclosure.isFinite_of_round?_eq_some hround), ?_⟩
    rw [toReal_exactCohort, toReal_of_toRat?_eq_some harg]
    exact Enclosure.toReal_eq_roundAt_of_round?_eq_some hcontains hround

/-- A returned result is representable in the format. -/
theorem valid_of_apply_eq_some {f : Format} {function : Function} {input result : Datum}
    (h : apply f function input = some result) : result.Valid f :=
  (applyExpr_spec (function := .recommended function) h).1

/-- A returned result is finite. -/
theorem isFinite_of_apply_eq_some {f : Format} {function : Function} {input result : Datum}
    (h : apply f function input = some result) : result.isFinite = true :=
  (applyExpr_spec (function := .recommended function) h).2.1

/--
**A certified decimal function is correctly rounded.** The real value of a returned result is
the nearest-even rounding into the format of the real function at the real value of the
operand.
-/
theorem toReal_of_apply_eq_some {f : Format} {function : Function} {input result : Datum}
    (h : apply f function input = some result) :
    toReal result = roundAt f (function.real (toReal input)) :=
  (applyExpr_spec (function := .recommended function) h).2.2

/-- A returned result is within half a decimal unit in the last place of the real function. -/
theorem error_le_half_ulp_of_apply_eq_some {f : Format} {function : Function}
    {input result : Datum} (h : apply f function input = some result) :
    |toReal result - function.real (toReal input)| ≤
      Flocq.ulp decimalRadix (fexpOf f) (function.real (toReal input)) / 2 := by
  rw [toReal_of_apply_eq_some h]
  exact roundAt_error_le_half_ulp f _

/-- A returned exponential is the nearest-even rounding of the real exponential. -/
theorem toReal_of_exp_eq_some {f : Format} {input result : Datum}
    (h : exp f input = some result) : toReal result = roundAt f (Real.exp (toReal input)) :=
  (applyExpr_spec (function := .exp) h).2.2

/-- A returned logarithm is the nearest-even rounding of the real natural logarithm. -/
theorem toReal_of_log_eq_some {f : Format} {input result : Datum}
    (h : log f input = some result) : toReal result = roundAt f (Real.log (toReal input)) :=
  (applyExpr_spec (function := .log) h).2.2

open BinaryInterchange.Model.Transcendentals.CorrectlyRounded in
/-- A returned `compound` is the nearest-even rounding of `(1 + x) ^ n`. -/
theorem toReal_of_compound_eq_some {f : Format} {input result : Datum} {n : ℤ}
    (h : compound f input n = some result) :
    toReal result = roundAt f ((1 + toReal input) ^ (n : ℝ)) := by
  refine toReal_of_unary_eq_some (real := fun x => (1 + x) ^ (n : ℝ)) ?_ h
  intro rate enclosed slow hexpression
  split_ifs at hexpression with henclosable
  cases Option.some.inj hexpression
  have hbase : (0 : ℚ) < 1 + rate := by
    simpa [powerEnclosable] using (of_decide_eq_true henclosable).1
  rw [eval_powerExpr hbase]
  push_cast
  rfl

open BinaryInterchange.Model.Transcendentals.CorrectlyRounded in
/-- A returned `powr` is the nearest-even rounding of the real power. -/
theorem toReal_of_powr_eq_some {f : Format} {base exponent result : Datum}
    (h : powr f base exponent = some result) :
    toReal result = roundAt f (toReal base ^ toReal exponent) := by
  unfold powr at h
  split_ifs at h
  split at h
  · exact absurd h (by simp)
  · next power hpower =>
    rw [toReal_of_toRat?_eq_some hpower]
    refine toReal_of_unary_eq_some (real := fun x => x ^ (power : ℝ)) ?_ h
    intro argument enclosed slow hexpression
    split_ifs at hexpression with henclosable
    cases Option.some.inj hexpression
    exact eval_powerExpr (by simpa [powerEnclosable] using (of_decide_eq_true henclosable).1) _ _

end FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.Certified
