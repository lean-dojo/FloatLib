/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.CorrectlyRounded.Runtime
public import FloatLib.Floats.Formats.DecimalInterchange.Rounding.Comparison.Proof
public import FloatLib.Floats.Formats.DecimalInterchange.Projection.Zero
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Directed.Proof
public import FloatLib.Numerics.Enclosure.Expression.ClosedProof

/-!
# The decimal recommended functions are correctly rounded in every direction

For every decimal format and each of the five rounding directions, the unary functions of
`Transcendentals.CorrectlyRounded` meet `RoundsTo` at finite operands in their domain when the
exact real result `r` is nonzero. `roundTo f mode r` rounds `r` on the decimal
grid of `f`, with gradual underflow and no upper exponent bound. When the magnitude of that
rounding is at most the largest finite magnitude, the result is a valid finite datum that
denotes `roundTo f mode r`. In this case `inexact` means that the rounding differs from `r`, and
`underflow` means it is inexact and `|r|` is below the least normal magnitude. Out of range the
operation returns the overflow result for the direction, with `overflow` and `inexact`. The
result has the sign of `r`. When `r` is the value of a valid datum, the result is exact and no
valid datum of its sign and value has a quantum exponent closer than the result's to the
preferred one of ISO/IEC 9899:2024 Table 5.2: `0` for the functions of one argument, `atan2`
and `atan2Pi`, `powerPreferred f x y` for `pow` and `powr` (`⌊y × Q(x)⌋` brought into the
quantum range of `f`, `powerPreferred_finite`), and `compoundPreferred x n` for `compound`.

* `applyUnary_roundsTo`: one theorem for all 30 unary functions at a finite argument in
  `UnaryFunction.Domain` whose exact result is nonzero. `apply_roundsTo` specializes it to
  `Function`; `exp_roundsTo`, `expm1_roundsTo`, `log_roundsTo` and `logp1_roundsTo` give
  input-based hypotheses for the four natural functions. `applyUnary_zero` treats signed zero
  separately for functions that preserve it: the zero of the operand's sign at quantum exponent
  `0`, brought into the range of the format.
* `powr_roundsTo`, `pow_roundsTo_of_pos`, `pow_roundsTo_of_neg`, `compound_roundsTo`,
  `atan2_roundsTo`, `atan2Pi_roundsTo`.

No theorem has a hypothesis on a search or on the distance of the result from a rounding
boundary. The enclosures only make the comparisons cheaper: `contains_of_enclose`,
`contains_enclosePower`, `contains_encloseExp`, `contains_encloseTurned` and
`contains_enclosure` show that an enclosure contains the number it is for, the sine, cosine
and tangent of an argument of any magnitude from its remainder modulo `π / 2` included, and
`ComparisonRounding.within_eq` that asking through it does not change a comparator. The rules
and what they locate are those of the binary formats (`UnaryFunction.locates`, `locates_powr`,
`locates_pow_of_pos` and their siblings). `applyUnary_zero` covers the sign-preserving zero
cases; the remaining special-value rows are given by the definitions.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.CorrectlyRounded

open FloatLib.Numerics
open DecimalInterchange.ComparisonRounding
open BinaryInterchange.Model.ComparisonRounding (Rule Operand)
open BinaryInterchange.Model.Transcendentals.CorrectlyRounded (Function UnaryFunction powrRule
  powRule compoundRule angleRule powerExpr powerEnclosable angleExpr)
open BinaryInterchange.Model.Transcendentals.Directed (expExpr)
open BinaryInterchange.Model.Transcendentals

/-- An enclosure on one grid contains the number that its expression denotes when each
variable `i` stands for a real number in the `i`th interval of `inputs`. -/
theorem contains_of_encloseAt {expression : Interval.Expr} {values : ℕ → ℝ} {target : ℝ}
    (htarget : expression.eval values = target) {slow : Bool} {bits extra : ℕ}
    {inputs : List RationalInterval}
    (hinputs : ∀ (i : ℕ) (I : RationalInterval), inputs[i]? = some I → I.Contains (values i))
    {interval : RationalInterval}
    (h : encloseAt expression slow bits extra inputs = some interval) :
    interval.Contains target :=
  htarget ▸ Interval.Expr.contains_gridEnclosureWith? hinputs h

/-- An enclosure that `refine` returns contains every number that the enclosures of `encloseOn`
contain, on whichever grid it was found. -/
theorem contains_of_refine {f : Format} {encloseOn : ℕ → Option RationalInterval} {target : ℝ}
    (hencloseOn : ∀ bits interval, encloseOn bits = some interval → interval.Contains target)
    {steps bits : ℕ} {interval : RationalInterval}
    (h : refine f encloseOn steps bits = some interval) : interval.Contains target := by
  induction steps generalizing bits with
  | zero => exact hencloseOn _ _ h
  | succ steps ih =>
      unfold refine at h
      split at h
      · next found hfound =>
        split_ifs at h
        · cases Option.some.inj h
          exact hencloseOn _ _ hfound
        · exact ih h
      · exact absurd h (by simp)

/-- An enclosure contains the number that its expression denotes, on whichever grid it was
found. -/
theorem contains_of_enclose {f : Format} {expression : Interval.Expr} {target : ℝ}
    (htarget : expression.eval (fun _ => 0) = target) {slow : Bool} {extra : ℕ}
    {interval : RationalInterval} (h : enclose f expression slow extra = some interval) :
    interval.Contains target :=
  contains_of_refine (fun _ _ hfound =>
    contains_of_encloseAt htarget (fun _ _ hI => by simp at hI) hfound) h

/-- A reciprocal enclosure contains the reciprocal of the number that its expression
denotes. -/
theorem contains_of_encloseInverse {f : Format} {expression : Interval.Expr} {value : ℝ}
    (hvalue : expression.eval (fun _ => 0) = value) {slow : Bool} {extra : ℕ}
    {interval : RationalInterval} (h : encloseInverse f expression slow extra = some interval) :
    interval.Contains value⁻¹ := by
  unfold encloseInverse at h
  obtain ⟨found, hfound, hreciprocal⟩ := Option.bind_eq_some_iff.mp h
  have hcontains := contains_of_enclose hvalue hfound
  split_ifs at hreciprocal with hlow
  cases Option.some.inj hreciprocal
  have hlo : (0 : ℝ) < found.lo := by exact_mod_cast hlow
  have hpos : 0 < value := hlo.trans_le hcontains.1
  constructor
  · push_cast
    rw [one_div]
    exact inv_anti₀ hpos hcontains.2
  · push_cast
    rw [one_div]
    exact inv_anti₀ hlo hcontains.1

/-- A shifted enclosure contains the shifted number. -/
theorem contains_shift {interval : RationalInterval} {value : ℝ}
    (h : interval.Contains value) (offset : ℚ) :
    (shift offset interval).Contains (value + offset) := by
  constructor
  · simpa [shift] using h.1
  · simpa [shift] using h.2

/-- The enclosure of a power with a positive base contains it. -/
theorem contains_enclosePower {f : Format} {p q : ℚ} (hp : 0 < p)
    {interval : RationalInterval} (h : enclosePower f p q = some interval) :
    interval.Contains ((p : ℝ) ^ (q : ℝ)) := by
  simp only [enclosePower] at h
  split_ifs at h
  · exact contains_of_enclose (CorrectlyRounded.eval_powerExpr hp q _) h
  · have hcontains := contains_of_encloseInverse (CorrectlyRounded.eval_powerExpr hp (-q) _) h
    rwa [Rat.cast_neg, Real.rpow_neg (by exact_mod_cast hp.le), inv_inv] at hcontains

/-- The enclosure of an exponential contains it. -/
theorem contains_encloseExp {f : Format} {q : ℚ} {interval : RationalInterval}
    (h : encloseExp f q = some interval) : interval.Contains (Real.exp q) := by
  have hmagnitude : (Interval.Expr.binary .mul (.unary .exp (.const ((round |q| : ℤ) : ℚ)))
      (.unary .exp (.const (|q| - (round |q| : ℤ))))).eval (fun _ => 0) =
      Real.exp ((|q| : ℚ) : ℝ) := by
    simp only [Interval.Expr.eval, Interval.UnaryOp.eval, Interval.BinaryOp.eval]
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  unfold encloseExp at h
  split_ifs at h with hnegative
  · have hcontains := contains_of_encloseInverse hmagnitude h
    rwa [abs_of_neg hnegative, Rat.cast_neg, Real.exp_neg, inv_inv] at hcontains
  · have hcontains := contains_of_enclose hmagnitude h
    rwa [abs_of_nonneg (not_lt.mp hnegative)] at hcontains

/--
An enclosure from the exponential contains the function: for a real function `value` that is
`g (exp t)` with `g` the real form of `hyperbolicOf function`, increasing from one on, and that
is odd or even as `odd` says.
-/
private theorem contains_encloseHyperbolic {f : Format} {function : Function} {odd : Bool}
    {q : ℚ} {interval : RationalInterval}
    (h : encloseHyperbolic f function odd q = some interval) (g value : ℝ → ℝ)
    (hcast : ∀ e : ℚ, ((hyperbolicOf function e : ℚ) : ℝ) = g e)
    (hmono : ∀ a b : ℝ, 1 ≤ a → a ≤ b → g a ≤ g b)
    (hvalue : ∀ t : ℝ, value t = g (Real.exp t))
    (hparity : ∀ t : ℝ, value (-t) = if odd = true then -value t else value t) :
    interval.Contains (value q) := by
  unfold encloseHyperbolic at h
  obtain ⟨found, hfound, hrest⟩ := Option.bind_eq_some_iff.mp h
  have hexp := contains_encloseExp hfound
  split_ifs at hrest with hlow hnegative
  · -- An odd function at a negative operand.
    cases Option.some.inj hrest
    have hone : (1 : ℝ) ≤ found.lo := by exact_mod_cast hlow
    have hlower := hmono _ _ hone hexp.1
    have hupper := hmono _ _ (hone.trans hexp.1) hexp.2
    have hq : (q : ℝ) = -((|q| : ℚ) : ℝ) := by
      rw [abs_of_neg hnegative.2]
      push_cast
      ring
    rw [hq, hparity, ite_eq_left hnegative.1, hvalue]
    constructor
    · change ((-hyperbolicOf function found.hi : ℚ) : ℝ) ≤ _
      rw [Rat.cast_neg, hcast]
      linarith
    · change _ ≤ ((-hyperbolicOf function found.lo : ℚ) : ℝ)
      rw [Rat.cast_neg, hcast]
      linarith
  · cases Option.some.inj hrest
    have hone : (1 : ℝ) ≤ found.lo := by exact_mod_cast hlow
    have hlower := hmono _ _ hone hexp.1
    have hupper := hmono _ _ (hone.trans hexp.1) hexp.2
    have hq : value q = value ((|q| : ℚ) : ℝ) := by
      rcases lt_or_ge q 0 with hneg | hnonneg
      · have hodd : ¬odd = true := fun hodd => hnegative ⟨hodd, hneg⟩
        have hcastq : (q : ℝ) = -((|q| : ℚ) : ℝ) := by
          rw [abs_of_neg hneg]
          push_cast
          ring
        rw [hcastq, hparity, ite_eq_right hodd]
      · rw [abs_of_nonneg hnonneg]
    rw [hq, hvalue]
    exact ⟨by rw [hcast]; exact hlower, by rw [hcast]; exact hupper⟩

/-- `quarterSine turns` denotes the sine of its variable plus `turns` quarter turns. -/
theorem eval_quarterSine (turns : ℤ) (values : ℕ → ℝ) :
    (quarterSine turns).eval values = Real.sin (values 0 + turns * (Real.pi / 2)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, turns % 4 = m := ⟨(turns % 4).toNat, by omega⟩
  have hm4 : m < 4 := by omega
  have hturns : values 0 + (turns : ℝ) * (Real.pi / 2) =
      values 0 + (m : ℝ) * (Real.pi / 2) + ((turns / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
    have h : (turns : ℝ) = (m : ℝ) + 4 * ((turns / 4 : ℤ) : ℝ) := by
      have := Int.emod_add_mul_ediv turns 4
      rw [hm] at this
      exact_mod_cast this.symm
    rw [h]
    ring
  rw [hturns, Real.sin_add_int_mul_two_pi]
  unfold quarterSine
  rw [hm, Int.toNat_natCast]
  interval_cases m
  · simp [Interval.Expr.eval, Interval.UnaryOp.eval]
  · simp [Interval.Expr.eval, Interval.UnaryOp.eval, Real.sin_add_pi_div_two]
  · simp only [Interval.Expr.eval, Interval.UnaryOp.eval]
    rw [show values 0 + ((2 : ℕ) : ℝ) * (Real.pi / 2) = values 0 + Real.pi by push_cast; ring,
      Real.sin_add_pi]
  · simp only [Interval.Expr.eval, Interval.UnaryOp.eval]
    rw [show values 0 + ((3 : ℕ) : ℝ) * (Real.pi / 2) = values 0 + Real.pi + Real.pi / 2 by
      push_cast; ring, Real.sin_add_pi_div_two, Real.cos_add_pi]

/-- The expressions of `turnedExpr` denote their function at the variable plus `turns` quarter
turns. -/
theorem eval_turnedExpr {function : Function} {expression : ℤ → Interval.Expr}
    (h : turnedExpr function = some expression) (turns : ℤ) (x : ℝ) :
    (expression turns).eval (fun _ => x) = function.real (x + turns * (Real.pi / 2)) := by
  have hcos (turns : ℤ) : (quarterSine (turns + 1)).eval (fun _ => x) =
      Real.cos (x + turns * (Real.pi / 2)) := by
    rw [eval_quarterSine, ← Real.sin_add_pi_div_two]
    push_cast
    ring_nf
  cases function <;> simp only [turnedExpr, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · simp [eval_quarterSine, Function.real]
  · simpa [Function.real] using hcos turns
  · simp only [Interval.Expr.eval, Interval.BinaryOp.eval, Function.real]
    rw [eval_quarterSine, hcos, Real.tan_eq_sin_div_cos]

/-- The interval between `q - turns * h` and `q - turns * (h + 2 / 2 ^ precision)`, for the lower
bound `h = halfPiLower precision / 2 ^ precision` of `π / 2`, contains `q - turns * π / 2`. -/
private theorem contains_remainder (q : ℚ) (turns : ℤ) (precision : ℕ) :
    RationalInterval.Contains
      ⟨min (q - turns * ((Enclosure.Constants.halfPiLower precision : ℚ) / 2 ^ precision))
        (q - turns * ((Enclosure.Constants.halfPiLower precision : ℚ) / 2 ^ precision +
          2 / 2 ^ precision)),
      max (q - turns * ((Enclosure.Constants.halfPiLower precision : ℚ) / 2 ^ precision))
        (q - turns * ((Enclosure.Constants.halfPiLower precision : ℚ) / 2 ^ precision +
          2 / 2 ^ precision))⟩
      ((q : ℝ) - turns * (Real.pi / 2)) := by
  obtain ⟨hlo, hhi⟩ := Enclosure.Constants.halfPiLower_spec precision
  have hscale : (0 : ℝ) < 2 ^ precision := by positivity
  set H : ℝ := (Enclosure.Constants.halfPiLower precision : ℝ)
  have hl : H / 2 ^ precision ≤ Real.pi / 2 := by rw [div_le_iff₀ hscale]; exact hlo
  have hu : Real.pi / 2 ≤ H / 2 ^ precision + 2 / 2 ^ precision := by
    rw [← add_div, le_div_iff₀ hscale]; exact hhi.le
  constructor
  · push_cast
    rcases le_total 0 (turns : ℝ) with ht | ht
    · exact min_le_of_right_le (by nlinarith)
    · exact min_le_of_left_le (by nlinarith)
  · push_cast
    rcases le_total 0 (turns : ℝ) with ht | ht
    · exact le_max_of_le_left (by nlinarith)
    · exact le_max_of_le_right (by nlinarith)

/-- An enclosure from the remainder of `q` modulo `π / 2` contains a number that the expression
denotes at the remainder `q - turns * π / 2` for every count `turns` of quarter turns. -/
theorem contains_encloseTurnedAt {q : ℚ} {expression : ℤ → Interval.Expr} {target : ℝ}
    (htarget : ∀ turns : ℤ,
      (expression turns).eval (fun _ => (q : ℝ) - turns * (Real.pi / 2)) = target)
    {bits : ℕ} {interval : RationalInterval}
    (h : encloseTurnedAt q expression bits = some interval) : interval.Contains target := by
  unfold encloseTurnedAt at h
  refine contains_of_encloseAt (htarget _) (fun i I hI => ?_) h
  cases i with
  | zero =>
      cases Option.some.inj hI
      exact contains_remainder q _ _
  | succ i => simp at hI

/-- The enclosure of `sin q`, `cos q` or `tan q` from the remainder of `q` modulo `π / 2`
contains the function, for every rational `q`. -/
theorem contains_encloseTurned {f : Format} {function : Function} {q : ℚ}
    {interval : RationalInterval} (h : encloseTurned f function q = some interval) :
    interval.Contains (function.real q) := by
  obtain ⟨expression, hexpression, hrefine⟩ := Option.bind_eq_some_iff.mp h
  refine contains_of_refine (fun _ _ hfound =>
    contains_encloseTurnedAt (fun turns => ?_) hfound) hrefine
  rw [eval_turnedExpr hexpression, sub_add_cancel]

/-- A datum with an exact value is finite, and that value is the value of its fields. -/
private theorem eq_finite_of_toRat? {x : Datum} {q : ℚ} (hx : x.toRat? = some q) :
    ∃ negative coefficient quantum, x = .finite negative coefficient quantum ∧
      Datum.finiteValue negative coefficient quantum = q := by
  cases x with
  | finite negative coefficient quantum =>
      rw [Datum.toRat?_eq] at hx
      exact ⟨negative, coefficient, quantum, rfl, Option.some.inj hx⟩
  | infinity negative => simp [Datum.toRat?] at hx
  | nan negative signaling payload => simp [Datum.toRat?] at hx

/-- A finite zero has the exact value zero. -/
private theorem finiteValue_of_isZero {negative : Bool} {coefficient : ℕ} {quantum : ℤ}
    (hzero : (Datum.finite negative coefficient quantum).isZero = true) :
    Datum.finiteValue negative coefficient quantum = 0 := by
  have hc : coefficient = 0 := by simpa [Datum.isZero] using hzero
  simp [Datum.finiteValue, hc]

/-- The enclosure of a member of `Function` at a finite operand in its domain contains the
real function. -/
theorem contains_enclosure {f : Format} {function : Function} {negative : Bool} {q : ℚ}
    (hdomain : function.Domain q) {interval : RationalInterval}
    (h : enclosure f function (.finite negative q) () = some interval) :
    interval.Contains (function.real q) := by
  have hpower (base : ℚ) (hbase : 0 < base) {found : RationalInterval}
      (hfound : enclosePower f base q = some found) :
      found.Contains ((base : ℝ) ^ (q : ℝ)) := contains_enclosePower hbase hfound
  have hminusOne (base : ℚ) (hbase : 0 < base)
      (hfound : (enclosePower f base q).map (shift (-1)) = some interval) :
      interval.Contains ((base : ℝ) ^ (q : ℝ) - 1) := by
    obtain ⟨found, hpowerFound, rfl⟩ := Option.map_eq_some_iff.mp hfound
    have hshift := contains_shift (hpower base hbase hpowerFound) (-1)
    simpa [sub_eq_add_neg] using hshift
  have hinv (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) : 1 / b ≤ 1 / a :=
    one_div_le_one_div_of_le (by linarith) hab
  have hsinh : ∀ {found : RationalInterval},
      encloseHyperbolic f .sinh true q = some found → found.Contains (Real.sinh q) := by
    intro found hfound
    refine contains_encloseHyperbolic hfound (fun e => (e - 1 / e) / 2) Real.sinh
      (fun e => by simp only [hyperbolicOf]; push_cast; ring) (fun a b ha hab => ?_)
      (fun t => ?_) (fun t => ?_)
    · have := hinv a b ha hab
      linarith
    · rw [Real.sinh_eq, Real.exp_neg, one_div]
    · simp [Real.sinh_neg]
  have hcosh : ∀ {found : RationalInterval},
      encloseHyperbolic f .cosh false q = some found → found.Contains (Real.cosh q) := by
    intro found hfound
    refine contains_encloseHyperbolic hfound (fun e => (e + 1 / e) / 2) Real.cosh
      (fun e => by simp only [hyperbolicOf]; push_cast; ring) (fun a b ha hab => ?_)
      (fun t => ?_) (fun t => ?_)
    · have : 0 < a := by linarith
      have : 0 < b := by linarith
      have hdiff : 1 / a - 1 / b = (b - a) / (a * b) := by
        field_simp
      have hbound : (b - a) / (a * b) ≤ b - a :=
        div_le_self (by linarith) (by nlinarith)
      linarith
    · rw [Real.cosh_eq, Real.exp_neg, one_div]
    · simp [Real.cosh_neg]
  have htanh : ∀ {found : RationalInterval},
      encloseHyperbolic f .tanh true q = some found → found.Contains (Real.tanh q) := by
    intro found hfound
    refine contains_encloseHyperbolic hfound (fun e => (e ^ 2 - 1) / (e ^ 2 + 1)) Real.tanh
      (fun e => by simp only [hyperbolicOf]; push_cast; ring) (fun a b ha hab => ?_)
      (fun t => ?_) (fun t => ?_)
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · have := Real.exp_pos t
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
      field_simp
    · simp [Real.tanh_neg]
  simp only [enclosure] at h
  split_ifs at h
  · split at h
    · simpa [Function.real] using hpower 2 (by norm_num) h
    · simpa [Function.real] using hpower 10 (by norm_num) h
    · exact contains_of_enclose (Function.exp2m1.eval_expr trivial _) h
    · exact contains_of_enclose (Function.exp10m1.eval_expr trivial _) h
    · exact contains_of_enclose (Function.sinh.eval_expr trivial _) h
    · exact contains_of_enclose (Function.cosh.eval_expr trivial _) h
    · exact contains_of_enclose (Function.tanh.eval_expr trivial _) h
    · exact contains_of_enclose (function.eval_expr hdomain _) h
  · split at h
    · simpa [Function.real] using hpower 2 (by norm_num) h
    · simpa [Function.real] using hpower 10 (by norm_num) h
    · simpa [Function.real] using hminusOne 2 (by norm_num) h
    · simpa [Function.real] using hminusOne 10 (by norm_num) h
    · exact hsinh h
    · exact hcosh h
    · exact htanh h
    · exact contains_of_enclose (function.eval_expr hdomain _) h
  · exact contains_encloseTurned h

/-- The enclosure of a logarithm contains it. -/
private theorem contains_logEnclosure {f : Format} {offset : ℚ} {negative : Bool} {q : ℚ}
    {interval : RationalInterval}
    (h : logEnclosure f offset (.finite negative q) () = some interval) :
    interval.Contains (Real.log ((q : ℝ) + (offset : ℝ))) := by
  simp only [logEnclosure] at h
  split_ifs at h
  apply contains_of_enclose _ h
  simpa only [Rat.cast_add] using Directed.eval_logExpr (q + offset) (fun _ => 0)

/-- Each successful unary enclosure at a finite argument in the domain contains the target. -/
theorem contains_unaryEnclosure {f : Format} {function : UnaryFunction} {negative : Bool} {q : ℚ}
    (hdomain : function.Domain q) {interval : RationalInterval}
    (h : unaryEnclosure f function (.finite negative q) () = some interval) :
    interval.Contains (function.real q) := by
  cases function with
  | recommended member =>
    exact contains_enclosure (function := member) (negative := negative) hdomain h
  | exp =>
    simp only [unaryEnclosure, expEnclosure, ↓reduceIte] at h
    split_ifs at h
    exact contains_encloseExp h
  | expm1 =>
    simp only [unaryEnclosure, expEnclosure, Bool.true_eq_false, ↓reduceIte] at h
    split_ifs at h
    · exact contains_of_enclose (Directed.eval_expExpr true _ _) h
    · obtain ⟨found, hfound, rfl⟩ := Option.map_eq_some_iff.mp h
      simpa [UnaryFunction.real, sub_eq_add_neg] using
        contains_shift (contains_encloseExp hfound) (-1)
  | log =>
    simpa only [UnaryFunction.real, Rat.cast_zero, add_zero] using
      contains_logEnclosure (offset := 0) (negative := negative) h
  | logp1 =>
    simpa only [UnaryFunction.real, Rat.cast_one, add_comm (1 : ℝ)] using
      contains_logEnclosure (offset := 1) (negative := negative) h

/-- The rule of the exact value one is rounded as the real number one. -/
private theorem deliver_one_roundsTo (f : Format) (mode : RoundingMode) (preferred : ℤ) :
    RoundsTo f mode preferred 1 false
      (deliver f mode preferred (fun _ => none) (Rule.rational 1)) := by
  have h := deliver_roundsTo f mode preferred
    (BinaryInterchange.Model.ComparisonRounding.Rule.locates_rational 1) (by norm_num)
    (enclosure := fun _ => none) (fun _ h => absurd h (by simp))
  simp only [Rat.cast_one] at h
  rwa [decide_eq_false (by norm_num : ¬(1 : ℝ) < 0)] at h

/--
**The decimal unary functions are correctly rounded in every
direction.** For every decimal format, a member of `UnaryFunction`, a finite operand whose exact
value `q` is in the function's domain with a real value that is not zero, and each rounding
direction `mode`, the outcome meets the contract `RoundsTo` for the real function at `q`, an
exact result at the member of its cohort whose quantum exponent is closest to `0`.
-/
theorem applyUnary_roundsTo (f : Format) (function : UnaryFunction) (mode : RoundingMode)
    {x : Datum} {q : ℚ} (hx : x.toRat? = some q) (hdomain : function.Domain q)
    (hne : function.real q ≠ 0) :
    RoundsTo f mode 0 (function.real q) (decide (function.real q < 0))
      (applyUnary f function mode x) := by
  obtain ⟨negative, coefficient, quantum, rfl, rfl⟩ := eq_finite_of_toRat? hx
  unfold applyUnary
  rw [unary_finite]
  exact deliver_roundsTo f mode 0 (function.locates _ _ hdomain) hne fun interval h =>
    contains_unaryEnclosure hdomain h

/-- At a zero operand, the rule of a function that is zero at zero is the zero of the
operand's sign. -/
private theorem rule_zero {function : UnaryFunction} (hvanish : function.vanishesAtZero = true)
    (levels : ℕ) (negative : Bool) :
    function.rule levels (.finite negative 0) = .zero negative := by
  cases function with
  | recommended member =>
      cases member <;> simp_all [UnaryFunction.vanishesAtZero, Function.vanishesAtZero,
        UnaryFunction.rule, Function.rule, Function.exponentialMinusOne, Function.logarithm,
        Function.onUnitInterval, Rule.oddAt]
  | exp | log => simp [UnaryFunction.vanishesAtZero] at hvanish
  | expm1 => simp [UnaryFunction.rule, Directed.expm1Rule, Rule.oddAt]
  | logp1 => simp [UnaryFunction.rule, Directed.logRule]

/-- A zero operand of a function that is zero at zero gives the zero of its sign at the quantum
exponent `0` brought into the range of the format, without a flag, whatever the quantum exponent
of the operand. -/
theorem applyUnary_zero (f : Format) (function : UnaryFunction) (mode : RoundingMode)
    (negative : Bool) (quantum : ℤ) (hvanish : function.vanishesAtZero = true) :
    applyUnary f function mode (.finite negative 0 quantum) =
      { value := .finite negative 0 (max f.minQuantum (min 0 f.maxQuantum)) } := by
  have hvalue : Datum.finiteValue negative 0 quantum = 0 := by simp [Datum.finiteValue]
  rw [applyUnary, unary_finite, hvalue, rule_zero hvanish]
  simp only [deliver, preferredCohort_zero]

/--
**The decimal recommended functions of one argument are correctly rounded in every
direction.** For every decimal format, a member of `Function`, a finite operand whose exact
value `q` is in the function's domain with a real value that is not zero, and each rounding
direction `mode`, the outcome meets the contract `RoundsTo` for the real function at `q`, an
exact result at the member of its cohort whose quantum exponent is closest to `0`.
-/
theorem apply_roundsTo (f : Format) (function : Function) (mode : RoundingMode) {x : Datum}
    {q : ℚ} (hx : x.toRat? = some q) (hdomain : function.Domain q)
    (hne : function.real q ≠ 0) :
    RoundsTo f mode 0 (function.real q) (decide (function.real q < 0))
      (apply f function mode x) :=
  applyUnary_roundsTo f (.recommended function) mode hx hdomain hne

/-- A zero operand of a function that is zero at zero gives the zero of its sign at the quantum
exponent `0` brought into the range of the format, without a flag, whatever the quantum exponent
of the operand. -/
theorem apply_zero (f : Format) (function : Function) (mode : RoundingMode) (negative : Bool)
    (quantum : ℤ) (hvanish : function.vanishesAtZero = true) :
    apply f function mode (.finite negative 0 quantum) =
      { value := .finite negative 0 (max f.minQuantum (min 0 f.maxQuantum)) } :=
  applyUnary_zero f (.recommended function) mode negative quantum hvanish

/-! ## `exp`, `expm1`, `log` and `logp1` -/

/-- **Decimal `exp` is correctly rounded in every direction**, an exact result at the quantum
exponent closest to `0`. -/
theorem exp_roundsTo (f : Format) (mode : RoundingMode) {x : Datum} {q : ℚ}
    (hx : x.toRat? = some q) : RoundsTo f mode 0 (Real.exp q) false (exp f mode x) := by
  have h := applyUnary_roundsTo f .exp mode hx trivial (Real.exp_pos _).ne'
  change RoundsTo f mode 0 (Real.exp q) (decide (Real.exp q < 0)) (exp f mode x) at h
  rwa [decide_eq_false (not_lt.mpr (Real.exp_pos (q : ℝ)).le)] at h

/-- **Decimal `expm1` is correctly rounded in every direction**, at a nonzero operand. -/
theorem expm1_roundsTo (f : Format) (mode : RoundingMode) {x : Datum} {q : ℚ}
    (hx : x.toRat? = some q) (hne : q ≠ 0) :
    RoundsTo f mode 0 (Real.exp q - 1) (decide (Real.exp q - 1 < 0)) (expm1 f mode x) :=
  applyUnary_roundsTo f .expm1 mode hx trivial (Directed.exp_sub_one_ne_zero hne)

/-- **Decimal `log` is correctly rounded in every direction**, at a positive operand other
than 1. -/
theorem log_roundsTo (f : Format) (mode : RoundingMode) {x : Datum} {q : ℚ}
    (hx : x.toRat? = some q) (hpos : 0 < q) (hne : q ≠ 1) :
    RoundsTo f mode 0 (Real.log q) (decide (Real.log q < 0)) (log f mode x) :=
  applyUnary_roundsTo f .log mode hx hpos (Directed.log_cast_ne_zero hpos hne)

/-- **Decimal `logp1` is correctly rounded in every direction**, at a nonzero operand
above -1. -/
theorem logp1_roundsTo (f : Format) (mode : RoundingMode) {x : Datum} {q : ℚ}
    (hx : x.toRat? = some q) (hdomain : -1 < q) (hne : q ≠ 0) :
    RoundsTo f mode 0 (Real.log ((q : ℝ) + 1)) (decide (Real.log ((q : ℝ) + 1) < 0))
      (logp1 f mode x) :=
  applyUnary_roundsTo f .logp1 mode hx hdomain (Directed.log_cast_add_one_ne_zero hdomain hne)

/-! ## Functions of two arguments -/

/-- A product `w × 10 ^ e` beyond `|minQuantum| + |maxQuantum|` in magnitude has its floor
brought into the quantum range at an end of the range: the largest quantum exponent when `w` is
positive and the least one otherwise. -/
private theorem clamp_floor_of_bound_lt (f : Format) {w : ℚ} {e : ℤ}
    (hv : ((f.minQuantum.natAbs + f.maxQuantum.natAbs : ℕ) : ℚ) < |w * (10 : ℚ) ^ e|) :
    max f.minQuantum (min ⌊w * (10 : ℚ) ^ e⌋ f.maxQuantum) =
      if 0 < w then f.maxQuantum else f.minQuantum := by
  have hpow : (0 : ℚ) < (10 : ℚ) ^ e := zpow_pos (by norm_num) e
  have hmax : (f.maxQuantum : ℚ) ≤ ((f.minQuantum.natAbs + f.maxQuantum.natAbs : ℕ) : ℚ) := by
    have h := (Int.cast_le (R := ℚ)).mpr
      (show f.maxQuantum ≤ ((f.minQuantum.natAbs + f.maxQuantum.natAbs : ℕ) : ℤ) by omega)
    rwa [Int.cast_natCast] at h
  have hmin : -((f.minQuantum.natAbs + f.maxQuantum.natAbs : ℕ) : ℚ) ≤ (f.minQuantum : ℚ) := by
    have h := (Int.cast_le (R := ℚ)).mpr
      (show -((f.minQuantum.natAbs + f.maxQuantum.natAbs : ℕ) : ℤ) ≤ f.minQuantum by omega)
    rwa [Int.cast_neg, Int.cast_natCast] at h
  have hrange := f.minQuantum_le_maxQuantum
  split_ifs with hpos
  · rw [abs_of_pos (mul_pos hpos hpow)] at hv
    have hfloor : f.maxQuantum ≤ ⌊w * (10 : ℚ) ^ e⌋ := Int.le_floor.mpr (by linarith)
    omega
  · have hnonpos : w * (10 : ℚ) ^ e ≤ 0 := by nlinarith [not_lt.mp hpos]
    rw [abs_of_nonpos hnonpos] at hv
    have hfloor : ⌊w * (10 : ℚ) ^ e⌋ < f.minQuantum := Int.floor_lt.mpr (by linarith)
    omega

/-- A product `w × 10 ^ e` of magnitude below one has the floor `0` when `w` is not negative and
`-1` when it is. -/
private theorem floor_of_abs_lt_one {w : ℚ} {e : ℤ} (hv : |w * (10 : ℚ) ^ e| < 1) :
    ⌊w * (10 : ℚ) ^ e⌋ = if 0 ≤ w then 0 else -1 := by
  have hpow : (0 : ℚ) < (10 : ℚ) ^ e := zpow_pos (by norm_num) e
  rw [abs_lt] at hv
  split_ifs with hsign
  · rw [Int.floor_eq_iff]
    push_cast
    exact ⟨mul_nonneg hsign hpow.le, by linarith⟩
  · have hneg : w * (10 : ℚ) ^ e < 0 := mul_neg_of_neg_of_pos (not_le.mp hsign) hpow
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith

/--
`powerPreferred` of finite operands is `⌊y × Q(x)⌋` brought into the quantum range of the format,
for every format and all finite `x` and `y`: the exponent of `y` bounded by `powerExponent` gives
the floor that the range reads.
-/
theorem powerPreferred_finite (f : Format) (sx sy : Bool) (cx cy : ℕ) (qx qy : ℤ) :
    powerPreferred f (.finite sx cx qx) (.finite sy cy qy) =
      max f.minQuantum (min ⌊Datum.finiteValue sy cy qy * qx⌋ f.maxQuantum) := by
  -- The product is `w × 10 ^ e` for the integer `w = ± cy × qx`, of magnitude `m = cy × |qx|`.
  set m : ℕ := cy * qx.natAbs with hm
  set w : ℚ := (if sy then -1 else 1) * cy * qx with hw
  have hvalue (e : ℤ) : Datum.finiteValue sy cy e * qx = w * (10 : ℚ) ^ e := by
    simp only [Datum.finiteValue, hw]
    ring
  have habs : |w| = (m : ℚ) := by
    rw [hw, hm, abs_mul, abs_mul, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
    cases sy <;> simp
  have habsPower (e : ℤ) : |w * (10 : ℚ) ^ e| = (m : ℚ) * (10 : ℚ) ^ e := by
    rw [abs_mul, habs, abs_of_pos (zpow_pos (by norm_num) e)]
  simp only [powerPreferred, powerExponent, ← hm, hvalue]
  split_ifs with hzero
  · have hw0 : w = 0 := by rw [← abs_eq_zero, habs, hzero, Nat.cast_zero]
    simp [hw0]
  · have hone : (1 : ℚ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hzero
    set B : ℕ := f.minQuantum.natAbs + f.maxQuantum.natAbs
    set E : ℕ := B.log2 + 1
    set D : ℕ := m.log2 + 1
    have hB : (B : ℚ) < (10 : ℚ) ^ (E : ℤ) := by
      rw [zpow_natCast]
      calc (B : ℚ) < (2 : ℚ) ^ E := by exact_mod_cast Nat.lt_log2_self
        _ ≤ (10 : ℚ) ^ E := pow_le_pow_left₀ (by norm_num) (by norm_num) E
    have hmD : (m : ℚ) < (10 : ℚ) ^ (D : ℤ) := by
      rw [zpow_natCast]
      calc (m : ℚ) < (2 : ℚ) ^ D := by exact_mod_cast Nat.lt_log2_self
        _ ≤ (10 : ℚ) ^ D := pow_le_pow_left₀ (by norm_num) (by norm_num) D
    -- From the exponent `E` on, the product is beyond every quantum exponent.
    have hbeyond {e : ℤ} (he : (E : ℤ) ≤ e) : (B : ℚ) < |w * (10 : ℚ) ^ e| := by
      rw [habsPower]
      calc (B : ℚ) < (10 : ℚ) ^ (E : ℤ) := hB
        _ ≤ (10 : ℚ) ^ e := zpow_le_zpow_right₀ (by norm_num) he
        _ ≤ (m : ℚ) * (10 : ℚ) ^ e := le_mul_of_one_le_left (zpow_pos (by norm_num) e).le hone
    -- From the exponent `-D` down, the product has a magnitude below one.
    have hbelow {e : ℤ} (he : e ≤ -(D : ℤ)) : |w * (10 : ℚ) ^ e| < 1 := by
      rw [habsPower]
      calc (m : ℚ) * (10 : ℚ) ^ e ≤ (m : ℚ) * (10 : ℚ) ^ (-(D : ℤ)) :=
            mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) he) (Nat.cast_nonneg m)
        _ < 1 := by
          rw [zpow_neg, ← div_eq_mul_inv, div_lt_one (zpow_pos (by norm_num) _)]
          exact hmD
    by_cases hhigh : (E : ℤ) < qy
    · rw [show max (-(D : ℤ)) (min (E : ℤ) qy) = E by omega,
        clamp_floor_of_bound_lt f (hbeyond le_rfl), clamp_floor_of_bound_lt f (hbeyond hhigh.le)]
    · by_cases hlow : qy < -(D : ℤ)
      · rw [show max (-(D : ℤ)) (min (E : ℤ) qy) = -(D : ℤ) by omega,
          floor_of_abs_lt_one (hbelow le_rfl), floor_of_abs_lt_one (hbelow hlow.le)]
      · rw [show max (-(D : ℤ)) (min (E : ℤ) qy) = qy by omega]

/-- The enclosure of a power at finite operands with a positive base contains it. -/
private theorem contains_powerEnclosure {f : Format} {negative negative' : Bool} {p q : ℚ}
    (hp : 0 < p) {interval : RationalInterval}
    (h : powerEnclosure f (.finite negative p) (.finite negative' q) () = some interval) :
    interval.Contains ((p : ℝ) ^ (q : ℝ)) := by
  simp only [powerEnclosure, hp, ↓reduceIte] at h
  exact contains_enclosePower hp h

/-- **Decimal `powr` is correctly rounded in every direction**, at a finite positive base and
a finite exponent, an exact result at the quantum exponent closest to `powerPreferred f x y`. -/
theorem powr_roundsTo (f : Format) (mode : RoundingMode) {x y : Datum} {p q : ℚ}
    (hx : x.toRat? = some p) (hy : y.toRat? = some q) (hp : 0 < p) :
    RoundsTo f mode (powerPreferred f x y) ((p : ℝ) ^ (q : ℝ)) false (powr f mode x y) := by
  obtain ⟨negative, coefficient, quantum, rfl, rfl⟩ := eq_finite_of_toRat? hx
  obtain ⟨negative', coefficient', quantum', rfl, rfl⟩ := eq_finite_of_toRat? hy
  have hpos : (0 : ℝ) < ((Datum.finiteValue negative coefficient quantum : ℚ) : ℝ) ^
      ((Datum.finiteValue negative' coefficient' quantum' : ℚ) : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hp) _
  simp only [powr]
  rw [binary_finite]
  have h := deliver_roundsTo f mode
    (powerPreferred f (.finite negative coefficient quantum)
      (.finite negative' coefficient' quantum'))
    (CorrectlyRounded.locates_powr negative negative' hp) hpos.ne'
    (enclosure := powerEnclosure f (.finite negative _) (.finite negative' _))
    fun interval h => contains_powerEnclosure hp h
  rwa [decide_eq_false (not_lt.mpr hpos.le)] at h

/-- **Decimal `pow` of a positive base is correctly rounded in every direction**, at a finite
positive base and a finite exponent, an exact result at the quantum exponent closest to
`powerPreferred f x y`. -/
theorem pow_roundsTo_of_pos (f : Format) (mode : RoundingMode) {x y : Datum} {p q : ℚ}
    (hx : x.toRat? = some p) (hy : y.toRat? = some q) (hp : 0 < p) :
    RoundsTo f mode (powerPreferred f x y) ((p : ℝ) ^ (q : ℝ)) false (pow f mode x y) := by
  unfold pow
  split_ifs with hspecial
  · have hone : (p : ℝ) ^ (q : ℝ) = 1 := by
      rcases hspecial with ⟨hzero, -⟩ | ⟨hone, -⟩
      · obtain ⟨negative', coefficient', quantum', rfl, rfl⟩ := eq_finite_of_toRat? hy
        simp [finiteValue_of_isZero hzero]
      · simp [Option.some.inj (hx.symm.trans hone)]
    rw [hone]
    exact deliver_one_roundsTo f mode _
  · obtain ⟨negative, coefficient, quantum, rfl, rfl⟩ := eq_finite_of_toRat? hx
    obtain ⟨negative', coefficient', quantum', rfl, rfl⟩ := eq_finite_of_toRat? hy
    have hpos : (0 : ℝ) < ((Datum.finiteValue negative coefficient quantum : ℚ) : ℝ) ^
        ((Datum.finiteValue negative' coefficient' quantum' : ℚ) : ℝ) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hp) _
    rw [binary_finite]
    have h := deliver_roundsTo f mode
      (powerPreferred f (.finite negative coefficient quantum)
        (.finite negative' coefficient' quantum'))
      (CorrectlyRounded.locates_pow_of_pos negative negative' hp _) hpos.ne'
      (enclosure := powerEnclosure f (.finite negative _) (.finite negative' _))
      fun interval h => contains_powerEnclosure hp h
    rwa [decide_eq_false (not_lt.mpr hpos.le)] at h

/-- **Decimal `pow` of a negative base and an integral exponent is correctly rounded in every
direction**, an exact result at the quantum exponent closest to `powerPreferred f x y`. -/
theorem pow_roundsTo_of_neg (f : Format) (mode : RoundingMode) {x y : Datum} {p : ℚ} {n : ℤ}
    (hx : x.toRat? = some p) (hy : y.toRat? = some (n : ℚ)) (hp : p < 0) :
    RoundsTo f mode (powerPreferred f x y) ((p : ℝ) ^ n) (decide ((p : ℝ) ^ n < 0))
      (pow f mode x y) := by
  have hbase : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne
  have hne : (p : ℝ) ^ n ≠ 0 := zpow_ne_zero n hbase
  unfold pow
  split_ifs with hspecial
  · have hone : (p : ℝ) ^ n = 1 := by
      rcases hspecial with ⟨hzero, -⟩ | ⟨hone, -⟩
      · obtain ⟨negative', coefficient', quantum', rfl, hvalue⟩ := eq_finite_of_toRat? hy
        have hn : n = 0 := by
          rw [finiteValue_of_isZero hzero] at hvalue
          exact_mod_cast hvalue.symm
        simp [hn]
      · have : p = 1 := Option.some.inj (hx.symm.trans hone)
        linarith
    rw [hone, decide_eq_false (by norm_num)]
    exact deliver_one_roundsTo f mode _
  · obtain ⟨negative, coefficient, quantum, rfl, hbaseValue⟩ := eq_finite_of_toRat? hx
    obtain ⟨negative', coefficient', quantum', rfl, hvalue⟩ := eq_finite_of_toRat? hy
    rw [binary_finite, hbaseValue, hvalue]
    refine deliver_roundsTo f mode _
      (CorrectlyRounded.locates_pow_of_neg negative negative' hp n) hne fun interval h => ?_
    simp only [powerEnclosure, not_lt.mpr hp.le, ↓reduceIte, Rat.den_intCast,
      Rat.num_intCast] at h
    obtain ⟨found, hfound, rfl⟩ := Option.map_eq_some_iff.mp h
    have hcontains := contains_enclosePower (p := -p) (q := n) (by linarith) hfound
    have hpower : (((-p : ℚ)) : ℝ) ^ (((n : ℚ)) : ℝ) = (-(p : ℝ)) ^ n := by
      push_cast
      exact Real.rpow_intCast _ n
    rw [hpower] at hcontains
    by_cases hodd : n % 2 = 1
    · simp only [hodd, ↓reduceIte]
      rw [show (p : ℝ) ^ n = -((-(p : ℝ)) ^ n) by
        rw [(Int.odd_iff.mpr hodd).neg_zpow, _root_.neg_neg]]
      exact ⟨by push_cast; linarith [hcontains.2], by push_cast; linarith [hcontains.1]⟩
    · simp only [hodd, ↓reduceIte]
      rw [show (p : ℝ) ^ n = (-(p : ℝ)) ^ n by
        rw [(Int.not_odd_iff_even.mp (mt Int.odd_iff.mp hodd)).neg_zpow]]
      exact hcontains

/-- **Decimal `compound` is correctly rounded in every direction**, at a finite operand
above -1, an exact result at the quantum exponent closest to `compoundPreferred x n`. -/
theorem compound_roundsTo (f : Format) (mode : RoundingMode) {x : Datum} {q : ℚ}
    (hx : x.toRat? = some q) (hq : -1 < q) (n : ℤ) :
    RoundsTo f mode (compoundPreferred x n) ((1 + (q : ℝ)) ^ (n : ℝ)) false
      (compound f mode x n) := by
  obtain ⟨negative, coefficient, quantum, rfl, rfl⟩ := eq_finite_of_toRat? hx
  have hbase : (0 : ℝ) < 1 + ((Datum.finiteValue negative coefficient quantum : ℚ) : ℝ) := by
    have : (-1 : ℝ) < (Datum.finiteValue negative coefficient quantum : ℚ) := by
      exact_mod_cast hq
    linarith
  have hpos := Real.rpow_pos_of_pos hbase (n : ℝ)
  unfold compound
  rw [ite_eq_right (by simp [Datum.isNaN]), unary_finite]
  have h := deliver_roundsTo f mode (compoundPreferred (.finite negative coefficient quantum) n)
    (CorrectlyRounded.locates_compound negative hq n) hpos.ne'
    (enclosure := compoundEnclosure f n (.finite negative _)) fun interval h => by
      have hcontains := contains_enclosePower (p := 1 + Datum.finiteValue negative coefficient
        quantum) (q := n) (by linarith) h
      push_cast at hcontains
      exact hcontains
  rwa [decide_eq_false (not_lt.mpr hpos.le)] at h

/-- The enclosure of an angle contains it. -/
private theorem contains_angleEnclosure {f : Format} {halfTurns negative negative' : Bool}
    {qy qx : ℚ} {interval : RationalInterval}
    (h : angleEnclosure f halfTurns (.finite negative qy) (.finite negative' qx) () =
      some interval) :
    interval.Contains (if halfTurns then Complex.arg ⟨(qx : ℝ), (qy : ℝ)⟩ / Real.pi
      else Complex.arg ⟨(qx : ℝ), (qy : ℝ)⟩) := by
  simp only [angleEnclosure] at h
  split_ifs at h
  exact contains_of_enclose (CorrectlyRounded.eval_angleExpr halfTurns qx qy _) h

/-- **Decimal `atan2` is correctly rounded in every direction**, at finite operands with a
nonzero `y`: the angle of `x + i y`, an exact result at the quantum exponent closest to `0`. -/
theorem atan2_roundsTo (f : Format) (mode : RoundingMode) {y x : Datum} {qy qx : ℚ}
    (hy : y.toRat? = some qy) (hx : x.toRat? = some qx) (hne : qy ≠ 0) :
    RoundsTo f mode 0 (Complex.arg ⟨(qx : ℝ), (qy : ℝ)⟩)
      (decide (Complex.arg ⟨(qx : ℝ), (qy : ℝ)⟩ < 0)) (atan2 f mode y x) := by
  obtain ⟨negative, coefficient, quantum, rfl, rfl⟩ := eq_finite_of_toRat? hy
  obtain ⟨negative', coefficient', quantum', rfl, rfl⟩ := eq_finite_of_toRat? hx
  have harg : Complex.arg ⟨((Datum.finiteValue negative' coefficient' quantum' : ℚ) : ℝ),
      ((Datum.finiteValue negative coefficient quantum : ℚ) : ℝ)⟩ ≠ 0 := by
    intro h
    have him : ((Datum.finiteValue negative coefficient quantum : ℚ) : ℝ) = 0 :=
      (Complex.arg_eq_zero_iff.mp h).2
    exact hne (by exact_mod_cast him)
  unfold atan2
  rw [binary_finite]
  exact deliver_roundsTo f mode 0
    (CorrectlyRounded.locates_atan2 (levels f) negative negative' hne) harg
    fun interval h => contains_angleEnclosure (halfTurns := false) h

/-- **Decimal `atan2Pi` is correctly rounded in every direction**, at finite operands with a
nonzero `y`: the angle of `x + i y` divided by π, an exact result at the quantum exponent
closest to `0`. -/
theorem atan2Pi_roundsTo (f : Format) (mode : RoundingMode) {y x : Datum} {qy qx : ℚ}
    (hy : y.toRat? = some qy) (hx : x.toRat? = some qx) (hne : qy ≠ 0) :
    RoundsTo f mode 0 (Complex.arg ⟨(qx : ℝ), (qy : ℝ)⟩ / Real.pi)
      (decide (Complex.arg ⟨(qx : ℝ), (qy : ℝ)⟩ / Real.pi < 0)) (atan2Pi f mode y x) := by
  obtain ⟨negative, coefficient, quantum, rfl, rfl⟩ := eq_finite_of_toRat? hy
  obtain ⟨negative', coefficient', quantum', rfl, rfl⟩ := eq_finite_of_toRat? hx
  have harg : Complex.arg ⟨((Datum.finiteValue negative' coefficient' quantum' : ℚ) : ℝ),
      ((Datum.finiteValue negative coefficient quantum : ℚ) : ℝ)⟩ ≠ 0 := by
    intro h
    have him : ((Datum.finiteValue negative coefficient quantum : ℚ) : ℝ) = 0 :=
      (Complex.arg_eq_zero_iff.mp h).2
    exact hne (by exact_mod_cast him)
  unfold atan2Pi
  rw [binary_finite]
  exact deliver_roundsTo f mode 0
    (CorrectlyRounded.locates_atan2Pi (levels f) negative negative' hne)
    (div_ne_zero harg Real.pi_ne_zero) fun interval h =>
      contains_angleEnclosure (halfTurns := true) h

end FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.CorrectlyRounded
