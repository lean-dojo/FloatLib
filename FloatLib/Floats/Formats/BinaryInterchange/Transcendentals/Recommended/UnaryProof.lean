module

public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Recommended.Runtime
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Comparison.Underflow
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Enclosure.Proof
public import FloatLib.Numerics.Enclosure.Expression.BackendsProof
public import FloatLib.Floats.Formats.Posit.Logarithm.Proof
public import FloatLib.Numerics.Exact.RationalPower.Proof
public import FloatLib.Numerics.Exact.Hyperbolic.Proof
public import FloatLib.Numerics.Exact.Trigonometric.Proof
public import FloatLib.Numerics.Exact.Trigonometric.Pi.Proof
public import FloatLib.Numerics.Order.Comparison
public import FloatLib.Numerics.Exact.Elementary.Proof

/-!
# Correct rounding of unary transcendental functions

`UnaryFunction.apply_roundsTo` covers the recommended-function table and the natural `exp`, `expm1`,
`log` and `logp1`. At a finite operand in the domain, each member supplies a rule locating its real
target and a sound, signed nearest hint. All members then use the same proof for rounding and flags.
The directional contract requires a nonzero target; `UnaryFunction.isZero_apply` covers exact zero
in the domain, and `Function.cosPi_apply_of_den_eq_two` the half-integers that the domain of `cosPi`
leaves out. The nearest-value equation for a finite result and the extended-real enclosure require
an IEEE descriptor.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model.Transcendentals.CorrectlyRounded

open FloatLib.Numerics
open FloatLib.Numerics.TrigonometricComparison FloatLib.Numerics.HyperbolicComparison
open ComparisonRounding

variable {fmt : FloatFormat}

/-- The expression of π denotes π. -/
theorem eval_piExpr (env : Nat → ℝ) : piExpr.eval env = Real.pi := by
  simp [piExpr, Interval.Expr.eval, Interval.UnaryOp.eval, Interval.BinaryOp.eval,
    Real.arctan_one]
  ring

/-- The expression of a power with a positive base denotes the power. -/
theorem eval_powerExpr {base : ℚ} (hbase : 0 < base) (q : ℚ) (env : Nat → ℝ) :
    (powerExpr base q).eval env = (base : ℝ) ^ (q : ℝ) := by
  simp only [powerExpr, Interval.Expr.eval, Interval.UnaryOp.eval, Interval.BinaryOp.eval]
  rw [Real.rpow_def_of_pos (by exact_mod_cast hbase), mul_comm]

/-- The expression of a logarithm denotes the logarithm to that base. -/
theorem eval_logarithmExpr (base q : ℚ) (env : Nat → ℝ) :
    (logarithmExpr base q).eval env = Real.logb base q := by
  simp [logarithmExpr, Interval.Expr.eval, Interval.UnaryOp.eval, Interval.BinaryOp.eval,
    Real.logb]

/-- The enclosure that `settle` rounds contains the number that its expression denotes. -/
private theorem contains_of_eval? {expression : Interval.Expr} {target : ℝ}
    (htarget : expression.eval (fun _ => 0) = target) {config : Interval.Backend.Config}
    {bounds : Numerics.Interval ℤ}
    (hbounds : expression.eval? (Interval.Backend.binaryGridWith config
      (Interval.Backend.gridElementaryBounds? config)) (fun _ => none) = some bounds) :
    (Enclosure.BinaryGrid.toRationalInterval config.precision bounds).Contains target := by
  rw [Enclosure.BinaryGrid.contains_toRationalInterval, ← htarget]
  exact Interval.Expr.containsReal_eval? expression
    (Interval.Backend.binaryGridWith_sound config _
      (Interval.Backend.containsReal_gridElementaryBounds? config))
    (env := fun _ => none) (by simp) hbounds

/--
An enclosure that settles gives the correctly rounded value: for an expression that denotes
`target`, the value of `settle` is finite, denotes `roundAt fmt target`, and the ordering it
states is the ordering of that value and `target`.
-/
theorem settle_sound {expression : Interval.Expr} {target : ℝ}
    (htarget : expression.eval (fun _ => 0) = target) {config : Interval.Backend.Config}
    {found : Hint fmt} (h : settle fmt expression config = some found) :
    isFinite found.value = true ∧ toReal found.value = roundAt fmt target ∧
      ∀ ordering, found.ternary = some ordering → ordering = cmp (toReal found.value) target := by
  unfold settle at h
  split at h
  · exact absurd h (by simp)
  · next bounds hbounds =>
    have hcontains := contains_of_eval? htarget hbounds
    dsimp only at h
    split at h
    · exact absurd h (by simp)
    · next value hvalue =>
      cases Option.some.inj h
      have hfinite := Enclosure.isFinite_of_round?_eq_some hvalue
      refine ⟨hfinite, Enclosure.toReal_eq_roundAt_of_round?_eq_some hcontains hvalue, ?_⟩
      intro ordering hordering
      obtain ⟨delivered, hdelivered, hreal⟩ := Algebraic.exists_toRat?_of_isFinite hfinite
      rw [hdelivered] at hordering
      dsimp only at hordering ⊢
      rw [hreal]
      split_ifs at hordering with hlow hhigh
      · cases Option.some.inj hordering
        exact ((cmp_eq_lt_iff _ _).mpr
          (lt_of_lt_of_le (by exact_mod_cast hlow) hcontains.1)).symm
      · cases Option.some.inj hordering
        exact ((cmp_eq_gt_iff _ _).mpr
          (lt_of_le_of_lt hcontains.2 (by exact_mod_cast hhigh))).symm

/-- The enclosure search for an expression that denotes `target` is right about `target`. -/
theorem nearest?_sound {expression : Interval.Expr} {target : ℝ}
    (htarget : expression.eval (fun _ => 0) = target) (slow : Bool) :
    Hint.Sound (fun _ => nearest? fmt expression slow) target := by
  intro found h
  unfold nearest? at h
  split at h
  · obtain ⟨config, -, hconfig⟩ := List.exists_of_findSome?_eq_some h
    exact settle_sound htarget hconfig
  · exact absurd h (by simp)

/--
An enclosure that settles gives a value with the sign of the number that its expression
denotes, also when that value is a zero.
-/
theorem settle_signed {expression : Interval.Expr} {target : ℝ}
    (htarget : expression.eval (fun _ => 0) = target) {config : Interval.Backend.Config}
    {found : Hint fmt} (h : settle fmt expression config = some found) :
    signBit found.value = decide (target < 0) := by
  unfold settle at h
  split at h
  · exact absurd h (by simp)
  · next bounds hbounds =>
    dsimp only at h
    split at h
    · exact absurd h (by simp)
    · next value hvalue =>
      cases Option.some.inj h
      exact signBit_of_round?_eq_some (contains_of_eval? htarget hbounds) hvalue

/-- The enclosure search for an expression that denotes `target` gives a value with the sign of
`target`. -/
theorem nearest?_signed {expression : Interval.Expr} {target : ℝ}
    (htarget : expression.eval (fun _ => 0) = target) (slow : Bool) :
    Hint.Signed (fun _ => nearest? fmt expression slow) target := by
  intro found h
  unfold nearest? at h
  split at h
  · obtain ⟨config, -, hconfig⟩ := List.exists_of_findSome?_eq_some h
    exact settle_signed htarget hconfig
  · exact absurd h (by simp)

/-- A correct comparator locates the exponential target; the shifted branch needs only the
additional fact that this target is one at zero. -/
theorem locates_exponentialRule (minusOne negative : Bool) {argument : ℚ} {target : ℝ}
    {compare : ℚ → ℚ → Ordering}
    (hcompare : ∀ candidate : ℚ, compare argument candidate = cmp target (candidate : ℝ))
    (hzero : minusOne = true → argument = 0 → target = 1) :
    (exponentialRule minusOne compare (.finite negative argument)).Locates
      (if minusOne then target - 1 else target) := by
  cases minusOne with
  | false => exact hcompare
  | true =>
    apply Rule.locates_oddAt
    · intro hz
      exact sub_eq_zero.mpr (hzero rfl hz)
    · intro _ candidate
      simpa only [↓reduceIte, Rat.cast_add, Rat.cast_one, cmp_sub_eq_cmp_add] using
        hcompare (candidate + 1)

/-- At a positive shifted argument the log rule locates the comparator's target, provided the
signed-zero branch has target zero. -/
theorem locates_logarithmRule {offset argument : ℚ} {target : ℝ} (negative : Bool)
    {compare : (p : ℚ) → 0 < p → ℚ → Ordering} (hq : 0 < argument + offset)
    (hcompare : ∀ candidate : ℚ, compare _ hq candidate = cmp target (candidate : ℝ))
    (hzero : offset ≠ 0 → argument = 0 → target = 0) :
    (logarithmRule offset compare (.finite negative argument)).Locates target := by
  change (if offset ≠ 0 ∧ argument = 0 then Rule.zero negative
    else if hpositive : 0 < argument + offset then Rule.real (compare _ hpositive)
    else if argument + offset = 0 then Rule.pole true else Rule.invalid).Locates target
  by_cases h : offset ≠ 0 ∧ argument = 0
  · rw [ite_eq_left h]
    exact hzero h.1 h.2
  · rw [ite_eq_right h, dite_eq_left hq]
    exact hcompare

/-- If `expression q` denotes `target`, a returned hint is finite, denotes its nearest-even
rounding, and any ternary ordering it supplies compares that rounded value with `target`. -/
theorem guardedNearest?_sound (accept : ℚ → Prop) [DecidablePred accept]
    (expression : ℚ → Interval.Expr) (slow : Bool) {q : ℚ} {target : ℝ}
    (hvalue : (expression q).eval (fun _ => 0) = target) :
    Hint.Sound (fun _ => guardedNearest? fmt accept expression slow q) target := by
  intro found h
  simp only [guardedNearest?] at h
  split_ifs at h
  exact nearest?_sound hvalue slow found h

/-- If `expression q` denotes `target`, a returned hint has its sign bit set exactly when
`target < 0`. -/
theorem guardedNearest?_signed (accept : ℚ → Prop) [DecidablePred accept]
    (expression : ℚ → Interval.Expr) (slow : Bool) {q : ℚ} {target : ℝ}
    (hvalue : (expression q).eval (fun _ => 0) = target) :
    Hint.Signed (fun _ => guardedNearest? fmt accept expression slow q) target := by
  intro found h
  simp only [guardedNearest?] at h
  split_ifs at h
  exact nearest?_signed hvalue slow found h

namespace Function

/-- The real function that a member of `Function` rounds. -/
noncomputable def real : Function → ℝ → ℝ
  | .exp2, x => (2 : ℝ) ^ x
  | .exp2m1, x => (2 : ℝ) ^ x - 1
  | .exp10, x => (10 : ℝ) ^ x
  | .exp10m1, x => (10 : ℝ) ^ x - 1
  | .log2, x => Real.logb 2 x
  | .log10, x => Real.logb 10 x
  | .log2p1, x => Real.logb 2 (x + 1)
  | .log10p1, x => Real.logb 10 (x + 1)
  | .sin, x => Real.sin x
  | .cos, x => Real.cos x
  | .tan, x => Real.tan x
  | .sinPi, x => Real.sin (x * Real.pi)
  | .cosPi, x => Real.cos (x * Real.pi)
  | .tanPi, x => Real.tan (x * Real.pi)
  | .asin, x => Real.arcsin x
  | .acos, x => Real.arccos x
  | .atan, x => Real.arctan x
  | .asinPi, x => Real.arcsin x / Real.pi
  | .acosPi, x => Real.arccos x / Real.pi
  | .atanPi, x => Real.arctan x / Real.pi
  | .sinh, x => Real.sinh x
  | .cosh, x => Real.cosh x
  | .tanh, x => Real.tanh x
  | .asinh, x => Real.arsinh x
  | .acosh, x => Real.arcosh x
  | .atanh, x => Real.artanh x

/-- A function that `vanishesAtZero` says so of is zero at zero. -/
theorem real_zero_of_vanishesAtZero {function : Function} (h : function.vanishesAtZero = true) :
    function.real 0 = 0 := by
  cases function <;> simp_all [vanishesAtZero, real]

/-- At a finite argument `base ^ x` is located by the rational-power comparator. -/
theorem locates_exponential {base : ℚ} (hbase : 0 ≤ base) (negative : Bool) (q : ℚ) :
    (exponential base (.finite negative q)).Locates ((base : ℝ) ^ (q : ℝ)) :=
  locates_exponentialRule false negative (target := (base : ℝ) ^ (q : ℝ))
    (fun candidate => RationalPower.compare_eq_real base q candidate hbase) (by simp)

/-- At a finite argument `base ^ x - 1` is located by shifting the candidates by one. -/
theorem locates_exponentialMinusOne {base : ℚ} (hbase : 0 < base) (negative : Bool) (q : ℚ) :
    (exponentialMinusOne base (.finite negative q)).Locates ((base : ℝ) ^ (q : ℝ) - 1) :=
  locates_exponentialRule true negative (target := (base : ℝ) ^ (q : ℝ))
    (fun candidate => RationalPower.compare_eq_real base q candidate hbase.le)
    (fun _ hzero => by simp [hzero])

/-- The rational-base logarithm tests `argument + offset = 0` before testing its sign.
The positivity-first rule with the same comparator agrees for every base and offset. -/
theorem logarithm_eq_logarithmRule (base offset : ℚ) (operand : Operand) :
    logarithm base offset operand = logarithmRule offset
      (fun q _ => Posit.Model.Logarithm.compareTarget base q) operand := by
  cases operand with
  | infinite _ => rfl
  | finite negative argument =>
    rcases lt_trichotomy (argument + offset) 0 with h | h | h
    · simp [logarithm, logarithmRule, h, h.ne, not_lt_of_ge h.le]
    · simp [logarithm, logarithmRule, h]
    · simp [logarithm, logarithmRule, h, h.ne', not_lt_of_ge h.le]

/-- In its domain the logarithm of `x + offset`, for the offsets zero and one, is located. -/
theorem locates_logarithm {base offset : ℚ} (hbase : 1 < base)
    (hoffset : offset = 0 ∨ offset = 1) (negative : Bool) {q : ℚ} (hq : 0 < q + offset) :
    (logarithm base offset (.finite negative q)).Locates
      (Real.logb (base : ℝ) ((q : ℝ) + (offset : ℝ))) := by
  rw [logarithm_eq_logarithmRule]
  apply locates_logarithmRule negative hq
  · intro candidate
    simpa using Posit.Model.Logarithm.compareTarget_eq_real base (q + offset) candidate hbase hq
  · rintro hne rfl
    obtain rfl := hoffset.resolve_left hne
    simp

/-- An integer times π has sine zero, for a rational with denominator one. -/
private theorem sin_mul_pi_of_den_eq_one {q : ℚ} (h : q.den = 1) :
    Real.sin ((q : ℝ) * Real.pi) = 0 := by
  have hq : (q : ℝ) = ((q.num : ℤ) : ℝ) := by
    exact_mod_cast ((Rat.den_eq_one_iff q).mp h).symm
  rw [hq]
  exact Real.sin_int_mul_pi q.num

/-- An integer times π has tangent zero, for a rational with denominator one. -/
private theorem tan_mul_pi_of_den_eq_one {q : ℚ} (h : q.den = 1) :
    Real.tan ((q : ℝ) * Real.pi) = 0 := by
  have hq : (q : ℝ) = ((q.num : ℤ) : ℝ) := by
    exact_mod_cast ((Rat.den_eq_one_iff q).mp h).symm
  rw [hq]
  exact Real.tan_int_mul_pi q.num

/--
In its domain every member of `Function` is located by its rule at a finite argument: the
rule is an exact zero where the function is zero, and otherwise a comparator of its value.
-/
theorem locates (function : Function) (levels : Nat) (negative : Bool) {q : ℚ}
    (hdomain : function.Domain q) :
    (function.rule levels (.finite negative q)).Locates (function.real q) := by
  cases function with
  | exp2 =>
      change (exponential 2 (.finite negative q)).Locates _
      simpa [real] using locates_exponential (base := 2) (by norm_num) negative q
  | exp10 =>
      change (exponential 10 (.finite negative q)).Locates _
      simpa [real] using locates_exponential (base := 10) (by norm_num) negative q
  | exp2m1 =>
      change (exponentialMinusOne 2 (.finite negative q)).Locates _
      simpa [real] using locates_exponentialMinusOne (base := 2) (by norm_num) negative q
  | exp10m1 =>
      change (exponentialMinusOne 10 (.finite negative q)).Locates _
      simpa [real] using locates_exponentialMinusOne (base := 10) (by norm_num) negative q
  | log2 =>
      change (logarithm 2 0 (.finite negative q)).Locates _
      simpa [real] using locates_logarithm (base := 2) (offset := 0) (by norm_num) (.inl rfl)
        negative (q := q) (by simpa [Domain] using hdomain)
  | log10 =>
      change (logarithm 10 0 (.finite negative q)).Locates _
      simpa [real] using locates_logarithm (base := 10) (offset := 0) (by norm_num) (.inl rfl)
        negative (q := q) (by simpa [Domain] using hdomain)
  | log2p1 =>
      have hq : -1 < q := hdomain
      change (logarithm 2 1 (.finite negative q)).Locates _
      simpa [real] using locates_logarithm (base := 2) (offset := 1) (by norm_num) (.inr rfl)
        negative (q := q) (by linarith)
  | log10p1 =>
      have hq : -1 < q := hdomain
      change (logarithm 10 1 (.finite negative q)).Locates _
      simpa [real] using locates_logarithm (base := 10) (offset := 1) (by norm_num) (.inr rfl)
        negative (q := q) (by linarith)
  | sin =>
      exact Rule.locates_oddAt (by rintro rfl; simp [real])
        fun _ candidate => prepareSin_eq_real q levels candidate
  | cos => exact fun candidate => prepareCos_eq_real q levels candidate
  | tan =>
      exact Rule.locates_oddAt (by rintro rfl; simp [real])
        fun _ candidate => prepareTan_eq_real q levels candidate
  | sinPi =>
      change (if q.den = 1 then Rule.zero negative
        else Rule.real (prepareSinPi q levels).compare).Locates _
      by_cases h : q.den = 1
      · simp only [h, ↓reduceIte]
        exact sin_mul_pi_of_den_eq_one h
      · simp only [h, ↓reduceIte]
        exact fun candidate => prepareSinPi_eq_real q levels candidate
  | cosPi =>
      have hden : q.den ≠ 2 := hdomain
      change (if q.den = 2 then Rule.zero false
        else Rule.real (prepareCosPi q levels).compare).Locates _
      simp only [hden, ↓reduceIte]
      exact fun candidate => prepareCosPi_eq_real q levels candidate
  | tanPi =>
      have hden : q.den ≠ 2 := hdomain
      change (if q = 0 then Rule.zero negative
        else if q.den = 1 then Rule.zero (tanPiZeroSign q.num)
        else if q.den = 2 then Rule.pole (decide (q.num % 4 = 3))
        else Rule.real (prepareTanPi q levels).compare).Locates _
      by_cases h0 : q = 0
      · subst h0
        simp [real, Rule.Locates]
      · by_cases h1 : q.den = 1
        · simp only [h0, h1, ↓reduceIte]
          exact tan_mul_pi_of_den_eq_one h1
        · simp only [h0, h1, hden, ↓reduceIte]
          exact fun candidate => prepareTanPi_eq_real q levels candidate
  | asin =>
      have h : -1 ≤ q ∧ q ≤ 1 := hdomain
      change (if -1 ≤ q ∧ q ≤ 1 then _ else Rule.invalid).Locates _
      simp only [h]
      exact Rule.locates_oddAt (by rintro rfl; simp [real])
        fun _ candidate => prepareArcsin_eq_real q levels candidate h.1 h.2
  | acos =>
      have h : -1 ≤ q ∧ q ≤ 1 := hdomain
      change (if -1 ≤ q ∧ q ≤ 1 then _ else Rule.invalid).Locates _
      simp only [h]
      exact fun candidate => prepareArccos_eq_real q levels candidate h.1 h.2
  | atan =>
      exact Rule.locates_oddAt (by rintro rfl; simp [real])
        fun _ candidate => prepareArctan_eq_real q levels candidate
  | asinPi =>
      have h : -1 ≤ q ∧ q ≤ 1 := hdomain
      change (if -1 ≤ q ∧ q ≤ 1 then _ else Rule.invalid).Locates _
      simp only [h]
      exact Rule.locates_oddAt (by rintro rfl; simp [real])
        fun _ candidate => prepareArcsinPi_eq_real q levels candidate h.1 h.2
  | acosPi =>
      have h : -1 ≤ q ∧ q ≤ 1 := hdomain
      change (if -1 ≤ q ∧ q ≤ 1 then _ else Rule.invalid).Locates _
      simp only [h]
      exact fun candidate => prepareArccosPi_eq_real q levels candidate h.1 h.2
  | atanPi =>
      exact Rule.locates_oddAt (by rintro rfl; simp [real])
        fun _ candidate => prepareArctanPi_eq_real q levels candidate
  | sinh =>
      exact Rule.locates_oddAt (by rintro rfl; simp [real])
        fun _ candidate => compareSinh_eq_real q candidate
  | cosh => exact fun candidate => compareCosh_eq_real q candidate
  | tanh =>
      exact Rule.locates_oddAt (by rintro rfl; simp [real])
        fun _ candidate => compareTanh_eq_real q candidate
  | asinh =>
      exact Rule.locates_oddAt (by rintro rfl; simp [real])
        fun _ candidate => prepareArsinh_eq_real q levels candidate
  | acosh =>
      have h : 1 ≤ q := hdomain
      change (if 1 ≤ q then Rule.real (prepareArcosh q levels).compare else Rule.invalid).Locates _
      simp only [h, ↓reduceIte]
      exact fun candidate => prepareArcosh_eq_real q levels candidate h
  | atanh =>
      have h : -1 < q ∧ q < 1 := hdomain
      change (if hlower : -1 < q then
          if hupper : q < 1 then
            Rule.oddAt negative q (prepareArtanh q levels hlower hupper).compare
          else if q = 1 then Rule.pole false else Rule.invalid
        else if q = -1 then Rule.pole true else Rule.invalid).Locates _
      simp only [h.1, h.2, ↓reduceDIte]
      exact Rule.locates_oddAt (by rintro rfl; simp [real])
        fun _ candidate => prepareArtanh_eq_real q levels h.1 h.2 candidate

/-- In its domain the expression of a function denotes the function. -/
theorem eval_expr (function : Function) {q : ℚ} (hdomain : function.Domain q) (env : Nat → ℝ) :
    (function.expr q).eval env = function.real q := by
  cases function
  case exp2 => simpa [expr, real] using eval_powerExpr (by norm_num : (0 : ℚ) < 2) q env
  case exp2m1 =>
    simp only [expr, real, Interval.Expr.eval, Interval.BinaryOp.eval,
      eval_powerExpr (by norm_num : (0 : ℚ) < 2)]
    norm_num
  case exp10 => simpa [expr, real] using eval_powerExpr (by norm_num : (0 : ℚ) < 10) q env
  case exp10m1 =>
    simp only [expr, real, Interval.Expr.eval, Interval.BinaryOp.eval,
      eval_powerExpr (by norm_num : (0 : ℚ) < 10)]
    norm_num
  case log2 => simpa [expr, real] using eval_logarithmExpr 2 q env
  case log10 => simpa [expr, real] using eval_logarithmExpr 10 q env
  case log2p1 => simpa [expr, real] using eval_logarithmExpr 2 (q + 1) env
  case log10p1 => simpa [expr, real] using eval_logarithmExpr 10 (q + 1) env
  case asinh =>
    simp only [expr, real]
    split_ifs with hneg
    · have hreal : (q : ℝ) < 0 := by exact_mod_cast hneg
      simp only [Interval.Expr.eval, Interval.UnaryOp.eval, Interval.BinaryOp.eval]
      rw [← _root_.neg_neg (q : ℝ), Real.arsinh_neg, Real.arsinh]
      push_cast
      rw [abs_of_neg hreal, neg_sq]
    · have hreal : (0 : ℝ) ≤ q := by exact_mod_cast not_lt.mp hneg
      simp only [Interval.Expr.eval, Interval.UnaryOp.eval, Interval.BinaryOp.eval]
      rw [Real.arsinh]
      push_cast
      rw [abs_of_nonneg hreal]
  case acosh =>
    simp only [expr, real, Interval.Expr.eval, Interval.UnaryOp.eval, Interval.BinaryOp.eval,
      Real.arcosh]
    push_cast
    rfl
  case atanh =>
    have hq : -1 < q ∧ q < 1 := hdomain
    have hmem : (q : ℝ) ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by exact_mod_cast hq.1.le, by exact_mod_cast hq.2.le⟩
    simp only [expr, real, Interval.Expr.eval, Interval.UnaryOp.eval, Interval.BinaryOp.eval]
    rw [Real.artanh_eq_half_log hmem]
    push_cast
    rfl
  all_goals
    simp [expr, real, Interval.Expr.eval, Interval.UnaryOp.eval, Interval.BinaryOp.eval,
      eval_piExpr]

/-- In the domain the hint of a function is right about the real function. -/
theorem hint_sound (function : Function) (negative : Bool) {q : ℚ}
    (hdomain : function.Domain q) :
    Hint.Sound (function.hint fmt (.finite negative q)) (function.real q) :=
  guardedNearest?_sound
    (fun x => function.enclosable (exponentLimit fmt) x = true ∧ function.resolves fmt x = true) _ _
    (eval_expr function hdomain _)

/-- The hint of a function in its domain has the sign of the real function. -/
theorem hint_signed (function : Function) (negative : Bool) {q : ℚ}
    (hdomain : function.Domain q) :
    Hint.Signed (function.hint fmt (.finite negative q)) (function.real q) :=
  guardedNearest?_signed
    (fun x => function.enclosable (exponentLimit fmt) x = true ∧ function.resolves fmt x = true) _ _
    (eval_expr function hdomain _)

end Function
end FloatLib.Floats.Formats.BinaryInterchange.Model.Transcendentals.CorrectlyRounded

namespace FloatLib.Floats.Formats.BinaryInterchange.Model.Transcendentals.Directed

open FloatLib.Numerics
open ComparisonRounding
open CorrectlyRounded (exponentLimit)

variable {fmt : FloatFormat}

/-- The rule of `exp` at a finite operand locates the exponential. -/
theorem locates_exp (levels : Nat) (negative : Bool) (q : ℚ) :
    (expRule levels (.finite negative q)).Locates (Real.exp q) :=
  CorrectlyRounded.locates_exponentialRule false negative (argument := q) (target := Real.exp q)
    (compare := fun x => (ElementaryComparison.prepareExp x levels).compare)
    (fun candidate => ElementaryComparison.prepareExp_eq_real q levels candidate) (by simp)

/-- The rule of `expm1` at a finite operand locates `exp q - 1`. -/
theorem locates_expm1 (levels : Nat) (negative : Bool) (q : ℚ) :
    (expm1Rule levels (.finite negative q)).Locates (Real.exp q - 1) :=
  CorrectlyRounded.locates_exponentialRule true negative (argument := q) (target := Real.exp q)
    (compare := fun x => (ElementaryComparison.prepareExp x levels).compare)
    (fun candidate => ElementaryComparison.prepareExp_eq_real q levels candidate)
    (fun _ hzero => by simp [hzero])

/-- In its domain the rule of the logarithm of `x + offset`, for the offsets zero and one,
locates the logarithm. -/
theorem locates_log {offset : ℚ} (hoffset : offset = 0 ∨ offset = 1) (levels : Nat)
    (negative : Bool) {q : ℚ} (hq : 0 < q + offset) :
    (logRule levels offset (.finite negative q)).Locates (Real.log ((q : ℝ) + (offset : ℝ))) := by
  refine CorrectlyRounded.locates_logarithmRule negative hq
    (compare := fun x hx => (ElementaryComparison.prepareLog x levels hx).compare) ?_ ?_
  · intro candidate
    simpa using ElementaryComparison.prepareLog_eq_real (q + offset) levels hq candidate
  · rintro hne rfl
    obtain rfl := hoffset.resolve_left hne
    simp

/-- The expression of `exp` or `expm1` denotes the function. -/
theorem eval_expExpr (minusOne : Bool) (q : ℚ) (env : Nat → ℝ) :
    (expExpr minusOne q).eval env = if minusOne then Real.exp q - 1 else Real.exp q := by
  cases minusOne <;>
    simp [expExpr, Interval.Expr.eval, Interval.UnaryOp.eval, Interval.BinaryOp.eval]

/-- The hint of `exp` or `expm1` is right about the function. -/
theorem expHint_sound (minusOne negative : Bool) (q : ℚ) :
    Hint.Sound (expHint fmt minusOne (.finite negative q))
      (if minusOne then Real.exp q - 1 else Real.exp q) :=
  CorrectlyRounded.guardedNearest?_sound (fun x => |x| ≤ exponentLimit fmt) _ _
    (eval_expExpr minusOne q _)

/-- The hint of `exp` or `expm1` has the sign of the function. -/
theorem expHint_signed (minusOne negative : Bool) (q : ℚ) :
    Hint.Signed (expHint fmt minusOne (.finite negative q))
      (if minusOne then Real.exp q - 1 else Real.exp q) :=
  CorrectlyRounded.guardedNearest?_signed (fun x => |x| ≤ exponentLimit fmt) _ _
    (eval_expExpr minusOne q _)

/-- The expression of a logarithm denotes it. -/
theorem eval_logExpr (q : ℚ) (env : Nat → ℝ) :
    (logExpr q).eval env = Real.log (q : ℝ) := rfl

/-- The hint of the logarithm of `x + offset` is right about it. -/
theorem logHint_sound (offset : ℚ) (negative : Bool) (q : ℚ) :
    Hint.Sound (logHint fmt offset (.finite negative q))
      (Real.log ((q : ℝ) + (offset : ℝ))) :=
  CorrectlyRounded.guardedNearest?_sound (fmt := fmt) (q := q) (fun x => 0 < x + offset)
    (fun x => logExpr (x + offset)) true (by
    simpa only [Rat.cast_add] using eval_logExpr (q + offset) (fun _ => 0))

/-- The hint of the logarithm of `x + offset` has its sign. -/
theorem logHint_signed (offset : ℚ) (negative : Bool) (q : ℚ) :
    Hint.Signed (logHint fmt offset (.finite negative q))
      (Real.log ((q : ℝ) + (offset : ℝ))) :=
  CorrectlyRounded.guardedNearest?_signed (fmt := fmt) (q := q) (fun x => 0 < x + offset)
    (fun x => logExpr (x + offset)) true (by
    simpa only [Rat.cast_add] using eval_logExpr (q + offset) (fun _ => 0))

end FloatLib.Floats.Formats.BinaryInterchange.Model.Transcendentals.Directed

namespace FloatLib.Floats.Formats.BinaryInterchange.Model.Transcendentals.CorrectlyRounded

open FloatLib.Numerics
open FloatLib.Numerics.TrigonometricComparison FloatLib.Numerics.HyperbolicComparison
open ComparisonRounding

variable {fmt : FloatFormat}

namespace UnaryFunction

/-- The real target of the unary operation. Its rounding contract uses `Domain`. -/
noncomputable def real : UnaryFunction → ℝ → ℝ
  | .recommended member => member.real
  | .exp => Real.exp
  | .expm1 => fun argument => Real.exp argument - 1
  | .log => Real.log
  | .logp1 => fun argument => Real.log (argument + 1)

/-- A member using the signed-zero shortcut has real value zero at zero. -/
theorem real_zero_of_vanishesAtZero {function : UnaryFunction}
    (h : function.vanishesAtZero = true) : function.real 0 = 0 := by
  cases function with
  | recommended _ => exact Function.real_zero_of_vanishesAtZero h
  | exp | log => contradiction
  | expm1 | logp1 => simp [real]

/-- On its rational domain the finite rule locates the operation's real value. -/
theorem locates (function : UnaryFunction) (levels : Nat) (negative : Bool) {q : ℚ}
    (hdomain : function.Domain q) :
    (function.rule levels (.finite negative q)).Locates (function.real q) := by
  cases function with
  | recommended member => exact member.locates levels negative hdomain
  | exp => exact Directed.locates_exp levels negative q
  | expm1 => exact Directed.locates_expm1 levels negative q
  | log =>
    have hpos : 0 < q := hdomain
    simpa only [rule, real, Rat.cast_zero, add_zero] using
      Directed.locates_log (offset := 0) (.inl rfl) levels negative (q := q) (by simpa using hpos)
  | logp1 =>
    have hpos : -1 < q := hdomain
    simpa only [rule, real, Rat.cast_one] using
      Directed.locates_log (offset := 1) (.inr rfl) levels negative (q := q) (by linarith)

/-- The interval expression denotes the real target on the operation's domain. -/
theorem eval_expr (function : UnaryFunction) {q : ℚ} (hdomain : function.Domain q)
    (env : Nat → ℝ) : (function.expr q).eval env = function.real q := by
  cases function with
  | recommended member => exact member.eval_expr hdomain env
  | exp => exact Directed.eval_expExpr false q env
  | expm1 => exact Directed.eval_expExpr true q env
  | log => exact Directed.eval_logExpr q env
  | logp1 =>
    simpa only [expr, real, Rat.cast_add, Rat.cast_one] using Directed.eval_logExpr (q + 1) env

/-- On the domain, every successful hint gives the nearest result and a correct comparison. -/
theorem hint_sound (function : UnaryFunction) (negative : Bool) {q : ℚ}
    (hdomain : function.Domain q) :
    Hint.Sound (function.hint fmt (.finite negative q)) (function.real q) := by
  cases function with
  | recommended member => exact member.hint_sound negative hdomain
  | exp => exact Directed.expHint_sound false negative q
  | expm1 => exact Directed.expHint_sound true negative q
  | log =>
    simpa only [hint, real, Rat.cast_zero, add_zero] using
      Directed.logHint_sound (fmt := fmt) 0 negative q
  | logp1 =>
    simpa only [hint, real, Rat.cast_one] using Directed.logHint_sound (fmt := fmt) 1 negative q

/-- On the domain, a successful hint has the sign of the exact real target. -/
theorem hint_signed (function : UnaryFunction) (negative : Bool) {q : ℚ}
    (hdomain : function.Domain q) :
    Hint.Signed (function.hint fmt (.finite negative q)) (function.real q) := by
  cases function with
  | recommended member => exact member.hint_signed negative hdomain
  | exp => exact Directed.expHint_signed false negative q
  | expm1 => exact Directed.expHint_signed true negative q
  | log =>
    simpa only [hint, real, Rat.cast_zero, add_zero] using
      Directed.logHint_signed (fmt := fmt) 0 negative q
  | logp1 =>
    simpa only [hint, real, Rat.cast_one] using Directed.logHint_signed (fmt := fmt) 1 negative q

/--
**`inexact` means that the result is not the real value.** For a finite operand in the domain
and every rounding direction, a member of `UnaryFunction` raises `inexact` exactly when its finite
result is not the value of the real function.
-/
theorem inexact_apply_iff (function : UnaryFunction) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hdomain : function.Domain q) (mode : IEEERoundingMode)
    (hfinite : isFinite (function.apply x mode).value = true) :
    (function.apply x mode).status.inexact = true ↔
      toReal (function.apply x mode).value ≠ function.real q := by
  unfold apply at hfinite ⊢
  rw [unary_of_toRat? _ hq] at hfinite ⊢
  exact Rule.deliver_inexact_iff (function.locates _ _ hdomain) mode
    (function.hint_sound _ hdomain) hfinite

/--
**The unary functions are correctly rounded.** For a conventional IEEE
descriptor, a member of `UnaryFunction` and a finite operand whose exact value `q` is in the
function's domain, a finite result denotes `roundAt fmt` of the real function at `q`.
-/
theorem toReal_apply (hfmt : fmt.isIEEE = true) (function : UnaryFunction) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hdomain : function.Domain q)
    (hfinite : isFinite (function.apply x).value = true) :
    toReal (function.apply x).value = roundAt fmt (function.real q) :=
  toReal_unary hfmt _ hq (function.locates _ _ hdomain) (function.hint_sound _ hdomain) hfinite

/--
**The directed results enclose the function.** For a conventional IEEE descriptor, a member of
`UnaryFunction` and a finite operand whose exact value `q` is in the function's domain, the result
toward negative infinity is at most the real function at `q` and the result toward positive
infinity at least that, in the extended reals.
-/
theorem apply_encloses (hfmt : fmt.isIEEE = true) (function : UnaryFunction) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hdomain : function.Domain q) :
    toEReal (function.apply x .down).value ≤ (function.real q : EReal) ∧
      (function.real q : EReal) ≤ toEReal (function.apply x .up).value :=
  unary_encloses hfmt _ hq (function.locates _ _ hdomain) _

/--
**The unary functions are correctly rounded in every direction.** For
every format descriptor (a conventional IEEE one, a format without an infinity such as OCP
E4M3, a format with one zero such as ONNX E4M3FNUZ, or a format in which every encoding is
finite), each rounding direction `mode`, a member of `UnaryFunction` and a finite operand whose
exact value `q` is in the function's domain with a real value that is not zero: the result is
finite and denotes `roundAt fmt (function.real q) mode` if the magnitude of that rounding fits in
the format. Otherwise it is the overflow result for `mode`. In a format with signed zeros it has
the sign of the real value.
-/
theorem apply_roundsTo {mode : IEEERoundingMode} (function : UnaryFunction)
    {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hdomain : function.Domain q) (hne : function.real q ≠ 0) :
    RoundsTo fmt mode (function.real q) (decide (function.real q < 0))
      (function.apply x mode).value :=
  unary_roundsTo _ hq (function.locates _ _ hdomain) hne
    (function.hint_sound _ hdomain) (function.hint_signed _ hdomain)

/-- At a finite operand in the domain a member of `UnaryFunction` raises neither `invalid` nor
`divideByZero`, in every rounding direction and for every format descriptor. -/
theorem invalid_divideByZero_apply (function : UnaryFunction) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hdomain : function.Domain q) (mode : IEEERoundingMode) :
    (function.apply x mode).status.invalid = false ∧
      (function.apply x mode).status.divideByZero = false :=
  unary_invalid_divideByZero _ hq (function.locates _ _ hdomain) mode _

/--
For a finite input in the domain of `function` with nonzero real result, round that result
in direction `mode` on the grid of `fmt`. This grid keeps gradual underflow but has no upper
exponent bound. The unary operation raises `overflow` exactly when the magnitude of that
rounded value exceeds the largest finite value of `fmt`.
-/
theorem overflow_apply_iff (function : UnaryFunction) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hdomain : function.Domain q) (hne : function.real q ≠ 0)
    (mode : IEEERoundingMode) :
    (function.apply x mode).status.overflow = true ↔
      toReal (posMaxFinite fmt) < |roundAt fmt (function.real q) mode| :=
  unary_overflow_iff _ hq (function.locates _ _ hdomain) hne mode
    (function.hint_sound _ hdomain) (function.hint_signed _ hdomain)

/--
For every format descriptor and finite operand whose exact value `q` is in the function's
domain with `function.real q ≠ 0`, `underflow` is raised exactly when the result is inexact and
the magnitude of `function.real q` meets the `TinyAfterRounding` bound. The rounding direction
and the sign of `function.real q` together select the bound on its magnitude.
-/
theorem underflow_apply_iff (function : UnaryFunction) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hdomain : function.Domain q) (hne : function.real q ≠ 0)
    (mode : IEEERoundingMode) :
    (function.apply x mode).status.underflow = true ↔
      (function.apply x mode).status.inexact = true ∧
        AlgebraicRounding.TinyAfterRounding fmt
          (mode.magnitudeRounding (decide (function.real q < 0))) |function.real q| :=
  unary_underflow_iff _ hq (function.locates _ _ hdomain) hne mode
    (function.hint_sound _ hdomain) (function.hint_signed _ hdomain)

/--
For a member of `UnaryFunction` and a finite operand whose exact value `q` is in the function's
domain with a real value of zero, the result is a zero in every rounding direction.
-/
theorem isZero_apply (function : UnaryFunction) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hdomain : function.Domain q) (hzero : function.real q = 0)
    (mode : IEEERoundingMode) : isZero (function.apply x mode).value = true := by
  unfold apply
  rw [unary_of_toRat? _ hq]
  exact Rule.isZero_deliver (hzero ▸ function.locates _ _ hdomain) mode
    (hzero ▸ function.hint_sound _ hdomain)

end UnaryFunction
end FloatLib.Floats.Formats.BinaryInterchange.Model.Transcendentals.CorrectlyRounded
