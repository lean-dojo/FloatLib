/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.PowerProof
public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.Proof
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Finite
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.Compare.EReal -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.Power
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Certified.Proof
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Recommended.Proof

/-!
# Correct rounding of powers

The main results are `toReal_pow_of_eq_intCast` and `toReal_pow_of_pos`. For an IEEE format, a
finite base and a finite exponent with integer value `n`, every finite result of `pow` equals
`roundAt fmt (toReal base ^ n)`, and for a finite positive base and any finite exponent every
finite result equals `roundAt fmt (toReal base ^ toReal exponent)`.

`Model.pow` sends a finite nonzero base with a finite integral exponent to `Power.integerPower?`,
and this file proves that the result is the nearest-even rounding of the exact real power. A
finite positive base with a non-integral exponent goes to the certified enclosure search
`Transcendentals.Certified.pow` instead. Whenever that search succeeds, `pow` returns its result,
which is the nearest-even rounding of the real power (`pow_spec_of_certified`). On a
descriptor other than IEEE, where the certified search does not run, `pow` takes the value of
`Transcendentals.CorrectlyRounded.pow`, which is correctly rounded on every descriptor
(`CorrectlyRounded.pow_roundsTo_of_pos`), so a non-integral exponent gives the nearest rounding of
the real power in the sense of `RoundsTo` (`pow_roundsTo_of_not_isIEEE`). On an IEEE descriptor
every other failure than a certified overflow takes `scaledPow`. Rounding commutes with the power
of two between `fmt` and the format with a moved bias (`roundAt_mul_two_zpow_neg`), so the
rounding in that format of the power divided by `2 ^ scale`, taken back into `fmt`, is correct
rounding of the power (`toReal_roundRebiased`, `toReal_scaledPow`).

Three routes make up the executable kernel. Small exact problems call `pown`, which rounds the
exact rational power once. A base of magnitude one gives a signed one. Every other case brackets
the exact power between two dyadic endpoints (`powBounds`, `squareScreen`) and accepts the
rounding only when both endpoints round to the same finite value (`roundEnclosure?`), with
`pown` as the fallback when no working precision decides. Endpoint lemmas show that the
brackets are sound, `toReal_of_attempt` turns an accepted bracket into correct rounding, and
`toReal_integerPowerWith` puts the three routes together.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model.Power

namespace Endpoint

/-- Every endpoint is nonnegative. -/
theorem toRat_nonneg (x : Endpoint) : 0 ≤ x.toRat := by
  unfold toRat; positivity

/-- The exact product of endpoints denotes the product of their values. -/
@[simp] theorem toRat_mul (x y : Endpoint) : (x.mul y).toRat = x.toRat * y.toRat := by
  simp only [toRat, mul, Nat.cast_mul, zpow_add₀ (by norm_num : (2 : Rat) ≠ 0)]
  ring

/-- The unit endpoint denotes one. -/
@[simp] theorem toRat_one : one.toRat = 1 := by simp [toRat, one]

private theorem shift_value (m : Nat) (e : Int) (s : Nat) :
    ((m >>> s : Nat) : Rat) * 2 ^ (e + s) = ((m / 2 ^ s : Nat) * 2 ^ s : Nat) * 2 ^ e := by
  rw [Nat.shiftRight_eq_div_pow, zpow_add₀ (by norm_num : (2 : Rat) ≠ 0)]
  push_cast
  rw [zpow_natCast]
  ring

/-- Truncation toward zero never increases an endpoint. -/
theorem toRat_truncDown_le (precision : Nat) (x : Endpoint) :
    (truncDown precision x).toRat ≤ x.toRat := by
  simp only [truncDown, toRat]
  rw [shift_value]
  gcongr
  exact Nat.div_mul_le_self _ _

/-- Truncation away from zero never decreases an endpoint. -/
theorem le_toRat_truncUp (precision : Nat) (x : Endpoint) :
    x.toRat ≤ (truncUp precision x).toRat := by
  simp only [truncUp, toRat]
  set s := excess precision x
  split
  · rename_i h
    have h' : x.mantissa >>> s <<< s = x.mantissa := by simpa using h
    rw [shift_value, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq, h']
  · rw [zpow_add₀ (by norm_num : (2 : Rat) ≠ 0)]
    have hlt : x.mantissa < (x.mantissa / 2 ^ s + 1) * 2 ^ s := by
      rw [add_mul, one_mul]
      have := Nat.lt_div_mul_add (a := x.mantissa) (Nat.two_pow_pos s)
      linarith
    have hlt' : (x.mantissa : Rat) ≤ ((x.mantissa / 2 ^ s + 1 : Nat) : Rat) * 2 ^ s := by
      exact_mod_cast hlt.le
    rw [Nat.shiftRight_eq_div_pow]
    calc (x.mantissa : Rat) * 2 ^ x.exponent
        ≤ ((x.mantissa / 2 ^ s + 1 : Nat) : Rat) * 2 ^ s * 2 ^ x.exponent := by gcongr
      _ = _ := by push_cast; rw [zpow_natCast]; ring

/-- The leading-bit test is a sound lower bound. -/
theorem two_zpow_le_of_geTwoPow {x : Endpoint} {bound : Int} (h : x.geTwoPow bound = true) :
    (2 : Rat) ^ bound ≤ x.toRat := by
  simp only [geTwoPow, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨hm, hb⟩ := h
  have hlog : ((2 ^ Nat.log2 x.mantissa : Nat) : Rat) ≤ x.mantissa := by
    exact_mod_cast Nat.log2_self_le hm
  unfold toRat
  calc (2 : Rat) ^ bound ≤ 2 ^ ((Nat.log2 x.mantissa : Int) + x.exponent) :=
        zpow_le_zpow_right₀ (by norm_num) hb
    _ = ((2 ^ Nat.log2 x.mantissa : Nat) : Rat) * 2 ^ x.exponent := by
        rw [zpow_add₀ (by norm_num)]; push_cast; rw [zpow_natCast]
    _ ≤ _ := by gcongr

/-- The leading-bit test is a sound upper bound. -/
theorem le_two_zpow_of_leTwoPow {x : Endpoint} {bound : Int} (h : x.leTwoPow bound = true) :
    x.toRat ≤ (2 : Rat) ^ bound := by
  simp only [leTwoPow, decide_eq_true_eq] at h
  have hlog : (x.mantissa : Rat) ≤ ((2 ^ (Nat.log2 x.mantissa + 1) : Nat) : Rat) := by
    exact_mod_cast (Nat.lt_log2_self (n := x.mantissa)).le
  unfold toRat
  calc (x.mantissa : Rat) * 2 ^ x.exponent
      ≤ ((2 ^ (Nat.log2 x.mantissa + 1) : Nat) : Rat) * 2 ^ x.exponent := by gcongr
    _ = 2 ^ ((Nat.log2 x.mantissa : Int) + 1 + x.exponent) := by
        rw [zpow_add₀ (by norm_num)]; push_cast; rw [← zpow_natCast]; push_cast; rfl
    _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) h

end Endpoint

/--
Directed truncation of the products of endpoint enclosures encloses the product of two nonnegative
values: truncating the lower product down and the upper product up.
-/
private theorem mul_enclosure (precision : Nat) {lower₁ upper₁ lower₂ upper₂ : Endpoint}
    {v w : Rat} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hlower₁ : lower₁.toRat ≤ v) (hupper₁ : v ≤ upper₁.toRat)
    (hlower₂ : lower₂.toRat ≤ w) (hupper₂ : w ≤ upper₂.toRat) :
    (Endpoint.truncDown precision (lower₁.mul lower₂)).toRat ≤ v * w ∧
      v * w ≤ (Endpoint.truncUp precision (upper₁.mul upper₂)).toRat := by
  constructor
  · refine (Endpoint.toRat_truncDown_le _ _).trans ?_
    rw [Endpoint.toRat_mul]
    exact mul_le_mul hlower₁ hlower₂ lower₂.toRat_nonneg hv
  · refine le_trans ?_ (Endpoint.le_toRat_truncUp _ _)
    rw [Endpoint.toRat_mul]
    exact mul_le_mul hupper₁ hupper₂ hw (hv.trans hupper₁)

/-- Squaring a nonnegative enclosure with directed truncation encloses the square. -/
private theorem square_enclosure (precision : Nat) {lower upper : Endpoint} {v : Rat}
    (hv : 0 ≤ v) (hlower : lower.toRat ≤ v) (hupper : v ≤ upper.toRat) :
    (Endpoint.truncDown precision (lower.mul lower)).toRat ≤ v ^ 2 ∧
      v ^ 2 ≤ (Endpoint.truncUp precision (upper.mul upper)).toRat := by
  simpa only [sq] using mul_enclosure precision hv hv hlower hupper hlower hupper

/-- Binary exponentiation with directed truncation encloses the exact power. -/
theorem powBounds_spec (precision : Nat) (base : Endpoint) (exponent : Nat) :
    (powBounds precision base exponent).1.toRat ≤ base.toRat ^ exponent ∧
      base.toRat ^ exponent ≤ (powBounds precision base exponent).2.toRat := by
  induction exponent using Nat.strong_induction_on with
  | _ n ih =>
    rw [powBounds]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      obtain ⟨hlo, hhi⟩ := ih (n / 2) (by omega)
      set half := powBounds precision base (n / 2)
      have hlo0 := half.1.toRat_nonneg
      have ha0 := base.toRat_nonneg
      have hsq : base.toRat ^ n = (base.toRat ^ (n / 2)) ^ 2 * base.toRat ^ (n % 2) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      obtain ⟨hlower, hupper⟩ := square_enclosure precision (hlo0.trans hlo) hlo hhi
      split
      · rename_i hodd
        rw [hsq, hodd, pow_one]
        exact mul_enclosure precision (sq_nonneg _) ha0 hlower hupper le_rfl le_rfl
      · rename_i heven
        rw [hsq, show n % 2 = 0 by omega, pow_zero, mul_one]
        exact ⟨hlower, hupper⟩

/-- What a screening outcome certifies about `v ^ (2 ^ t)` for every `t ≥ remaining`. -/
def Screen.Holds (above below : Int) (remaining : Nat) (v : Rat) : Screen → Prop
  | .above => ∀ t, remaining ≤ t → (2 : Rat) ^ above ≤ v ^ (2 ^ t)
  | .below => ∀ t, remaining ≤ t → v ^ (2 ^ t) ≤ (2 : Rat) ^ below
  | .bounds lower upper => lower.toRat ≤ v ^ (2 ^ remaining) ∧ v ^ (2 ^ remaining) ≤ upper.toRat

/-- A lower endpoint at least `2 ^ max above 0` keeps every square power at least `2 ^ above`. -/
private theorem two_zpow_le_pow_of_geTwoPow {above : Int} {lower : Endpoint} {v : Rat}
    (h : lower.geTwoPow (max above 0) = true) (hlower : lower.toRat ≤ v) (t : Nat) :
    (2 : Rat) ^ above ≤ v ^ (2 ^ t) := by
  have h1 := Endpoint.two_zpow_le_of_geTwoPow h
  have hone : (1 : Rat) ≤ v :=
    le_trans (one_le_zpow₀ (by norm_num) (le_max_right _ _)) (h1.trans hlower)
  calc (2 : Rat) ^ above ≤ 2 ^ max above 0 := zpow_le_zpow_right₀ (by norm_num) (le_max_left _ _)
    _ ≤ v := h1.trans hlower
    _ ≤ v ^ (2 ^ t) := le_self_pow₀ hone (by positivity)

/-- An upper endpoint at most `2 ^ min below 0` keeps every square power at most `2 ^ below`. -/
private theorem pow_le_two_zpow_of_leTwoPow {below : Int} {upper : Endpoint} {v : Rat}
    (hv : 0 ≤ v) (h : upper.leTwoPow (min below 0) = true) (hupper : v ≤ upper.toRat)
    (t : Nat) :
    v ^ (2 ^ t) ≤ (2 : Rat) ^ below := by
  have h1 := Endpoint.le_two_zpow_of_leTwoPow h
  have hone : v ≤ 1 :=
    le_trans (hupper.trans h1) (zpow_le_one_of_nonpos₀ (by norm_num) (min_le_right _ _))
  calc v ^ (2 ^ t) ≤ v := pow_le_of_le_one hv hone (by positivity)
    _ ≤ 2 ^ min below 0 := hupper.trans h1
    _ ≤ 2 ^ below := zpow_le_zpow_right₀ (by norm_num) (min_le_left _ _)

/-- Repeated squaring with early screening is sound for every value in the enclosure. -/
theorem squareScreen_holds (precision : Nat) (above below : Int) (remaining : Nat)
    (lower upper : Endpoint) (v : Rat)
    (hlower : lower.toRat ≤ v) (hupper : v ≤ upper.toRat) :
    (squareScreen precision above below remaining lower upper).Holds above below remaining v := by
  induction remaining generalizing lower upper v with
  | zero =>
    have hv : 0 ≤ v := lower.toRat_nonneg.trans hlower
    rw [squareScreen]
    split
    · rename_i h
      exact fun t _ => two_zpow_le_pow_of_geTwoPow h hlower t
    · split
      · rename_i _ h
        exact fun t _ => pow_le_two_zpow_of_leTwoPow hv h hupper t
      · simpa [Screen.Holds] using ⟨hlower, hupper⟩
  | succ r ih =>
    have hv : 0 ≤ v := lower.toRat_nonneg.trans hlower
    rw [squareScreen]
    split
    · rename_i h
      exact fun t _ => two_zpow_le_pow_of_geTwoPow h hlower t
    · split
      · rename_i _ h
        exact fun t _ => pow_le_two_zpow_of_leTwoPow hv h hupper t
      · obtain ⟨hsqlo, hsqhi⟩ := square_enclosure precision hv hlower hupper
        have hrec := ih _ _ (v ^ 2) hsqlo hsqhi
        have hpow : ∀ t : Nat, (v ^ 2) ^ (2 ^ t) = v ^ (2 ^ (t + 1)) := by
          intro t
          rw [← pow_mul, pow_succ, mul_comm]
        revert hrec
        cases squareScreen precision above below r
            (Endpoint.truncDown precision (lower.mul lower))
            (Endpoint.truncUp precision (upper.mul upper)) with
        | above =>
          intro hrec t ht
          obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
          simpa [hpow] using hrec t' (by omega)
        | below =>
          intro hrec t ht
          obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
          simpa [hpow] using hrec t' (by omega)
        | bounds lo hi =>
          intro hrec
          simpa [Screen.Holds, hpow] using hrec

/-- An accepted signed enclosure is the nearest-even rounding of every real target inside it. -/
theorem toReal_of_roundEnclosure? {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)
    {lower upper : Rat} {result : Model fmt} (h : roundEnclosure? fmt lower upper = some result)
    {target : ℝ} (hlower : (lower : ℝ) ≤ target) (hupper : target ≤ upper) :
    toReal result = roundAt fmt target := by
  unfold roundEnclosure? at h
  dsimp only at h
  split at h
  · rename_i hsame
    obtain ⟨hfinite, hequal⟩ := hsame
    cases h
    have hlo := toReal_roundAlgebraicRat fmt hfmt lower hfinite
    have hhi := toReal_roundAlgebraicRat fmt hfmt upper (hequal ▸ hfinite)
    rw [← hequal] at hhi
    exact le_antisymm (hlo.trans_le (roundAt_mono fmt hlower))
      ((roundAt_mono fmt hupper).trans_eq hhi.symm)
  · simp at h

private theorem roundAt_signed_eq_zero (fmt : FloatFormat) (negative : Bool) {v : ℝ}
    (hv : 0 ≤ v) (hsmall : v ≤ (2 : ℝ) ^ AlgebraicRounding.lowerExponent fmt) :
    roundAt fmt ((if negative then -1 else 1) * v) = 0 := by
  have hz := AlgebraicRounding.roundAt_eq_zero_of_le_halfMinSubnormal fmt v hv
    (by rwa [Flocq.bpow_binaryRadix])
  cases negative <;> simp [hz]

/--
The exact target of `attempt`: `(-1)^negative * ((base ^ magnitude) ^ (2 ^ shift)) ^ (±1)`,
with the reciprocal selected by `reciprocal`.
-/
noncomputable def attemptTarget (negative reciprocal : Bool) (base : Endpoint)
    (magnitude shift : Nat) : ℝ :=
  let value : ℝ := (((base.toRat ^ magnitude) ^ (2 ^ shift) : Rat) : ℝ)
  (if negative then -1 else 1) * (if reciprocal then value⁻¹ else value)

/-- Every finite result of one enclosure attempt is the correctly rounded exact power. -/
theorem toReal_of_attempt {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)
    {precision : Nat} {negative reciprocal : Bool} {base : Endpoint} {magnitude shift : Nat}
    {result : Model fmt}
    (h : attempt fmt precision negative reciprocal base magnitude shift = some result)
    (hfinite : isFinite result = true) :
    toReal result = roundAt fmt (attemptTarget negative reciprocal base magnitude shift) := by
  unfold attempt at h
  dsimp only at h
  set upperBound := AlgebraicRounding.upperExponent fmt
  set lowerBound := AlgebraicRounding.lowerExponent fmt
  set above := if reciprocal then -lowerBound else upperBound
  set below := if reciprocal then -upperBound else lowerBound
  set cap := precision + 2 * (Nat.log2 (AlgebraicRounding.exponentSpan fmt) + 1) + 16
  set start := powBounds precision base magnitude
  have hstart := powBounds_spec precision base magnitude
  have hholds := squareScreen_holds precision above below (min shift cap) start.1 start.2
    (base.toRat ^ magnitude) hstart.1 hstart.2
  set V : Rat := (base.toRat ^ magnitude) ^ (2 ^ shift) with hV
  have hV0 : 0 ≤ V := by have := base.toRat_nonneg; positivity
  unfold attemptTarget
  simp only [← hV]
  have hcastV : ∀ e : Int, ((2 : Rat) ^ e ≤ V ↔ (2 : ℝ) ^ e ≤ (V : ℝ)) := by
    intro e
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    rfl
  have hcastV' : ∀ e : Int, (V ≤ (2 : Rat) ^ e ↔ (V : ℝ) ≤ (2 : ℝ) ^ e) := by
    intro e
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    rfl
  rcases hs : squareScreen precision above below (min shift cap) start.1 start.2 with
    _ | _ | ⟨lo, hi⟩ <;> simp only [hs] at h hholds
  · have hbig : (2 : ℝ) ^ above ≤ (V : ℝ) := (hcastV _).1 (hholds shift (min_le_left _ _))
    cases reciprocal
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [isFinite_nativeOverflow hfmt] at hfinite
    · simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      rw [toReal_zero, eq_comm]
      simp only [↓reduceIte]
      apply roundAt_signed_eq_zero fmt negative (by positivity)
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-lowerBound) := by positivity
      have hbig' : (2 : ℝ) ^ (-lowerBound) ≤ (V : ℝ) := by simpa [above] using hbig
      calc (V : ℝ)⁻¹ ≤ ((2 : ℝ) ^ (-lowerBound))⁻¹ := inv_anti₀ hpos hbig'
        _ = (2 : ℝ) ^ lowerBound := by rw [zpow_neg, inv_inv]
  · have hsmall : (V : ℝ) ≤ (2 : ℝ) ^ below := (hcastV' _).1 (hholds shift (min_le_left _ _))
    cases reciprocal
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      rw [toReal_zero, eq_comm]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply roundAt_signed_eq_zero fmt negative (by exact_mod_cast hV0)
      simpa [below] using hsmall
    · simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      simp [isFinite_nativeOverflow hfmt] at hfinite
  · split at h
    · simp at h
    · rename_i hguard
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true',
        Bool.not_eq_false] at hguard
      have hcap : min shift cap = shift := by omega
      rw [hcap] at hholds
      obtain ⟨hlo, hhi⟩ := hholds
      rw [← hV] at hlo hhi
      have hlo' : (lo.toRat : ℝ) ≤ V := by exact_mod_cast hlo
      have hhi' : (V : ℝ) ≤ hi.toRat := by exact_mod_cast hhi
      have hlopos : (0 : ℝ) < lo.toRat := by
        have : (0 : Rat) < lo.toRat := by
          unfold Endpoint.toRat
          have : lo.mantissa ≠ 0 := hguard.1.1.2
          positivity
        exact_mod_cast this
      have hVpos : (0 : ℝ) < V := hlopos.trans_le hlo'
      have hrange : ((if reciprocal then hi.toRat⁻¹ else lo.toRat : Rat) : ℝ) ≤
            (if reciprocal then (V : ℝ)⁻¹ else V) ∧
          (if reciprocal then (V : ℝ)⁻¹ else V) ≤
            ((if reciprocal then lo.toRat⁻¹ else hi.toRat : Rat) : ℝ) := by
        cases reciprocal
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨hlo', hhi'⟩
        · simp only [↓reduceIte, Rat.cast_inv]
          exact ⟨inv_anti₀ hVpos hhi', inv_anti₀ hlopos hlo'⟩
      cases negative
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h ⊢
        exact toReal_of_roundEnclosure? hfmt h hrange.1 hrange.2
      · simp only [↓reduceIte, neg_mul, one_mul] at h ⊢
        refine toReal_of_roundEnclosure? hfmt h ?_ ?_
        · push_cast; exact neg_le_neg hrange.2
        · push_cast; exact neg_le_neg hrange.1

private theorem odd_shiftLeft_iff (magnitude shift : Nat) :
    Odd (magnitude <<< shift) ↔ (shift == 0 && magnitude % 2 == 1) = true := by
  rw [Nat.shiftLeft_eq]
  cases shift with
  | zero => simp [Nat.odd_iff]
  | succ s =>
    have heven : Even (magnitude * 2 ^ (s + 1)) :=
      (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_left _
    constructor
    · intro hodd
      exact absurd hodd (Nat.not_odd_iff_even.mpr heven)
    · intro h
      simp at h

/--
The exact target of `attempt` for the decoded base is the real power
`toReal base ^ integralValue negativeExponent magnitude shift`.
-/
theorem zpow_integralValue_eq_attemptTarget (b : Numerics.Dyadic) (negativeExponent : Bool)
    (magnitude shift : Nat) :
    b.toReal ^ integralValue negativeExponent magnitude shift =
      attemptTarget (b.negative && (shift == 0 && magnitude % 2 == 1)) negativeExponent
        ⟨b.significand, b.exponent⟩ magnitude shift := by
  set N := magnitude <<< shift with hN
  set a : ℝ := (b.significand : ℝ) * (2 : ℝ) ^ b.exponent
  have hreal : b.toReal = (if b.negative then -1 else 1) * a := by
    cases hneg : b.negative <;>
      simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand, hneg, a]
  have hpow : a ^ N = ((a ^ magnitude) ^ (2 ^ shift)) := by
    rw [hN, Nat.shiftLeft_eq, pow_mul]
  have hsign : ((if b.negative then -1 else 1 : ℝ)) ^ N =
      if (b.negative && (shift == 0 && magnitude % 2 == 1)) then -1 else 1 := by
    cases hneg : b.negative
    · simp
    · rw [ite_eq_left rfl, neg_one_pow_eq_ite]
      have hodd := odd_shiftLeft_iff magnitude shift
      rw [← hN] at hodd
      by_cases h : (shift == 0 && magnitude % 2 == 1) = true
      · have : ¬ Even N := Nat.not_even_iff_odd.mpr (hodd.mpr h)
        simp [this, h]
      · have : Even N := Nat.not_odd_iff_even.mp (fun ho => h (hodd.mp ho))
        simp only [Bool.true_and]
        simp [this, h]
  have hval : integralValue negativeExponent magnitude shift =
      if negativeExponent then -(N : ℤ) else (N : ℤ) := rfl
  have hV : (((((⟨b.significand, b.exponent⟩ : Endpoint).toRat ^
      magnitude) ^ (2 ^ shift) : ℚ) : ℝ)) = a ^ N := by
    rw [hpow]; simp only [Endpoint.toRat, a]; push_cast; rfl
  unfold attemptTarget
  rw [hV, hval, hreal, ← hsign]
  cases negativeExponent
  · simp only [Bool.false_eq_true, ite_false, zpow_natCast, mul_pow]
  · simp only [ite_true, zpow_neg, zpow_natCast, mul_pow, mul_inv]
    congr 1
    rcases (show ((if b.negative then -1 else 1 : ℝ)) = 1 ∨
        ((if b.negative then -1 else 1 : ℝ)) = -1 by split <;> simp) with h | h
    · rw [h]; simp
    · rw [h]
      rcases neg_one_pow_eq_or ℝ N with h' | h' <;> rw [h'] <;> norm_num

/--
`integerPowerWith` is correctly rounded for every exact budget: a finite result is the
nearest-even rounding of the real power of a finite base.
-/
theorem toReal_integerPowerWith {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)
    (exactBudget : Nat) {base : Model fmt} {b : Numerics.Dyadic} (hb : toDyadic? base = some b)
    (negativeExponent : Bool) (magnitude shift : Nat)
    (hfinite :
      isFinite (integerPowerWith exactBudget base b negativeExponent magnitude shift) = true) :
    toReal (integerPowerWith exactBudget base b negativeExponent magnitude shift) =
      roundAt fmt (toReal base ^ integralValue negativeExponent magnitude shift) := by
  have hbase : isFinite base = true := isFinite_eq_true_of_toDyadic?_some hb
  have hreal : toReal base = b.toReal := by rw [toReal_eq, hb]
  have hexact :
      isFinite (pown base (integralValue negativeExponent magnitude shift)) = true →
      toReal (pown base (integralValue negativeExponent magnitude shift)) =
        roundAt fmt (toReal base ^ integralValue negativeExponent magnitude shift) :=
    toReal_pown_eq_roundAt base _ hfmt hbase
  unfold integerPowerWith at hfinite ⊢
  dsimp only at hfinite ⊢
  split
  · rw [ite_eq_left ‹_›] at hfinite
    exact hexact hfinite
  · rw [ite_eq_right ‹_›] at hfinite
    split
    · rename_i hunit
      rw [ite_eq_left hunit] at hfinite
      rw [toReal_roundAlgebraicRat fmt hfmt _ hfinite, hreal,
        zpow_integralValue_eq_attemptTarget]
      simp only [Bool.and_eq_true, beq_iff_eq] at hunit
      obtain ⟨hsig, hexp⟩ := hunit
      have hone : (((b.significand : Rat) * 2 ^ b.exponent : Rat)) = 1 := by
        have hsig' : (b.significand : Rat) = 2 ^ (Nat.log2 b.significand) := by
          rw [hsig]; simp [Nat.shiftLeft_eq]
        rw [hsig', ← zpow_natCast, ← zpow_add₀ (by norm_num), hexp, zpow_zero]
      unfold attemptTarget
      simp only [Endpoint.toRat, hone, one_pow, Rat.cast_one, inv_one, ite_self, mul_one]
      split <;> simp
    · rw [ite_eq_right ‹_›] at hfinite
      split
      · rename_i result hsome
        rw [hsome] at hfinite
        obtain ⟨precision, _, hattempt⟩ := List.exists_of_findSome?_eq_some hsome
        rw [toReal_of_attempt hfmt hattempt hfinite, hreal,
          zpow_integralValue_eq_attemptTarget]
      · rename_i hnone
        rw [hnone] at hfinite
        exact hexact hfinite

/--
`integralParts?` finds the decomposition of every dyadic whose unsigned value is a natural
number `value`, and the parts recombine to that number.
-/
theorem integralParts?_of_eq_natCast (y : Numerics.Dyadic) (value : Nat)
    (h : (y.significand : ℝ) * (2 : ℝ) ^ y.exponent = value) :
    ∃ magnitude shift, integralParts? y = some (magnitude, shift) ∧
      magnitude <<< shift = value := by
  unfold integralParts?
  rcases hexp : y.exponent with shift | shift
  · refine ⟨y.significand, shift, rfl, ?_⟩
    rw [hexp, Int.ofNat_eq_natCast, zpow_natCast] at h
    rw [Nat.shiftLeft_eq]
    exact_mod_cast h
  · rw [hexp, zpow_negSucc] at h
    have hsig : y.significand = value * 2 ^ (shift + 1) := by
      have h2 : (y.significand : ℝ) = value * 2 ^ (shift + 1) := by
        rw [← h]; field_simp
      exact_mod_cast h2
    have hmag : y.significand >>> (shift + 1) = value := by
      rw [Nat.shiftRight_eq_div_pow, hsig, Nat.mul_div_cancel _ (by positivity)]
    refine ⟨value, 0, ?_, by simp⟩
    dsimp only
    rw [hmag, Nat.shiftLeft_eq, ← hsig]
    simp

/-- A finite value that compares equal to one denotes one. -/
private theorem toReal_eq_one_of_compare_posOne_eq {fmt : FloatFormat} {x : Model fmt}
    (hx : isFinite x = true) (h : compare x (posOne fmt) = some .eq) : toReal x = 1 := by
  simpa using
    (compare_eq_some_eq_iff_toReal_eq_of_isFinite x (posOne fmt) hx (isFinite_posOne fmt)).mp h

/-- A finite value with a nonzero real value does not compare equal to zero. -/
private theorem compare_zero_ne_eq_of_toReal_ne_zero {fmt : FloatFormat} {x : Model fmt}
    (hx : isFinite x = true) (h : toReal x ≠ 0) : compare x (zero fmt false) ≠ some .eq :=
  fun hc => h (by
    simpa using (compare_eq_some_eq_iff_toReal_eq_of_isFinite x (zero fmt false) hx
      (isFinite_eq_true_of_isZero_eq_true _ (isZero_zero fmt false))).mp hc)

/--
Main correctness theorem for integral exponents: when the base is finite and the exponent is a
finite float with integer value `n`, every finite result of `pow` is the nearest-even rounding of
the real power `toReal base ^ n`. A zero base gives a zero, or overflows for a negative exponent.
-/
theorem toReal_pow_of_eq_intCast {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)
    {base exponent : Model fmt} {n : ℤ} (hbase : isFinite base = true)
    (hexp : isFinite exponent = true)
    (hn : toReal exponent = n) (hfinite : isFinite (pow base exponent) = true) :
    toReal (pow base exponent) = roundAt fmt (toReal base ^ n) := by
  obtain ⟨b, hb⟩ := exists_toDyadic?_of_isFinite hbase
  obtain ⟨y, hy⟩ := exists_toDyadic?_of_isFinite hexp
  have hzeroFinite := isFinite_eq_true_of_isZero_eq_true _ (isZero_zero fmt false)
  have hbaseQuiet : isSignaling base = false :=
    isSignaling_eq_false_of_isNaN_eq_false base (isNaN_eq_false_of_isFinite_eq_true base hbase)
  unfold pow at hfinite ⊢
  by_cases hz : isZero exponent = true
  · have hcond : (isZero exponent && !isSignaling base) = true := by simp [hz, hbaseQuiet]
    rw [ite_eq_left hcond]
    have : (n : ℝ) = 0 := by rw [← hn]; exact toReal_eq_zero_of_isZero exponent hz
    have hn0 : n = 0 := by exact_mod_cast this
    simp [hn0]
  have hcond : ¬ (isZero exponent && !isSignaling base) = true := by simp [hz]
  rw [ite_eq_right hcond] at hfinite ⊢
  by_cases hunit : (compare base (posOne fmt) = some .eq && !isSignaling exponent) = true
  · rw [ite_eq_left hunit]
    simp only [Bool.and_eq_true] at hunit
    simp [toReal_eq_one_of_compare_posOne_eq hbase (of_decide_eq_true hunit.1)]
  rw [ite_eq_right hunit] at hfinite ⊢
  rw [chooseNaN2_none_of_isFinite base exponent hbase hexp] at hfinite ⊢
  dsimp only at hfinite ⊢
  by_cases hexp1 : compare exponent (posOne fmt) = some .eq
  · rw [ite_eq_left hexp1]
    have : (n : ℝ) = 1 := by
      rw [← hn]
      exact toReal_eq_one_of_compare_posOne_eq hexp hexp1
    have hn1 : n = 1 := by exact_mod_cast this
    rw [hn1, zpow_one, roundAt_toReal_eq base hbase]
  rw [ite_eq_right hexp1] at hfinite ⊢
  have hinf : isInfinite exponent = false := isInfinite_eq_false_of_isFinite_eq_true exponent hexp
  rw [ite_eq_right (by simp [hinf])] at hfinite ⊢
  have hbinf : isInfinite base = false := isInfinite_eq_false_of_isFinite_eq_true base hbase
  -- The exponent's unsigned value is the natural number `n.natAbs`.
  have hyreal : y.toReal = n := by rw [← hn, toReal_eq, hy]
  have habs : (y.significand : ℝ) * (2 : ℝ) ^ y.exponent = (n.natAbs : ℝ) := by
    have h := congrArg (fun r : ℝ => |r|) hyreal
    simp only [Numerics.Dyadic.toReal, Numerics.Dyadic.cast_signedSignificand, abs_mul] at h
    rw [Nat.cast_natAbs, Int.cast_abs, ← h]
    have : |(if y.negative = true then (-1 : ℝ) else 1)| = 1 := by split <;> simp
    rw [this, one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  obtain ⟨magnitude, shift, hparts, hvalue⟩ := integralParts?_of_eq_natCast y _ habs
  have hint : integralValue y.negative magnitude shift = n := by
    have hsign : (n : ℝ) = (if y.negative then -1 else 1) * (n.natAbs : ℝ) := by
      rw [← hyreal, ← habs]
      simp [Numerics.Dyadic.toReal, Numerics.Dyadic.cast_signedSignificand]
    unfold integralValue
    rw [hvalue]
    have : (n : ℝ) = ((if y.negative then -(n.natAbs : ℤ) else (n.natAbs : ℤ) : ℤ) : ℝ) := by
      rw [hsign]; split <;> simp
    exact_mod_cast this.symm
  have hpower : integerPower? base exponent =
      some (integerPowerWith exactBitBudget base b y.negative magnitude shift) := by
    simp [integerPower?, hb, hy, hparts]
  have hcompareZero :
      compare base (zero fmt false) = some .eq ↔ toReal base = 0 := by
    simpa using compare_eq_some_eq_iff_toReal_eq_of_isFinite base _ hbase hzeroFinite
  rcases hc : compare base (zero fmt false) with _ | ⟨_ | _ | _⟩ <;>
    simp only [hc] at hfinite ⊢
  case some.eq =>
    have hn0 : n ≠ 0 := fun h => hz <| (isZero_eq_true_iff_toReal_eq_zero exponent hexp).2
      (by rw [hn, h, Int.cast_zero])
    rw [hcompareZero.1 hc, zero_zpow n hn0, roundAt_zero]
    split <;> split <;>
      simp_all [isFinite_nativeOverflow hfmt, -nativeOverflow_eq_signedInf_of_isIEEE,
        -zero_eq_signedZero_of_isIEEE]
  all_goals
    rw [hbinf, ite_eq_right Bool.false_ne_true] at hfinite ⊢
    rw [hpower] at hfinite ⊢
    dsimp only at hfinite ⊢
    rw [toReal_integerPowerWith hfmt exactBitBudget hb y.negative magnitude shift
      hfinite, hint]

/-- The parts found by `integralParts?` recombine to the dyadic's unsigned value. -/
private theorem significand_mul_zpow_eq_of_integralParts?_eq_some {y : Numerics.Dyadic}
    {magnitude shift : Nat}
    (h : integralParts? y = some (magnitude, shift)) :
    (y.significand : ℝ) * (2 : ℝ) ^ y.exponent = ((magnitude <<< shift : Nat) : ℝ) := by
  unfold integralParts? at h
  rcases hexp : y.exponent with s | s <;> rw [hexp] at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Nat.shiftLeft_eq]
    push_cast
    rw [Int.ofNat_eq_natCast, zpow_natCast]
  · dsimp only at h
    split at h
    · rename_i hexact
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hsig : (y.significand : ℝ) = ((y.significand >>> (s + 1) : Nat) : ℝ) * 2 ^ (s + 1) := by
        have h' := beq_iff_eq.mp hexact
        rw [Nat.shiftLeft_eq] at h'
        exact_mod_cast h'.symm
      rw [zpow_negSucc, hsig, Nat.shiftLeft_zero]
      field_simp
    · simp at h

/-- An exponent whose real value is not an integer leaves the integral-power route. -/
theorem integerPower?_eq_none_of_ne_intCast {fmt : FloatFormat} {base exponent : Model fmt}
    (hnonintegral : ∀ n : ℤ, toReal exponent ≠ n) : integerPower? base exponent = none := by
  unfold integerPower?
  split
  · rename_i b y _ hy
    cases hparts : integralParts? y with
    | none => rfl
    | some parts =>
        exfalso
        obtain ⟨magnitude, shift⟩ := parts
        apply hnonintegral (integralValue y.negative magnitude shift)
        have hreal : toReal exponent = y.toReal := by rw [toReal_eq, hy]
        rw [hreal]
        simp only [Numerics.Dyadic.toReal, Numerics.Dyadic.cast_signedSignificand, mul_assoc,
          significand_mul_zpow_eq_of_integralParts?_eq_some hparts, integralValue, Nat.shiftLeft_eq]
        split <;> push_cast <;> ring
  · rfl

/-- The certified power search settles only on a finite positive base and a finite exponent. -/
private theorem operands_of_certified_pow_eq_ok {fmt : FloatFormat} {base exponent : Model fmt}
    {budget : Certified.Budget} {result : Model fmt}
    (h : Transcendentals.Certified.pow base exponent budget = .ok result) :
    isFinite base = true ∧ 0 < toReal base ∧ isFinite exponent = true := by
  unfold Transcendentals.Certified.pow at h
  split at h
  · simp at h
  split at h
  · rename_i a b ha hb
    split at h
    · simp at h
    rename_i hpositive
    simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hpositive
    refine ⟨isFinite_eq_true_of_toDyadic?_some ha, ?_, isFinite_eq_true_of_toDyadic?_some hb⟩
    rw [toReal_eq, ha]
    exact Dyadic.toReal_pos_of_negative_eq_false hpositive.1 hpositive.2
  · simp at h

/-- An exponent whose value is not an integer is not a zero. -/
private theorem isZero_eq_false_of_nonintegral {fmt : FloatFormat} {exponent : Model fmt}
    (hnonintegral : ∀ n : ℤ, toReal exponent ≠ n) : isZero exponent = false := by
  cases hzero : isZero exponent
  · rfl
  · exact absurd (by simpa using toReal_eq_zero_of_isZero exponent hzero) (hnonintegral 0)

/-! ## Rounding with the power of two kept apart -/

/--
Rounding commutes with a power of two between two formats of one precision whose least subnormal
exponents differ by its exponent: if `other` has the fraction width of `fmt` and a least subnormal
exponent lower by `scale`, rounding `x * 2 ^ -scale` in `other` is rounding `x` in `fmt` times
`2 ^ -scale`, in every direction and for every real `x`.
-/
theorem roundAt_mul_two_zpow_neg {fmt other : FloatFormat} {scale : ℤ}
    (hfrac : other.fracWidth = fmt.fracWidth)
    (hmin : other.minSubnormalExponent = fmt.minSubnormalExponent - scale) (x : ℝ)
    (mode : IEEERoundingMode := .nearest) :
    roundAt other (x * 2 ^ (-scale)) mode = roundAt fmt x mode * 2 ^ (-scale) := by
  by_cases hx : x = 0
  · rw [hx, zero_mul, roundAt_zero other mode, roundAt_zero fmt mode, zero_mul]
  rw [roundAt_eq_round, roundAt_eq_round]
  have hcexp : Flocq.cexp Numerics.binaryRadix (fexpOf other) (x * 2 ^ (-scale)) =
      Flocq.cexp Numerics.binaryRadix (fexpOf fmt) x - scale := by
    rw [Flocq.cexp, Flocq.cexp, ← Flocq.bpow_binaryRadix, Flocq.magnitude_mul_bpow _ _ _ hx]
    simp only [fexpOf, Flocq.fltExp, hfrac, hmin]
    omega
  simp only [Flocq.round, Flocq.scaledMantissa, Flocq.toReal, hcexp, Flocq.bpow_binaryRadix]
  have hmantissa : x * 2 ^ (-scale) *
      (2 : ℝ) ^ (-(Flocq.cexp Numerics.binaryRadix (fexpOf fmt) x - scale)) =
        x * 2 ^ (-Flocq.cexp Numerics.binaryRadix (fexpOf fmt) x) := by
    rw [mul_assoc, ← zpow_add₀ two_ne_zero]
    congr 2
    ring
  have hexponent : (2 : ℝ) ^ (Flocq.cexp Numerics.binaryRadix (fexpOf fmt) x - scale) =
      2 ^ Flocq.cexp Numerics.binaryRadix (fexpOf fmt) x * 2 ^ (-scale) := by
    rw [← zpow_add₀ two_ne_zero, sub_eq_add_neg]
  rw [hmantissa, hexponent, mul_assoc]

/--
**Rounding in the rebiased format and back is correct rounding.** For an IEEE descriptor, a
positive real `target` and a comparator of `target * 2 ^ -rebiasScale fmt bias`, every finite
result of `roundRebiased` is the nearest-even rounding of `target`, for every `bias`.
-/
theorem toReal_roundRebiased {fmt : FloatFormat} (hfmt : fmt.isIEEE = true) (bias : ℤ)
    {compare : ℚ → Ordering} {target : ℝ} (htarget : 0 < target)
    (hcompare : ∀ candidate : ℚ,
      compare candidate = cmp (target * 2 ^ (-rebiasScale fmt bias)) (candidate : ℝ))
    (hfinite : isFinite (roundRebiased fmt bias compare) = true) :
    toReal (roundRebiased fmt bias compare) = roundAt fmt target := by
  have hscaled : 0 < target * 2 ^ (-rebiasScale fmt bias) := mul_pos htarget (zpow_pos two_pos _)
  have hround := ComparisonRounding.round_roundsTo (fmt := rebias fmt bias) (mode := .nearest)
    compare hscaled.ne' hcompare
  have hencoding : (rebias fmt bias).encoding = .ieee :=
    FloatFormat.encoding_eq_ieee_of_isIEEE fmt hfmt
  have hmin : (rebias fmt bias).minSubnormalExponent =
      fmt.minSubnormalExponent - rebiasScale fmt bias := by
    have hfrac : (rebias fmt bias).fracWidth = fmt.fracWidth := rfl
    simp only [FloatFormat.minSubnormalExponent, FloatFormat.minNormalExponent, rebiasScale, hfrac,
      Int.ofNat_eq_natCast]
    omega
  unfold roundRebiased at hfinite ⊢
  revert hfinite
  cases hvalue : toRat? (ComparisonRounding.round (rebias fmt bias) compare .nearest) with
  | none =>
      intro hfinite
      simp [isFinite_nativeOverflow hfmt] at hfinite
  | some value =>
      intro hfinite
      dsimp only at hfinite ⊢
      have hrFinite := Algebraic.isFinite_of_toRat?_eq_some hvalue
      have hrValue := Algebraic.toReal_of_toRat?_eq_some hvalue
      have hrange : |roundAt (rebias fmt bias) (target * 2 ^ (-rebiasScale fmt bias)) .nearest| ≤
          toReal (posMaxFinite (rebias fmt bias)) := by
        by_contra hover
        have hoverflow := hround.overflow (not_le.mp hover)
        rw [hoverflow] at hrFinite
        simp [directedOverflow, IEEERoundingMode.overflowRoundsMagnitudeUp,
          isFinite_nativeOverflow_eq, hencoding] at hrFinite
      rw [Transcendentals.Enclosure.toReal_roundEndpoint fmt hfmt value _ hfinite, ← hrValue,
        (hround.finite hrange).2,
        roundAt_mul_two_zpow_neg (fmt := fmt) (other := rebias fmt bias) rfl hmin target, mul_assoc,
        ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, mul_one]
      exact roundAt_of_genericFormat fmt (genericFormat_roundAt fmt target)

/--
**The scaled power is correctly rounded.** For an IEEE descriptor, a finite positive base and a
finite exponent, every finite result of `scaledPow` is the nearest-even rounding of the real power
`toReal base ^ toReal exponent`.
-/
theorem toReal_scaledPow {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)
    {base exponent : Model fmt} (hbase : isFinite base = true) (hpos : 0 < toReal base)
    (hexp : isFinite exponent = true) (hfinite : isFinite (scaledPow base exponent) = true) :
    toReal (scaledPow base exponent) = roundAt fmt (toReal base ^ toReal exponent) := by
  obtain ⟨a, ha⟩ := exists_toDyadic?_of_isFinite hbase
  obtain ⟨y, hy, hyReal⟩ := Algebraic.exists_toRat?_of_isFinite hexp
  have hbaseDyadic : toReal base = a.toReal := by rw [toReal_eq, ha]
  have hnegative : a.negative = false := by
    cases hn : a.negative
    · rfl
    · exfalso
      have := Dyadic.toReal_nonpos_of_negative_eq_true hn
      linarith
  have hsignificand : (0 : ℚ) < a.significand := by
    rcases Nat.eq_zero_or_pos a.significand with hzero | hpositive
    · exfalso
      have : a.toReal = 0 := by
        simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand, hzero]
      linarith
    · exact_mod_cast hpositive
  obtain ⟨hscaled, hsplit⟩ := Transcendentals.Certified.splitTwoPow_spec hsignificand
  have hscaledReal :
      (0 : ℝ) < (Transcendentals.Certified.splitTwoPow (a.significand : ℚ)).1 := by
    exact_mod_cast hscaled
  have hbaseReal : toReal base =
      ((Transcendentals.Certified.splitTwoPow (a.significand : ℚ)).1 : ℝ) *
        2 ^ ((Transcendentals.Certified.splitTwoPow (a.significand : ℚ)).2 + a.exponent) := by
    rw [hbaseDyadic, zpow_add₀ two_ne_zero, ← mul_assoc, hsplit]
    simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand, hnegative]
  unfold scaledPow at hfinite ⊢
  simp only [ha, hy] at hfinite ⊢
  refine toReal_roundRebiased hfmt _ (Real.rpow_pos_of_pos hpos _) (fun candidate => ?_) hfinite
  rw [Numerics.RationalPower.compareScaled_eq_real _ _ _ _ hscaled, hbaseReal, hyReal]
  congr 1
  rw [Real.mul_rpow hscaledReal.le (zpow_nonneg (by norm_num) _), ← Real.rpow_intCast,
    ← Real.rpow_mul (by norm_num), mul_assoc, ← Real.rpow_intCast 2 (-_),
    ← Real.rpow_add two_pos]
  congr 2
  push_cast
  ring

/--
At a finite positive base other than one and a finite exponent whose value is not an integer,
`pow` is the result of the certified search when it settles, positive overflow for a certified
range failure, the nearest-even `Transcendentals.CorrectlyRounded.pow` for a descriptor the search
does not support, and `scaledPow` for every other failure.
-/
private theorem pow_eq_of_nonintegral {fmt : FloatFormat} {base exponent : Model fmt}
    (hbase : isFinite base = true) (hpos : 0 < toReal base) (hexp : isFinite exponent = true)
    (hone : compare base (posOne fmt) ≠ some .eq)
    (hnonintegral : ∀ n : ℤ, toReal exponent ≠ n) :
    pow base exponent =
      match Transcendentals.Certified.pow base exponent certifiedBudget with
      | .ok result => result
      | .error .range => nativeOverflow fmt false
      | .error .unsupportedFormat => (Transcendentals.CorrectlyRounded.pow base exponent).value
      | .error _ => scaledPow base exponent := by
  have hexpZero : isZero exponent = false := isZero_eq_false_of_nonintegral hnonintegral
  unfold pow
  rw [ite_eq_right (by simp [hexpZero]), ite_eq_right (by simp [hone]),
    chooseNaN2_none_of_isFinite base exponent hbase hexp]
  dsimp only
  have hexpOne : compare exponent (posOne fmt) ≠ some .eq := fun h =>
    hnonintegral 1 (by simpa using toReal_eq_one_of_compare_posOne_eq hexp h)
  rw [ite_eq_right hexpOne,
    ite_eq_right (by simp [isInfinite_eq_false_of_isFinite_eq_true exponent hexp])]
  split
  · rename_i hc
    exact absurd hc (compare_zero_ne_eq_of_toReal_ne_zero hbase hpos.ne')
  · rw [ite_eq_right (by simp [isInfinite_eq_false_of_isFinite_eq_true base hbase]),
      integerPower?_eq_none_of_ne_intCast hnonintegral]
    dsimp only
    rw [signBit_eq_false_of_toReal_pos hbase hpos, ite_eq_right Bool.false_ne_true]
    rfl

/-- At a finite base equal to one and a finite exponent that is not zero, `pow` is one. -/
private theorem pow_eq_posOne {fmt : FloatFormat} {base exponent : Model fmt}
    (hexp : isFinite exponent = true) (hexpZero : isZero exponent = false)
    (hone : compare base (posOne fmt) = some .eq) : pow base exponent = posOne fmt := by
  have hquiet : isSignaling exponent = false :=
    isSignaling_eq_false_of_isNaN_eq_false exponent (isNaN_eq_false_of_isFinite_eq_true _ hexp)
  unfold pow
  rw [ite_eq_right (by simp [hexpZero]), ite_eq_left (by simp [hone, hquiet])]

/--
Main correctness theorem for non-integral exponents: for an exponent whose value is not an
integer, whenever the certified enclosure search `Transcendentals.Certified.pow` succeeds, `pow`
returns a finite nearest-even rounding of the real power `toReal base ^ toReal exponent`. The
search succeeds only for an IEEE descriptor, a finite positive base, and a finite exponent.
-/
theorem pow_spec_of_certified {fmt : FloatFormat} {base exponent : Model fmt}
    (hnonintegral : ∀ n : ℤ, toReal exponent ≠ n)
    (hsettled :
      (Transcendentals.Certified.pow base exponent certifiedBudget).isOk = true) :
    isFinite (pow base exponent) = true ∧
      toReal (pow base exponent) = roundAt fmt (toReal base ^ toReal exponent) := by
  obtain ⟨result, hresult⟩ : ∃ result,
      Transcendentals.Certified.pow base exponent certifiedBudget = .ok result := by
    cases h : Transcendentals.Certified.pow base exponent certifiedBudget with
    | error _ => simp [h, Except.isOk, Except.toBool] at hsettled
    | ok result => exact ⟨result, rfl⟩
  obtain ⟨hbase, hpositive, hexp⟩ := operands_of_certified_pow_eq_ok hresult
  by_cases hunit : compare base (posOne fmt) = some .eq
  · have hexpZero : isZero exponent = false := isZero_eq_false_of_nonintegral hnonintegral
    rw [pow_eq_posOne hexp hexpZero hunit]
    simp [toReal_eq_one_of_compare_posOne_eq hbase hunit]
  rw [pow_eq_of_nonintegral hbase hpositive hexp hunit hnonintegral, hresult]
  exact ⟨Transcendentals.Certified.isFinite_of_pow_eq_ok hresult,
    Transcendentals.Certified.toReal_of_pow_eq_ok hresult⟩

/--
**`pow` of a positive base is correctly rounded.** For an IEEE descriptor, a finite positive base
and a finite exponent, integral or not, every finite result of `pow` is the nearest-even rounding
of the real power `toReal base ^ toReal exponent`. No search has to settle: where the certified
search does not, the result is that of `scaledPow` (`toReal_scaledPow`).
-/
theorem toReal_pow_of_pos {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)
    {base exponent : Model fmt} (hbase : isFinite base = true) (hpos : 0 < toReal base)
    (hexp : isFinite exponent = true) (hfinite : isFinite (pow base exponent) = true) :
    toReal (pow base exponent) = roundAt fmt (toReal base ^ toReal exponent) := by
  by_cases hintegral : ∃ n : ℤ, toReal exponent = n
  · obtain ⟨n, hn⟩ := hintegral
    rw [toReal_pow_of_eq_intCast hfmt hbase hexp hn hfinite, hn, Real.rpow_intCast]
  have hnonintegral : ∀ n : ℤ, toReal exponent ≠ n := fun n hn => hintegral ⟨n, hn⟩
  by_cases hunit : compare base (posOne fmt) = some .eq
  · have hexpZero : isZero exponent = false := isZero_eq_false_of_nonintegral hnonintegral
    rw [pow_eq_posOne hexp hexpZero hunit]
    simp [toReal_eq_one_of_compare_posOne_eq hbase hunit]
  rw [pow_eq_of_nonintegral hbase hpos hexp hunit hnonintegral] at hfinite ⊢
  obtain ⟨p, hp, hpReal⟩ := Algebraic.exists_toRat?_of_isFinite hbase
  obtain ⟨q, hq, hqReal⟩ := Algebraic.exists_toRat?_of_isFinite hexp
  have hpPos : 0 < p := by exact_mod_cast hpReal ▸ hpos
  have hcorrect (hfinite' : isFinite (Transcendentals.CorrectlyRounded.pow base exponent).value =
      true) :
      toReal (Transcendentals.CorrectlyRounded.pow base exponent).value =
        roundAt fmt (toReal base ^ toReal exponent) := by
    have h := Transcendentals.CorrectlyRounded.pow_roundsTo_of_pos (mode := .nearest) hp hq hpPos
    rw [hpReal, hqReal]
    by_cases hrange : |roundAt fmt ((p : ℝ) ^ (q : ℝ)) .nearest| ≤ toReal (posMaxFinite fmt)
    · exact (h.finite hrange).2
    · rw [h.overflow (not_le.mp hrange)] at hfinite'
      simp [directedOverflow, IEEERoundingMode.overflowRoundsMagnitudeUp,
        isFinite_nativeOverflow hfmt] at hfinite'
  cases hc : Transcendentals.Certified.pow base exponent certifiedBudget with
  | ok result => exact Transcendentals.Certified.toReal_of_pow_eq_ok hc
  | error failure =>
      rw [hc] at hfinite
      cases failure <;> simp only at hfinite ⊢
      case range => simp [isFinite_nativeOverflow hfmt] at hfinite
      case unsupportedFormat => exact hcorrect hfinite
      all_goals exact toReal_scaledPow hfmt hbase hpos hexp hfinite

/-- Positive one is the rounding of one in every direction. -/
private theorem posOne_roundsTo (fmt : FloatFormat) (mode : IEEERoundingMode) :
    RoundsTo fmt mode 1 false (posOne fmt) where
  finite _ := ⟨isFinite_posOne fmt, by simp⟩
  overflow h := by
    have hle := abs_toReal_le_posMaxFinite_of_isFinite (posOne fmt) (isFinite_posOne fmt)
    simp only [roundAt_one, abs_one, toReal_posOne] at h hle
    exact absurd h (not_lt.mpr hle)
  signBit _ := by simp [posOne]

/--
**`pow` at a non-integral exponent on the other descriptors.** For a format descriptor other than
an IEEE one (a format without an infinity such as OCP E4M3, a format with one zero such as ONNX
E4M3FNUZ, or a format in which every encoding is finite), a finite positive base and a finite
exponent whose value is not an integer, `pow` meets the contract `RoundsTo` to nearest for the
real power: the certified search does not run there, and the result is that of
`Transcendentals.CorrectlyRounded.pow`.
-/
theorem pow_roundsTo_of_not_isIEEE {fmt : FloatFormat} (hfmt : fmt.isIEEE = false)
    {base exponent : Model fmt} {p q : ℚ} (hx : toRat? base = some p)
    (hy : toRat? exponent = some q) (hp : 0 < p) (hnonintegral : ∀ n : ℤ, (q : ℝ) ≠ n) :
    RoundsTo fmt .nearest ((p : ℝ) ^ (q : ℝ)) false (pow base exponent) := by
  have hbase := Algebraic.isFinite_of_toRat?_eq_some hx
  have hexp := Algebraic.isFinite_of_toRat?_eq_some hy
  have hbaseReal := Algebraic.toReal_of_toRat?_eq_some hx
  have hexpReal := Algebraic.toReal_of_toRat?_eq_some hy
  by_cases hunit : compare base (posOne fmt) = some .eq
  · have hexpZero : isZero exponent = false :=
      isZero_eq_false_of_nonintegral fun n => by rw [hexpReal]; exact hnonintegral n
    have hpOne : (p : ℝ) = 1 := by
      rw [← hbaseReal]
      exact toReal_eq_one_of_compare_posOne_eq hbase hunit
    rw [pow_eq_posOne hexp hexpZero hunit, hpOne, Real.one_rpow]
    exact posOne_roundsTo fmt .nearest
  have hunsupported : Transcendentals.Certified.pow base exponent certifiedBudget =
      .error .unsupportedFormat := by
    simp [Transcendentals.Certified.pow, hfmt]
  rw [pow_eq_of_nonintegral hbase (by rw [hbaseReal]; exact_mod_cast hp) hexp hunit
    (by rwa [hexpReal]), hunsupported]
  exact Transcendentals.CorrectlyRounded.pow_roundsTo_of_pos hx hy hp

end FloatLib.Floats.Formats.BinaryInterchange.Model.Power
