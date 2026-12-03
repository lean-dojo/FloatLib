/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.DirectedEnclosureProof
public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.DirectedRange
public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.Limit
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.MixedError.Attribute
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Through
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Enclosure.Proof
public import FloatLib.Numerics.Order.Search.Proof

/-!
# What `roundLimit` returns

For an IEEE descriptor, a sequence of enclosures that converges to the real `x`, and every
rounding direction:

* `roundReal_eq_of_settleRounding?`: an encoding that `settleRounding?` accepts from an enclosure
  of `x` is `x` rounded once. `roundReal_eq_of_nearestEnclosure?` is the part for the fast test
  to nearest even.
* `roundReal_eq_of_roundLimit`: a certified result of `roundLimit` is `x` rounded once.
* `exists_roundReal_eq_roundLimit`: every result is the rounding of a real that lies in one of
  the enclosures and within half of `limitTolerance fmt` of `x`. With a certificate that real is
  `x`.
* `roundLimit_rounding`: so a finite result to nearest has the mixed error of one rounding with
  twice the underflow allowance, `u |x| + 2 η`, with or without a certificate.
  `roundLimit_finite_rounding` gives the finiteness and the same bound in every direction when
  the enclosures stay within the largest finite magnitude, and
  `roundLimit_finite_rounding_of_abs_le` when the limit is at least half the tolerance below
  it.

The sign premise `SignOf sign x` is what `sign` promises about `x`.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model.AlgebraicRounding

open FloatLib.Numerics

variable {fmt : FloatFormat}

/-- What the argument `sign` of `settleRounding?` and `roundLimit` says about the real `x`:
`some negative` says that `x` is nonzero and negative exactly when `negative` holds, and `none`
says nothing. -/
def SignOf (sign : Option Bool) (x : ℝ) : Prop :=
  ∀ negative, sign = some negative → x ≠ 0 ∧ negative = decide (x < 0)

/-- No promise about the sign holds of every real. -/
theorem signOf_none (x : ℝ) : SignOf none x := fun _ h => nomatch h

/-- A positive real has the sign `some false`. -/
theorem signOf_of_pos {x : ℝ} (hx : 0 < x) : SignOf (some false) x := fun negative h => by
  rw [← Option.some.inj h]
  exact ⟨hx.ne', (decide_eq_false (not_lt.mpr hx.le)).symm⟩

/-- A negative real has the sign `some true`. -/
theorem signOf_of_neg {x : ℝ} (hx : x < 0) : SignOf (some true) x := fun negative h => by
  rw [← Option.some.inj h]
  exact ⟨hx.ne, (decide_eq_true hx).symm⟩

/--
An encoding that `nearestEnclosure?` accepts from an enclosure of `x` is the rounding of `x` to
nearest even: it is finite with the value of the grid rounding, and it has the sign of `x`.
-/
theorem roundReal_eq_of_nearestEnclosure? {mode : IEEERoundingMode}
    {interval : RationalInterval} {x : ℝ} {result : Model fmt} (hx : interval.Contains x)
    (h : nearestEnclosure? fmt mode interval = some result) (zeroSign : Bool := false) :
    roundReal fmt mode x zeroSign = result := by
  unfold nearestEnclosure? at h
  split at h
  · rename_i hcondition
    obtain ⟨rfl, hsign⟩ := hcondition
    have hsignReal : (0 : ℝ) < interval.lo ∨ (interval.hi : ℝ) < 0 := by exact_mod_cast hsign
    have hx0 : x ≠ 0 := by
      rcases hsignReal with hs | hs
      · exact (hs.trans_le hx.1).ne'
      · exact (hx.2.trans_lt hs).ne
    obtain ⟨hfmt, hfinite, hlower, -⟩ := Transcendentals.Enclosure.accepted h
    have hvalue := Transcendentals.Enclosure.toReal_eq_roundAt_of_round?_eq_some hx h
    have hsignBit : signBit result = decide (x < 0) := by
      rw [← hlower, Transcendentals.Enclosure.roundEndpoint,
        signBit_roundRatScaled hfmt _ _ _ _ interval.lo.den_ne_zero, decide_eq_decide]
      rcases hsignReal with hs | hs
      · have hlo : ¬interval.lo < 0 := not_lt.mpr (by exact_mod_cast hs.le)
        exact ⟨fun hneg => absurd hneg hlo,
          fun hneg => absurd (hs.trans_le hx.1) (not_lt.mpr hneg.le)⟩
      · have hlo : interval.lo < 0 := by
          have hreal : (interval.lo : ℝ) < 0 := (hx.1.trans hx.2).trans_lt hs
          exact_mod_cast hreal
        exact ⟨fun _ => hx.2.trans_lt hs, fun _ => hlo⟩
    have hcontract : RoundsTo fmt .nearest x (decide (x < 0)) result :=
      ⟨fun _ => ⟨hfinite, hvalue⟩,
        fun hbeyond => absurd (hvalue ▸ abs_toReal_le_posMaxFinite_of_isFinite result hfinite)
          (not_le.mpr hbeyond),
        fun _ => hsignBit⟩
    exact (roundReal_roundsTo .nearest hx0 zeroSign).unique hcontract
  · simp at h

/--
For an IEEE descriptor, an encoding that `settleRounding?` accepts from an enclosure of `x` is
the rounding of `x` in the direction `mode`.
-/
theorem roundReal_eq_of_settleRounding? (hfmt : fmt.isIEEE = true) (mode : IEEERoundingMode)
    {sign : Option Bool} {interval : RationalInterval} {x : ℝ} {result : Model fmt}
    (hx : interval.Contains x) (hsign : SignOf sign x)
    (h : settleRounding? fmt mode sign interval = some result) (zeroSign : Bool := false) :
    roundReal fmt mode x zeroSign = result := by
  unfold settleRounding? at h
  split at h
  · rename_i accepted haccepted
    rw [← Option.some.inj h]
    exact roundReal_eq_of_nearestEnclosure? hx haccepted zeroSign
  · split at h
    · rename_i accepted haccepted
      rw [← Option.some.inj h]
      exact roundReal_eq_of_roundEnclosure? hfmt mode hx haccepted zeroSign
    · split at h
      · rename_i negative
        obtain ⟨hne, hnegative⟩ := hsign negative rfl
        split at h
        · rename_i hbounds
          have hlo : -Flocq.bpow binaryRadix (lowerExponent fmt) < (interval.lo : ℝ) := by
            rw [← cast_powerOfTwo]
            exact_mod_cast hbounds.1
          have hhi : (interval.hi : ℝ) < Flocq.bpow binaryRadix (lowerExponent fmt) := by
            rw [← cast_powerOfTwo]
            exact_mod_cast hbounds.2
          rw [← Option.some.inj h, hnegative]
          exact roundReal_of_lt_lowerExponent mode hne
            (abs_lt.mpr ⟨hlo.trans_le hx.1, hx.2.trans_lt hhi⟩) zeroSign
        · simp at h
      · simp at h

/--
What `roundLimit` returns: an encoding that `settleRounding?` accepts from one of the enclosures,
with the certificate, or the rounding of the midpoint of an enclosure that `settleRounding?`
does not settle and that is at most `limitTolerance fmt` wide, without it.
-/
theorem roundLimit_cases (fmt : FloatFormat) (mode : IEEERoundingMode)
    (intervals : Nat → RationalInterval)
    (converges : ∃ x : ℝ, RationalInterval.Converges intervals x) (sign : Option Bool)
    (precision : Nat) :
    (∃ n result, settleRounding? fmt mode sign (intervals n) = some result ∧
        roundLimit fmt mode intervals converges sign precision = (result, true)) ∨
      ∃ n, (intervals n).hi - (intervals n).lo ≤ limitTolerance fmt ∧
        roundLimit fmt mode intervals converges sign precision =
          (roundRat fmt mode (((intervals n).lo + (intervals n).hi) / 2), false) := by
  have hlevel := Nat.find_spec (exists_settled_or_narrow fmt mode sign converges precision)
  rw [← findLeast_eq_find] at hlevel
  unfold roundLimit
  split
  · rename_i result hresult
    exact Or.inl ⟨precision, result, hresult, rfl⟩
  · dsimp only
    split
    · rename_i result hresult
      exact Or.inl ⟨_, result, hresult, rfl⟩
    · rename_i hnone
      rw [hnone] at hlevel
      exact Or.inr ⟨_, hlevel.resolve_left (by simp), rfl⟩

/--
**A certified result is the real rounded once.** For an IEEE descriptor and enclosures that
converge to `x`, a result of `roundLimit` with its certificate is the rounding of `x` in the
direction `mode`.
-/
theorem roundReal_eq_of_roundLimit (hfmt : fmt.isIEEE = true) (mode : IEEERoundingMode)
    {intervals : Nat → RationalInterval} {x : ℝ} (hx : RationalInterval.Converges intervals x)
    {sign : Option Bool} (hsign : SignOf sign x)
    (converges : ∃ x : ℝ, RationalInterval.Converges intervals x) (precision : Nat)
    (hcertified : (roundLimit fmt mode intervals converges sign precision).2 = true)
    (zeroSign : Bool := false) :
    roundReal fmt mode x zeroSign = (roundLimit fmt mode intervals converges sign precision).1 := by
  rcases roundLimit_cases fmt mode intervals converges sign precision with
    ⟨n, result, hresult, hvalue⟩ | ⟨n, -, hvalue⟩
  · rw [hvalue]
    exact roundReal_eq_of_settleRounding? hfmt mode (hx.contains n) hsign hresult zeroSign
  · rw [hvalue] at hcertified
    exact absurd hcertified (by simp)

/--
**Every result is the rounding of a real next to the limit.** For an IEEE descriptor and
enclosures that converge to `x`, the result of `roundLimit` is the rounding, in the direction
`mode`, of a real `m` that lies in one of the enclosures and within half the tolerance of `x`.
With a certificate `m` is `x`, and without one it is the midpoint of the last enclosure.
-/
theorem exists_roundReal_eq_roundLimit (hfmt : fmt.isIEEE = true) (mode : IEEERoundingMode)
    {intervals : Nat → RationalInterval} {x : ℝ} (hx : RationalInterval.Converges intervals x)
    {sign : Option Bool} (hsign : SignOf sign x)
    (converges : ∃ x : ℝ, RationalInterval.Converges intervals x) (precision : Nat) :
    ∃ (m : ℝ) (n : Nat), (intervals n).Contains m ∧ |m - x| ≤ (limitTolerance fmt : ℝ) / 2 ∧
      roundReal fmt mode m = (roundLimit fmt mode intervals converges sign precision).1 := by
  have htolerance : (0 : ℝ) ≤ (limitTolerance fmt : ℝ) / 2 := by
    have h : (0 : ℝ) < (limitTolerance fmt : ℝ) := by exact_mod_cast limitTolerance_pos fmt
    linarith
  rcases roundLimit_cases fmt mode intervals converges sign precision with
    ⟨n, result, hresult, hvalue⟩ | ⟨n, hwidth, hvalue⟩
  · rw [hvalue]
    exact ⟨x, n, hx.contains n, by simpa using htolerance,
      roundReal_eq_of_settleRounding? hfmt mode (hx.contains n) hsign hresult⟩
  · rw [hvalue]
    have hcontains := hx.contains n
    have hwidthReal : ((intervals n).hi : ℝ) - (intervals n).lo ≤ (limitTolerance fmt : ℝ) := by
      exact_mod_cast hwidth
    have hle := hcontains.1.trans hcontains.2
    refine ⟨((((intervals n).lo + (intervals n).hi) / 2 : ℚ) : ℝ), n, ?_, ?_,
      (roundRat_eq_roundReal fmt mode _).symm⟩
    · constructor <;> push_cast <;> linarith
    · push_cast
      rw [abs_le]
      constructor <;> linarith [hcontains.1, hcontains.2]

/-- The tolerance of `roundLimit` is at most one. -/
theorem limitTolerance_le_one (fmt : FloatFormat) : (limitTolerance fmt : ℝ) ≤ 1 := by
  have hexponent : fmt.minSubnormalExponent - 1 - 64 ≤ 0 := by
    have := fmt.exponentBias_pos
    simp only [FloatFormat.minSubnormalExponent, FloatFormat.minNormalExponent,
      Int.ofNat_eq_natCast]
    omega
  rw [limitTolerance, cast_powerOfTwo, lowerExponent]
  change (2 : ℝ) ^ (fmt.minSubnormalExponent - 1 - 64) ≤ 1
  exact zpow_le_one_of_nonpos₀ (by norm_num) hexponent

/-- Twice the tolerance of `roundLimit` is at most the underflow allowance of every direction. -/
theorem two_mul_limitTolerance_le_underflowErrorIn (fmt : FloatFormat)
    (mode : IEEERoundingMode) :
    2 * (limitTolerance fmt : ℝ) ≤ underflowErrorIn fmt mode := by
  have hhalf : (1 : ℝ) ≤ mode.halfUlps := by exact_mod_cast IEEERoundingMode.halfUlps_pos mode
  have hpos := underflowErrorAt_pos fmt
  have hle : 2 * (limitTolerance fmt : ℝ) ≤ underflowErrorAt fmt := by
    rw [limitTolerance, cast_powerOfTwo, underflowErrorAt_eq, lowerExponent]
    change 2 * (2 : ℝ) ^ (fmt.minSubnormalExponent - 1 - 64) ≤ _
    calc 2 * (2 : ℝ) ^ (fmt.minSubnormalExponent - 1 - 64)
        = (2 : ℝ) ^ (fmt.minSubnormalExponent - 1 - 64 + 1) := by
          rw [zpow_add_one₀ (by norm_num)]
          ring
      _ ≤ (2 : ℝ) ^ (fmt.minSubnormalExponent - 1) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
  calc 2 * (limitTolerance fmt : ℝ) ≤ underflowErrorAt fmt := hle
    _ ≤ mode.halfUlps * underflowErrorAt fmt := le_mul_of_one_le_left hpos.le hhalf

/-- The grid rounding of a real within half the tolerance of `x` is within the unit roundoff of
the direction times `|x|`, plus twice its underflow allowance, of `x`. -/
private theorem abs_roundAt_sub_le_of_near (fmt : FloatFormat) (mode : IEEERoundingMode)
    {m x : ℝ} (hm : |m - x| ≤ (limitTolerance fmt : ℝ) / 2) :
    |roundAt fmt m mode - x| ≤
      unitRoundoffIn fmt mode * |x| + 2 * underflowErrorIn fmt mode := by
  have hround := abs_roundAt_sub_le_mode fmt m mode
  have htolerance := two_mul_limitTolerance_le_underflowErrorIn fmt mode
  have hu0 : 0 ≤ unitRoundoffIn fmt mode := by
    unfold unitRoundoffIn
    exact mul_nonneg (Nat.cast_nonneg _) (unitRoundoffAt_pos fmt).le
  have hu2 : unitRoundoffIn fmt mode ≤ 2 := by
    unfold unitRoundoffIn
    have hhalf : (mode.halfUlps : ℝ) ≤ 2 := by
      cases mode <;> simp [IEEERoundingMode.halfUlps]
    calc (mode.halfUlps : ℝ) * unitRoundoffAt fmt ≤ 2 * 1 :=
          mul_le_mul hhalf (unitRoundoffAt_lt_one fmt).le (unitRoundoffAt_pos fmt).le
            (by norm_num)
      _ = 2 := by norm_num
  have hmabs : |m| ≤ |x| + (limitTolerance fmt : ℝ) / 2 := by
    calc |m| = |m - x + x| := by rw [sub_add_cancel]
      _ ≤ |m - x| + |x| := abs_add_le _ _
      _ ≤ |x| + (limitTolerance fmt : ℝ) / 2 := by linarith
  have hpos : (0 : ℝ) ≤ (limitTolerance fmt : ℝ) := by
    exact_mod_cast (limitTolerance_pos fmt).le
  calc |roundAt fmt m mode - x| = |roundAt fmt m mode - m + (m - x)| := by ring_nf
    _ ≤ |roundAt fmt m mode - m| + |m - x| := abs_add_le _ _
    _ ≤ unitRoundoffIn fmt mode * |m| + underflowErrorIn fmt mode +
          (limitTolerance fmt : ℝ) / 2 := by linarith
    _ ≤ unitRoundoffIn fmt mode * (|x| + (limitTolerance fmt : ℝ) / 2) +
          underflowErrorIn fmt mode + (limitTolerance fmt : ℝ) / 2 := by
        have := mul_le_mul_of_nonneg_left hmabs hu0
        linarith
    _ ≤ unitRoundoffIn fmt mode * |x| + 2 * underflowErrorIn fmt mode := by
        have hprod : unitRoundoffIn fmt mode * ((limitTolerance fmt : ℝ) / 2) ≤
            2 * ((limitTolerance fmt : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hu2 (by linarith)
        nlinarith

/--
**The error of a result of `roundLimit`, to nearest.** For an IEEE descriptor and enclosures that
converge to `x`, a finite result in one of the two directions to nearest is within
`u |x| + 2 η` of `x`, with the unit roundoff `u` and the underflow allowance `η` of the
direction, with or without a certificate.
-/
theorem roundLimit_rounding (hfmt : fmt.isIEEE = true) {mode : IEEERoundingMode}
    (hmode : mode = .nearest ∨ mode = .nearestAway)
    {intervals : Nat → RationalInterval} {x : ℝ} (hx : RationalInterval.Converges intervals x)
    {sign : Option Bool} (hsign : SignOf sign x)
    (converges : ∃ x : ℝ, RationalInterval.Converges intervals x) (precision : Nat)
    (hfinite : isFinite (roundLimit fmt mode intervals converges sign precision).1 = true) :
    MixedError (toReal (roundLimit fmt mode intervals converges sign precision).1) x
      (unitRoundoffIn fmt mode) (2 * underflowErrorIn fmt mode) := by
  obtain ⟨m, n, -, hm, hresult⟩ :=
    exists_roundReal_eq_roundLimit hfmt mode hx hsign converges precision
  rw [← hresult] at hfinite ⊢
  have hencoding : fmt.encoding ≠ .finite := by
    simp [FloatFormat.encoding_eq_ieee_of_isIEEE fmt hfmt]
  rw [toReal_roundReal_of_isFinite hencoding hmode hfinite]
  have hu0 : 0 ≤ unitRoundoffIn fmt mode := by
    unfold unitRoundoffIn
    exact mul_nonneg (Nat.cast_nonneg _) (unitRoundoffAt_pos fmt).le
  have hη0 : 0 ≤ underflowErrorIn fmt mode := by
    unfold underflowErrorIn
    exact mul_nonneg (Nat.cast_nonneg _) (underflowErrorAt_pos fmt).le
  exact ⟨hu0, by linarith, abs_roundAt_sub_le_of_near fmt mode hm⟩

/-- The rounding of a real of at most the largest finite magnitude that is within half the
tolerance of `x` is finite and within `u |x| + 2 η` of `x`, in every direction. -/
private theorem finite_rounding_of_near (fmt : FloatFormat) (mode : IEEERoundingMode) {m x : ℝ}
    (hm : |m - x| ≤ (limitTolerance fmt : ℝ) / 2) (hrange : |m| ≤ toReal (posMaxFinite fmt)) :
    isFinite (roundReal fmt mode m) = true ∧
      MixedError (toReal (roundReal fmt mode m)) x (unitRoundoffIn fmt mode)
        (2 * underflowErrorIn fmt mode) := by
  obtain ⟨hfinite, hvalue⟩ := roundReal_finite_roundAt (fmt := fmt) mode hrange
  refine ⟨hfinite, ?_⟩
  rw [hvalue]
  have hu0 : 0 ≤ unitRoundoffIn fmt mode := by
    unfold unitRoundoffIn
    exact mul_nonneg (Nat.cast_nonneg _) (unitRoundoffAt_pos fmt).le
  have hη0 : 0 ≤ underflowErrorIn fmt mode := by
    unfold underflowErrorIn
    exact mul_nonneg (Nat.cast_nonneg _) (underflowErrorAt_pos fmt).le
  exact ⟨hu0, by linarith, abs_roundAt_sub_le_of_near fmt mode hm⟩

/--
**A result of `roundLimit` within the range.** For an IEEE descriptor, enclosures that converge
to `x` and all lie within the largest finite magnitude, and every direction: the result is
finite and within `u |x| + 2 η` of `x`.
-/
theorem roundLimit_finite_rounding (hfmt : fmt.isIEEE = true) (mode : IEEERoundingMode)
    {intervals : Nat → RationalInterval} {x : ℝ} (hx : RationalInterval.Converges intervals x)
    {sign : Option Bool} (hsign : SignOf sign x)
    (converges : ∃ x : ℝ, RationalInterval.Converges intervals x) (precision : Nat)
    (hrange : ∀ n, -toReal (posMaxFinite fmt) ≤ (intervals n).lo ∧
      ((intervals n).hi : ℝ) ≤ toReal (posMaxFinite fmt)) :
    isFinite (roundLimit fmt mode intervals converges sign precision).1 = true ∧
      MixedError (toReal (roundLimit fmt mode intervals converges sign precision).1) x
        (unitRoundoffIn fmt mode) (2 * underflowErrorIn fmt mode) := by
  obtain ⟨m, n, hcontains, hm, hresult⟩ :=
    exists_roundReal_eq_roundLimit hfmt mode hx hsign converges precision
  rw [← hresult]
  exact finite_rounding_of_near fmt mode hm
    (abs_le.mpr ⟨(hrange n).1.trans hcontains.1, hcontains.2.trans (hrange n).2⟩)

/--
**A result of `roundLimit` for a limit within the range.** For an IEEE descriptor, enclosures
that converge to a real `x` whose magnitude is at least half the tolerance below the largest
finite number, and every direction: the result is finite and within `u |x| + 2 η` of `x`. The
enclosures themselves may be unbounded.
-/
theorem roundLimit_finite_rounding_of_abs_le (hfmt : fmt.isIEEE = true)
    (mode : IEEERoundingMode) {intervals : Nat → RationalInterval} {x : ℝ}
    (hx : RationalInterval.Converges intervals x) {sign : Option Bool} (hsign : SignOf sign x)
    (converges : ∃ x : ℝ, RationalInterval.Converges intervals x) (precision : Nat)
    (hrange : |x| + (limitTolerance fmt : ℝ) / 2 ≤ toReal (posMaxFinite fmt)) :
    isFinite (roundLimit fmt mode intervals converges sign precision).1 = true ∧
      MixedError (toReal (roundLimit fmt mode intervals converges sign precision).1) x
        (unitRoundoffIn fmt mode) (2 * underflowErrorIn fmt mode) := by
  obtain ⟨m, n, -, hm, hresult⟩ :=
    exists_roundReal_eq_roundLimit hfmt mode hx hsign converges precision
  rw [← hresult]
  refine finite_rounding_of_near fmt mode hm ?_
  calc |m| = |m - x + x| := by rw [sub_add_cancel]
    _ ≤ |m - x| + |x| := abs_add_le _ _
    _ ≤ toReal (posMaxFinite fmt) := by linarith

end FloatLib.Floats.Formats.BinaryInterchange.Model.AlgebraicRounding
