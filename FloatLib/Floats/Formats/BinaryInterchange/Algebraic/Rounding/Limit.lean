/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.Certificate
public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.DirectedEnclosure
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Enclosure.Runtime
public import FloatLib.Numerics.Enclosure.Rational.Converges
public import FloatLib.Numerics.Order.Search.Runtime

/-!
# Rounding the limit of a convergent sequence of enclosures

A real number is often known only as the limit of rational enclosures: a series with a bound on
its tail, a product of such series, a constant like `2 / √π`. `roundLimit` rounds such a real to
a binary format in any `IEEERoundingMode`, and it always returns. The statements about its
result are for an IEEE descriptor, enclosures that converge to the real `v`, and a sign that is
the sign of `v` where one is given.

* It tests the enclosures at the precisions `precision`, `2 * (precision + 1)`,
  `4 * (precision + 1)`, and so on with `settleRounding?`. The first one that decides the
  rounding gives the result, and the result is *certified*: it is `v` rounded once
  (`roundReal_eq_of_roundLimit`). The test is Ziv's, `roundEnclosure?`, with the faster
  `nearestEnclosure?` in front of it for a finite result to nearest even. For a real known to be
  nonzero with a given sign it also accepts an enclosure within half the least positive number
  of zero, which no positive rational lower bound has to witness.
* The enclosures of a real on a rounding boundary can straddle it at every precision. So after the
  first enclosure, which only Ziv's test reads, the search also stops at the first enclosure of
  width at most `limitTolerance fmt`, `2 ^ 64` times below half the least positive number. The
  result is then the rounding of the midpoint of that enclosure, without a certificate. The midpoint
  is within half the tolerance of `v` (`exists_roundReal_eq_roundLimit`), so the error is that of
  one rounding plus half the tolerance (`roundLimit_rounding`).

The search ends because the sequence converges: its widths tend to zero, so one of them is below
the tolerance. `roundLimit` takes that fact as a proof, which costs nothing at run time, and the
kernel evaluates the search through `Numerics.findLeast` without reducing the proof. Nothing
bounds the number of enclosures otherwise.

`LimitProof` proves the statements.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model.AlgebraicRounding

open FloatLib.Numerics

/--
The width below which `roundLimit` stops refining, from its second enclosure on (the first is read
by Ziv's test only): `2 ^ (emin - 65)` for the least positive number `2 ^ emin` of `fmt`. Every
rounding boundary of `fmt` is a multiple of `2 ^ (emin - 1)`.
-/
def limitTolerance (fmt : FloatFormat) : Rat :=
  powerOfTwo (lowerExponent fmt - 64)

/--
Ziv's test to nearest even with a finite result, by the nearest-even rational rounding
`Transcendentals.Enclosure.round?`: an enclosure that excludes zero and whose endpoints round to
one finite encoding. It accepts nothing that `roundEnclosure?` does not accept, and
`settleRounding?` tries it first.
-/
def nearestEnclosure? (fmt : FloatFormat) (mode : IEEERoundingMode)
    (interval : RationalInterval) : Option (Model fmt) :=
  if mode = .nearest ∧ (0 < interval.lo ∨ interval.hi < 0) then
    Transcendentals.Enclosure.round? fmt interval
  else none

/--
Decide the rounding of a real in the direction `mode` from one enclosure of it.

Ziv's test `roundEnclosure?` accepts an enclosure that excludes zero and whose endpoints round to
one encoding. For a real that is known to be nonzero with the sign `negative`
(`sign = some negative`), an enclosure strictly within half the least positive number of zero is
accepted as well, with the result that every such real has: a zero of that sign, or the least
positive magnitude with that sign where the direction rounds the magnitude up. `none` asks for a
narrower enclosure.
-/
def settleRounding? (fmt : FloatFormat) (mode : IEEERoundingMode) (sign : Option Bool)
    (interval : RationalInterval) : Option (Model fmt) :=
  match nearestEnclosure? fmt mode interval with
  | some result => some result
  | none =>
      match roundEnclosure? fmt mode interval with
      | some result => some result
      | none =>
          match sign with
          | some negative =>
              if -powerOfTwo (lowerExponent fmt) < interval.lo ∧
                  interval.hi < powerOfTwo (lowerExponent fmt) then
                some (roundLocated fmt mode negative 0 fmt.minSubnormalExponent false true)
              else none
          | none => none

/-- The precision of the enclosure that `roundLimit` tests at the level `level` of its search,
after the first one at `precision`: `2 ^ (level + 1) * (precision + 1)`. -/
def limitPrecision (precision level : Nat) : Nat :=
  2 ^ (level + 1) * (precision + 1)

/-- The half-precisions of the search of `roundLimit` tend to infinity. -/
theorem tendsto_limitPrecision (precision : Nat) :
    Filter.Tendsto (limitPrecision precision) Filter.atTop Filter.atTop := by
  refine StrictMono.tendsto_atTop fun a b hab => ?_
  unfold limitPrecision
  exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (by omega))
    (Nat.succ_pos _)

/-- The tolerance of `roundLimit` is positive. -/
theorem limitTolerance_pos (fmt : FloatFormat) : 0 < limitTolerance fmt := by
  have h : (0 : ℝ) < (limitTolerance fmt : ℝ) := by
    rw [limitTolerance, cast_powerOfTwo]
    exact Flocq.bpow.pos _ _
  exact_mod_cast h

/--
The search of `roundLimit` ends: a convergent sequence has an enclosure narrower than the
tolerance among those the search tests.
-/
theorem exists_settled_or_narrow (fmt : FloatFormat) (mode : IEEERoundingMode)
    (sign : Option Bool) {intervals : Nat → RationalInterval}
    (converges : ∃ x : ℝ, RationalInterval.Converges intervals x) (precision : Nat) :
    ∃ level,
      (settleRounding? fmt mode sign (intervals (limitPrecision precision level))).isSome = true ∨
        (intervals (limitPrecision precision level)).hi -
          (intervals (limitPrecision precision level)).lo ≤ limitTolerance fmt := by
  obtain ⟨x, hx⟩ := converges
  obtain ⟨level, hlevel⟩ :=
    (hx.comp (tendsto_limitPrecision precision)).exists_width_le (limitTolerance_pos fmt)
  exact ⟨level, Or.inr hlevel⟩

/--
Round the limit of a convergent sequence of rational enclosures in the direction `mode`, with a
certificate.

`intervals n` is an enclosure of the real at the precision `n`, and `converges` says that the
sequence converges. `sign = some negative` says that the real is nonzero with that sign. The
first enclosure tested is `intervals precision`, and the later ones are at
`limitPrecision precision level` for `level = 0, 1, …`.

The Boolean is the certificate. For an IEEE descriptor, enclosures that converge to `v`, and a
sign that is the sign of `v` where one is given, a true Boolean makes the value `v` rounded once
in `mode`. With a false one the value is the rounding of the midpoint of an enclosure of width
at most `limitTolerance fmt`, which is within half that tolerance of `v`.
-/
def roundLimit (fmt : FloatFormat) (mode : IEEERoundingMode)
    (intervals : Nat → RationalInterval)
    (converges : ∃ x : ℝ, RationalInterval.Converges intervals x)
    (sign : Option Bool := none) (precision : Nat := fmt.fracWidth + 32) : Model fmt × Bool :=
  match settleRounding? fmt mode sign (intervals precision) with
  | some result => (result, true)
  | none =>
      let level := findLeast
        (fun level =>
          (settleRounding? fmt mode sign (intervals (limitPrecision precision level))).isSome =
              true ∨
            (intervals (limitPrecision precision level)).hi -
              (intervals (limitPrecision precision level)).lo ≤ limitTolerance fmt)
        (exists_settled_or_narrow fmt mode sign converges precision)
      let interval := intervals (limitPrecision precision level)
      match settleRounding? fmt mode sign interval with
      | some result => (result, true)
      | none => (roundRat fmt mode ((interval.lo + interval.hi) / 2), false)

end FloatLib.Floats.Formats.BinaryInterchange.Model.AlgebraicRounding
