/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Refine.Search
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Policy.Runtime
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Policy.StochasticRuntime
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Runtime
public import FloatLib.Floats.Formats.BinaryInterchange.Model.ExactNumericalSystem
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Steps
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Text.Formatting

/-!
# The arithmetic of a binary format, for contracts

`Model.arithmetic fmt` is the `Refine.Arithmetic` of a binary format descriptor, so every contract,
profile, check and refutation of `Refine` applies to it. It rounds with the format's own exact
algorithms instead of a search over the words, which keeps binary32 and binary64 fast:

* rationals round with `Policy.roundRatGeneral` under any `QuantizationPolicy`. Stochastic
  rounding takes one of two outcomes, the one at entropy `0` or the one at one less than the
  denominator of the ratio that `Policy.roundQuot` rounds (`Policy.roundRat_stochastic_choice`), and
  these are the `entropies` of the format;
* square roots of a radicand the format represents round with `Model.sqrt` in the direction of
  the policy, then the policy's underflow rule, with tininess after rounding judged exactly on the
  radicand (`dyadicSqrtIsTinyAfterRounding`); a square root never overflows. Stochastic rounding,
  and radicands from another format that this one does not represent, have no rounding, so square
  root contracts there constrain nothing at a nonzero radicand;
* values are the exact values of `exactNumericalSystem`, operands flush as
  `Policy.applyUnderflow .flushToZero` does, and steps are `nextUp` and `nextDown`: a distance in
  steps is `WithinSteps` (`arithmetic_within_iff`), so within no steps each zero is only itself,
  and from one step on the two zeros count as one word and `k` steps from either reach as many
  words below zero as above it.

The probes are the operands where rounding rules differ in any format: zeros, the subnormal and
normal boundary, `1`, half a step of `1`, three halves and `2` where the format represents them,
and the largest finite value, of both signs.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

open FloatLib.Numerics

/-- A rounding direction other than stochastic ignores the entropy. -/
theorem Policy.roundQuot_entropy {mode : RoundingMode} (h : mode ≠ .stochastic) (sign : Bool)
    (entropy : ℕ) : Policy.roundQuot mode sign entropy = Policy.roundQuot mode sign 0 := by
  funext num den
  cases mode <;> simp_all [Policy.roundQuot]

/-- A rounding direction other than stochastic gives one rational rounding for every entropy. -/
theorem Policy.roundRatGeneral_entropy {fmt : FloatFormat} {policy : QuantizationPolicy}
    (h : policy.rounding ≠ .stochastic) (entropy : ℕ) (sign : Bool) (num den : ℕ) :
    Policy.roundRatGeneral fmt policy entropy sign num den =
      Policy.roundRatGeneral fmt policy 0 sign num den := by
  unfold Policy.roundRatGeneral Policy.roundRatGeneralOfDenNeZero
  rw [Policy.roundQuot_entropy h sign entropy]
  simp only [Policy.tinyAfterRounding_entropy h fmt sign entropy]

/-- Operands where rounding rules differ, for any format: `0`, the smallest and largest subnormal,
the smallest normal and its successor, `1`, half a step of `1` (`2 ^ -(fracWidth + 1)`, a normal or
a subnormal value), three halves, the largest finite value, `2` (a subnormal divided by it is a
tie), and their negatives. Half a step of `1` is left out when it is below the
least subnormal, three halves when that word is a NaN (when `1` has the all-ones exponent and one
fraction bit), and `2` when it is beyond the largest finite value. -/
def probes (fmt : FloatFormat) : List (Model fmt) :=
  let halfStep :=
    if fmt.fracWidth + 1 < fmt.exponentBias then
      [ofFields fmt false (fmt.exponentBias - fmt.fracWidth - 1) 0]
    else if 2 ≤ fmt.exponentBias then [ofFields fmt false 0 (2 ^ (fmt.exponentBias - 2))]
    else []
  let two := if fmt.exponentBias < fmt.maxFiniteExpField then
      [ofFields fmt false (fmt.exponentBias + 1) 0]
    else []
  let positive :=
    [posZero fmt, ofFields fmt false 0 1, ofFields fmt false 0 (2 ^ fmt.fracWidth - 1),
      ofFields fmt false 1 0, ofFields fmt false 1 1, posOne fmt] ++ halfStep ++
    [ofFields fmt false fmt.exponentBias (2 ^ (fmt.fracWidth - 1))].filter isFinite ++
    [posMaxFinite fmt] ++ two
  positive ++ positive.map neg

/-- The rounding of a nonzero exact value; see the module documentation. -/
def roundExact (fmt : FloatFormat) (p : QuantizationPolicy) (entropy : ℕ) :
    Refine.Exact → Option (Model fmt)
  | .rat q => Policy.roundRatGeneral fmt p entropy (decide (q < 0)) q.num.natAbs q.den
  | .sqrt q =>
      let w := Policy.roundRatGeneral fmt {} 0 false q.num.natAbs q.den
      match Policy.ieeeRoundingMode? p.rounding, w with
      | some mode, some w =>
          if toRat? w == some q then
            let tiny := match toDyadic? w with
              | some d => dyadicSqrtIsTinyAfterRounding fmt mode d
              | none => false
            some (Policy.applyUnderflow fmt p.underflow (sqrt w mode) tiny)
          else none
      | _, _ => none

/-- Entropies at which the rounding of an exact value takes each of its outcomes: `0`, which takes
the upper magnitude of an inexact rational, and one less than the denominator of the ratio that
`Policy.roundQuot` rounds, which takes the lower one. A square root does not read the entropy. -/
def entropies (fmt : FloatFormat) : Refine.Exact → List ℕ
  | .rat q => [0, (Policy.alignedRatio fmt q.num.natAbs q.den).2 - 1]
  | .sqrt _ => [0]

/-- The arithmetic of the binary format `fmt`. -/
def arithmetic (fmt : FloatFormat) : Refine.Arithmetic where
  Word := Model fmt
  value x := ((exactNumericalSystem fmt).denote x).map Numerics.Dyadic.toRat
  signBit := signBit
  zero := zero fmt
  flush := Policy.applyUnderflow fmt .flushToZero
  round := roundExact fmt
  round_entropy p e v h := by
    cases v <;> simp [roundExact, Policy.roundRatGeneral_entropy h]
  round_isSome p e v := by
    cases v <;> simp [roundExact, Policy.roundRatGeneral]
  entropies := entropies fmt
  round_mem p e v := by
    cases v with
    | sqrt q => exact List.mem_singleton.mpr rfl
    | rat q =>
        simp only [entropies, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false]
        by_cases hs : p.rounding = .stochastic
        · have h := Policy.roundRat_stochastic_choice fmt p hs e (decide (q < 0)) q.num.natAbs
            q.den q.den_nz
          dsimp only at h
          simp only [roundExact, Policy.roundRatGeneral, q.den_nz, dite_false, Option.some.injEq, h]
          split_ifs <;> simp
        · exact Or.inl (Policy.roundRatGeneral_entropy hs _ _ _ _)
  next := nextUp
  prev := nextDown
  probes := probes fmt
  text x := toString x

/-- A format descriptor is used where an arithmetic is expected, as in
`#refines P, Q in FloatFormat.binary32`. -/
instance : Coe FloatFormat Refine.Arithmetic := ⟨arithmetic⟩

/-- A distance in steps of the arithmetic is `WithinSteps`, so its lemmas apply. Both relations
hold of a word and itself and, from one step on, of words whose points are within the steps: a step
of the arithmetic is `nextUp`, which takes both zeros to the least positive value, and two words
have one point exactly when they are `SamePoint`. -/
theorem arithmetic_within_iff {fmt : FloatFormat} {k : ℕ} {x y : Model fmt} :
    (arithmetic fmt).Within k x y ↔ WithinSteps k x y := by
  -- The point of a zero is `+0`, and every other word is its own point.
  have hpoint (w : Model fmt) :
      (arithmetic fmt).point w = if isZero w then zero fmt false else w := by
    by_cases hw : isZero w = true
    · rw [ite_eq_left hw, eq_zero_of_isZero hw]
      exact Refine.Arithmetic.point_zero (A := arithmetic fmt) _
    · rw [ite_eq_right hw]
      change (if w = zero fmt true then zero fmt false else w) = w
      exact ite_eq_right fun h : w = zero fmt true => hw (h ▸ isZero_zero fmt true)
  have hstep : (arithmetic fmt).step = fun w : Model fmt => nextUp w := by
    funext w
    change Model fmt at w
    change nextUp (if w = zero fmt true then zero fmt false else w) = nextUp w
    split
    · next h =>
        subst h
        rw [nextUp_of_isZero _ (isZero_zero fmt false), nextUp_of_isZero _ (isZero_zero fmt true)]
    · rfl
  have hsame (a b : Model fmt) :
      (arithmetic fmt).point a = (arithmetic fmt).point b ↔ SamePoint a b := by
    rw [hpoint, hpoint, SamePoint]
    constructor
    · intro h
      by_cases ha : isZero a = true <;> by_cases hb : isZero b = true
      · exact Or.inr ⟨ha, hb⟩
      · rw [ite_eq_left ha, ite_eq_right hb] at h
        exact absurd (h ▸ isZero_zero fmt false) hb
      · rw [ite_eq_right ha, ite_eq_left hb] at h
        exact absurd (h ▸ isZero_zero fmt false) ha
      · rw [ite_eq_right ha, ite_eq_right hb] at h
        exact Or.inl h
    · rintro (rfl | ⟨ha, hb⟩)
      · rfl
      · rw [ite_eq_left ha, ite_eq_left hb]
  simp only [Refine.Arithmetic.Within, WithinSteps, hstep]
  exact or_congr Iff.rfl <| and_congr_right fun _ =>
    exists_congr fun j => and_congr_right fun _ => or_congr (hsame _ _) (hsame _ _)

end FloatLib.Floats.Formats.BinaryInterchange.Model
