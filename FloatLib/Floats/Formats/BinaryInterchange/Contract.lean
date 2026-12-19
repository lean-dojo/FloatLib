/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Refine.Search
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Policy.Runtime
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Runtime
public import FloatLib.Floats.Formats.BinaryInterchange.Model.ExactNumericalSystem
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Steps
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Text.Formatting

/-!
# The arithmetic of a binary format, for contracts

`Model.arithmetic fmt` is the `Refine.Arithmetic` of a binary format descriptor, so every contract,
profile, check and refutation of `Refine` applies to it. It rounds with the format's own exact
algorithms instead of a search over the words, which keeps binary32 and binary64 fast:

* rationals round with `Policy.roundRatGeneral` under any `QuantizationPolicy`;
* square roots of a radicand the format represents round with `Model.sqrt` in the direction of
  the policy, then the policy's underflow rule, with tininess after rounding judged exactly on the
  radicand (`dyadicSqrtIsTinyAfterRounding`); a square root never overflows. Stochastic rounding,
  and radicands from another format that this one does not represent, have no rounding, so square
  root contracts there constrain nothing at a nonzero radicand;
* values are the exact values of `exactNumericalSystem`, operands flush as
  `Policy.applyUnderflow .flushToZero` does, and steps are `nextUp` and `nextDown`.

The probes are the operands where rounding rules differ in any format: zeros, the subnormal and
normal boundary, `1`, half a step of `1`, three halves and the largest finite value, of both signs.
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

/-- Operands where rounding rules differ, for any format: `0`, the smallest and largest subnormal,
the smallest normal and its successor, `1`, half a step of `1`, three halves, the largest finite
value, and their negatives. -/
def probes (fmt : FloatFormat) : List (Model fmt) :=
  let halfStep := if fmt.fracWidth + 1 < fmt.exponentBias then
      [ofFields fmt false (fmt.exponentBias - fmt.fracWidth - 1) 0]
    else []
  let positive :=
    [posZero fmt, ofFields fmt false 0 1, ofFields fmt false 0 (2 ^ fmt.fracWidth - 1),
      ofFields fmt false 1 0, ofFields fmt false 1 1, posOne fmt] ++ halfStep ++
    [ofFields fmt false fmt.exponentBias (2 ^ (fmt.fracWidth - 1)), posMaxFinite fmt]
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
  next := nextUp
  prev := nextDown
  probes := probes fmt
  text x := toString x

/-- A format descriptor is used where an arithmetic is expected, as in
`#refines P, Q in FloatFormat.binary32`. -/
instance : Coe FloatFormat Refine.Arithmetic := ⟨arithmetic⟩

/-- A distance in steps of the arithmetic is `WithinSteps`, so its lemmas apply. -/
theorem arithmetic_within_iff {fmt : FloatFormat} {k : ℕ} {x y : Model fmt} :
    (arithmetic fmt).Within k x y ↔ WithinSteps k x y :=
  Iff.rfl

end FloatLib.Floats.Formats.BinaryInterchange.Model
