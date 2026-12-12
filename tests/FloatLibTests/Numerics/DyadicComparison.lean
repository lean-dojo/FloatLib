/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

import FloatLib.Floats.Formats.BinaryInterchange.Dyadic.Core
import FloatLib.Numerics.Exact.Dyadic.Comparison.Runtime

meta import FloatLib.Floats.Formats.BinaryInterchange.Dyadic.Decode
meta import FloatLib.Kernels.FixedWord.DyadicCompare.Runtime

/-!
# Exact dyadic comparison in compiled code, at every exponent gap

The exact comparators are defined by aligning significands at the smaller exponent, and compiled
code runs the leading-position comparison in their place. `#guard` evaluates compiled code, so
these checks run what a compiled caller runs.

* Small gaps: on a grid of both signs, significands `0..8` and exponents `-5..5`, each entry point
  returns the ordering of the rational values.
* Gaps of `2^32` and `2^80`: the same significands with one exponent moved by the gap, in both
  operand orders, for the dyadic comparators, the fixed-word ones and the two comparisons of the
  model. Lean's runtime refuses a left shift by `2^32` or more, and the expected ordering
  follows from the signs and the zero significands alone.
* Equal leading positions at an exponent near `2^80`, where the significands decide.
* A binary format with a 40-bit exponent field: its smallest and largest positive finite values,
  whose exponents are `2^40 - 3` apart, compared with `Model.cmpDyadicAligned` and
  `Model.cmpDyadic`.

The first examples let the kernel reduce the aligned definitions at literals.
-/

namespace FloatLibTests.Numerics.DyadicComparison

open FloatLib.Numerics
open FloatLib.Floats.Formats.BinaryInterchange

/-! ### The kernel reduces the aligned definitions -/

example : Dyadic.compareFields false 3 2 false 5 1 = .gt ∧
    Dyadic.compareFields true 3 2 true 5 1 = .lt ∧
    Dyadic.compareFields false 0 7 true 0 (-7) = .eq ∧
    Dyadic.compare ⟨true, 1, 40⟩ ⟨false, 1, -40⟩ = .lt ∧
    Dyadic.compareNonnegativeFields 3 (-1) 6 (-2) = .eq := by
  decide +kernel

/-! ### The model shares the leading-position comparison, including at large exponent gaps -/

example (left right : FloatLib.Numerics.Dyadic) :
    Model.cmpDyadic left right = Dyadic.Internal.compareScalable left right := rfl

example : Model.cmpDyadic ⟨false, 1, 262144⟩ ⟨false, 3, 0⟩ = .gt ∧
    Model.cmpDyadic ⟨true, 7, -1⟩ ⟨true, 3, 0⟩ = .lt ∧
    Model.cmpDyadic ⟨true, 0, 37⟩ ⟨false, 0, -21⟩ = .eq := by
  decide +kernel

/-! ### Small gaps: the ordering of the rational values -/

/-- Both signs, significands `0..8` and exponents `-5..5`. -/
meta def grid : List (Bool × Nat × Int) :=
  [false, true].flatMap fun negative =>
    (List.range 9).flatMap fun significand =>
      (List.range 11).map fun (exponent : Nat) => (negative, significand, Int.ofNat exponent - 5)

/-- The rational value of dyadic fields. -/
meta def value (negative : Bool) (significand : Nat) (exponent : Int) : Rat :=
  FloatLib.Numerics.Dyadic.toRat ⟨negative, significand, exponent⟩

#guard grid.all fun (ln, ls, le) => grid.all fun (rn, rs, re) =>
  let expected := compare (value ln ls le) (value rn rs re)
  Dyadic.compareFields ln ls le rn rs re == expected &&
    Dyadic.compare ⟨ln, ls, le⟩ ⟨rn, rs, re⟩ == expected &&
    Dyadic.Internal.compareScalable ⟨ln, ls, le⟩ ⟨rn, rs, re⟩ == expected &&
    Dyadic.isLessFields ln ls le rn rs re == (expected == .lt) &&
    Dyadic.isLessOrEqualFields ln ls le rn rs re == (expected != .gt) &&
    Dyadic.isLess ⟨ln, ls, le⟩ ⟨rn, rs, re⟩ == (expected == .lt) &&
    Dyadic.isLessOrEqual ⟨ln, ls, le⟩ ⟨rn, rs, re⟩ == (expected != .gt) &&
    Dyadic.isEqual ⟨ln, ls, le⟩ ⟨rn, rs, re⟩ == (expected == .eq)

#guard grid.all fun (_, ls, le) => grid.all fun (_, rs, re) =>
  let expected := compare (value false ls le) (value false rs re)
  Dyadic.compareNonnegativeFields ls le rs re == expected &&
    Dyadic.isLessNonnegativeFields ls le rs re == (expected == .lt) &&
    Dyadic.isLessOrEqualNonnegativeFields ls le rs re == (expected != .gt) &&
    FixedWord.DyadicCompare.compareNonnegative (.ofNat ls) le (.ofNat rs) re == expected &&
    FixedWord.DyadicCompare.compareNonnegative128ToWord ⟨0, .ofNat ls⟩ le (.ofNat rs) re ==
      expected &&
    FixedWord.DyadicCompare.isLessNonnegative (.ofNat ls) le (.ofNat rs) re == (expected == .lt) &&
    FixedWord.DyadicCompare.isLessOrEqualNonnegative (.ofNat ls) le (.ofNat rs) re ==
      (expected != .gt)

/-! ### Gaps of `2^32` and `2^80` -/

/--
The ordering of a grid value against a value whose exponent is larger by a gap that dwarfs every
significand: only the signs and the zero significands matter.
-/
meta def farBelow (leftNegative : Bool) (leftSignificand : Nat)
    (rightNegative : Bool) (rightSignificand : Nat) : Ordering :=
  if leftSignificand == 0 && rightSignificand == 0 then .eq
  else if rightSignificand == 0 then (if leftNegative then .lt else .gt)
  else if rightNegative then .gt else .lt

#guard [(2 : Int) ^ 32, 2 ^ 80].all fun gap =>
  grid.all fun (ln, ls, le) => grid.all fun (rn, rs, re) =>
    let expected := farBelow ln ls rn rs
    Dyadic.compareFields ln ls le rn rs (re + gap) == expected &&
      Dyadic.compareFields rn rs (re + gap) ln ls le == expected.swap &&
      Dyadic.compareFields ln ls (le - gap) rn rs re == expected &&
      Dyadic.compare ⟨ln, ls, le⟩ ⟨rn, rs, re + gap⟩ == expected &&
      Dyadic.compare ⟨rn, rs, re + gap⟩ ⟨ln, ls, le⟩ == expected.swap &&
      Dyadic.isLessFields ln ls le rn rs (re + gap) == (expected == .lt) &&
      Dyadic.isLessOrEqualFields rn rs (re + gap) ln ls le == (expected != .lt) &&
      Dyadic.isLess ⟨ln, ls, le⟩ ⟨rn, rs, re + gap⟩ == (expected == .lt) &&
      Dyadic.isLessOrEqual ⟨rn, rs, re + gap⟩ ⟨ln, ls, le⟩ == (expected != .lt) &&
      Dyadic.isEqual ⟨ln, ls, le⟩ ⟨rn, rs, re + gap⟩ == (expected == .eq) &&
      Model.cmpDyadicAligned ⟨ln, ls, le⟩ ⟨rn, rs, re + gap⟩ == expected &&
      Model.cmpDyadicAligned ⟨rn, rs, re + gap⟩ ⟨ln, ls, le⟩ == expected.swap &&
      Model.cmpDyadic ⟨ln, ls, le⟩ ⟨rn, rs, re + gap⟩ == expected &&
      Model.cmpDyadic ⟨rn, rs, re + gap⟩ ⟨ln, ls, le⟩ == expected.swap

#guard [(2 : Int) ^ 32, 2 ^ 80].all fun gap =>
  grid.all fun (_, ls, le) => grid.all fun (_, rs, re) =>
    let expected := farBelow false ls false rs
    Dyadic.compareNonnegativeFields ls le rs (re + gap) == expected &&
      Dyadic.compareNonnegativeFields rs (re + gap) ls le == expected.swap &&
      Dyadic.isLessNonnegativeFields ls le rs (re + gap) == (expected == .lt) &&
      Dyadic.isLessOrEqualNonnegativeFields rs (re + gap) ls le == (expected != .lt) &&
      FixedWord.DyadicCompare.compareNonnegative (.ofNat ls) le (.ofNat rs) (re + gap) ==
        expected &&
      FixedWord.DyadicCompare.compareNonnegative (.ofNat rs) (re + gap) (.ofNat ls) le ==
        expected.swap &&
      FixedWord.DyadicCompare.compareNonnegative128ToWord ⟨0, .ofNat ls⟩ le (.ofNat rs)
        (re + gap) == expected &&
      FixedWord.DyadicCompare.isLessNonnegative (.ofNat ls) le (.ofNat rs) (re + gap) ==
        (expected == .lt) &&
      FixedWord.DyadicCompare.isLessOrEqualNonnegative (.ofNat rs) (re + gap) (.ofNat ls) le ==
        (expected != .lt)

-- The smallest gap whose aligned shift the runtime refuses, and the one below it.
#guard FixedWord.DyadicCompare.compareNonnegative 1 0 1 (2 ^ 32 - 1) == .lt &&
  FixedWord.DyadicCompare.compareNonnegative 1 0 1 (2 ^ 32) == .lt &&
  Dyadic.compareNonnegativeFields 1 0 1 (2 ^ 32) == .lt &&
  Dyadic.compareFields false 1 0 false 1 (2 ^ 32) == .lt &&
  Dyadic.compare ⟨false, 1, 0⟩ ⟨false, 1, 2 ^ 32⟩ == .lt

/-! ### Equal leading positions near `2^80` -/

-- `3 * 2^e` against `6 * 2^(e-1)`, `5 * 2^(e-1)` and `7 * 2^(e-1)` at `e = 2^80`, in both signs.
#guard Dyadic.compareFields false 3 (2 ^ 80) false 6 (2 ^ 80 - 1) == .eq &&
  Dyadic.compareFields false 3 (2 ^ 80) false 5 (2 ^ 80 - 1) == .gt &&
  Dyadic.compareFields false 3 (2 ^ 80) false 7 (2 ^ 80 - 1) == .lt &&
  Dyadic.compareFields true 3 (2 ^ 80) true 5 (2 ^ 80 - 1) == .lt &&
  Dyadic.compareFields true 3 (2 ^ 80) true 7 (2 ^ 80 - 1) == .gt &&
  Dyadic.compareNonnegativeFields 5 (-2 ^ 80 - 1) 3 (-2 ^ 80) == .lt &&
  FixedWord.DyadicCompare.compareNonnegative 7 (2 ^ 80 - 1) 3 (2 ^ 80) == .gt &&
  Dyadic.isEqual ⟨true, 3, 2 ^ 80⟩ ⟨true, 6, 2 ^ 80 - 1⟩

/-! ### A format with a 40-bit exponent field -/

/-- Sign, 40 exponent bits and 23 fraction bits, in 64 bits. -/
meta def wideExponent : FloatFormat := FloatFormat.ieee 40 23

-- The smallest positive subnormal and the largest finite value decode to exponents `2^40 - 3`
-- apart, and both model comparisons order them.
#guard
  ((Model.toDyadic? (Model.ofFields wideExponent false 0 1)).bind fun tiny =>
    (Model.toDyadic? (Model.ofFields wideExponent false (2 ^ 40 - 2) (2 ^ 23 - 1))).map fun huge =>
      (huge.exponent - tiny.exponent, Model.cmpDyadicAligned tiny huge,
        Model.cmpDyadicAligned huge tiny, Model.cmpDyadicAligned huge.neg tiny.neg,
        Model.cmpDyadic tiny huge, Model.cmpDyadic huge tiny)) ==
    some (2 ^ 40 - 3, .lt, .gt, .lt, .lt, .gt)

end FloatLibTests.Numerics.DyadicComparison
