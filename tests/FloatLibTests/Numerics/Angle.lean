/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

meta import FloatLib.Numerics.Exact.Product.Angle

/-!
# Relative accuracy of the enclosures of the cosine and sine of an angle

`ProductComparison.trigBounds?` at point angles over the whole range `[-3 / 4, 3 / 4]` that needs
no reduction, next to its ends and next to the powers of two where `bitsBelowOne` changes, and at
an angle of about `2 ^ 82` that is reduced to about `0.46`. Each enclosure is at most
`2 ^ (4 - precision)` times the value wide. The angles next to multiples of `π / 2`, where the
reduction cancels bits, are in `Regression.Numerics`.
-/

namespace FloatLibTests.Numerics.Angle

open FloatLib.Numerics FloatLib.Numerics.ProductComparison

/-- Whether both enclosures at the point `angle` exclude zero and are at most `2 ^ (4 - precision)`
times their smaller endpoint magnitude wide. -/
meta def accurate (angle : ℚ) (precision : Nat) : Bool :=
  [Trig.cos, Trig.sin].all fun trig =>
    match trigBounds? trig ⟨angle, angle⟩ precision with
    | some interval =>
      (0 < interval.lo || interval.hi < 0) &&
        decide ((interval.hi - interval.lo) * 2 ^ precision ≤
          16 * min |interval.lo| |interval.hi|)
    | none => false

/-- `± k / 64` for `k ≤ 48`, `1 / 2 ^ k` and its neighbours, and the integer nearest `2 ^ 80 π`. -/
meta def angles : List ℚ :=
  let positive := (List.range 48).map (fun k => ((k + 1 : Nat) : ℚ) / 64) ++
    (List.range 40).flatMap (fun k =>
      [1 / 2 ^ (k + 1), 1 / 2 ^ (k + 1) + 1 / 2 ^ (k + 60), 1 / 2 ^ (k + 1) - 1 / 2 ^ (k + 60)]) ++
    [3797952473636338580787994]
  positive ++ positive.map (-·)

#guard [64, 128, 256, 512, 1024].all fun precision =>
  angles.all fun angle => accurate angle precision

end FloatLibTests.Numerics.Angle
