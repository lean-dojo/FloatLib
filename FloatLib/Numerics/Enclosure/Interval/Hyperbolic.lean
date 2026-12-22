/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Interval.Elementary
public import FloatLib.Numerics.Enclosure.Interval.Exact.Bridges

/-!
# Rational intervals for tangent and hyperbolic functions

Tangent divides the sine enclosure by the cosine enclosure, which has to exclude zero. The
hyperbolic functions are written once over an enclosure of the exponential (`sinhWith`,
`coshWith`, `tanhWith`) and combine its ends with exact rational arithmetic; `sinhBounds`,
`coshBounds` and `tanhBounds` take the rational Taylor exponential, and the binary-grid table of
`ElementaryTable` takes the binary-grid one. The definitions call the kernel rational functions of
`FloatLib.Numerics.Kernel.Q`, and each has a theorem `…_def` that states it in ordinary notation.
Hyperbolic cosine first takes the absolute-value range, so it keeps its minimum at zero, and
hyperbolic tangent uses `(exp (2*x) - 1) / (exp (2*x) + 1)`, whose denominator stays positive.
`HyperbolicProof` proves containment for every real member of the input interval, for every
exponential enclosure that contains the exponential.
-/

@[expose] public section

namespace FloatLib.Numerics.Interval

/--
Enclose tangent when the cosine enclosure lies strictly on one side of zero.

Failure can mean that the input crosses a pole, or that the cosine bounds are too coarse to
exclude zero. Increasing the Taylor degree or subdividing the input can resolve the latter.
-/
def tanBounds? (I : Interval ℚ) (terms : Nat) : Option (Interval ℚ) :=
  Internal.divRational? (sinBounds I terms) (cosBounds I terms)

/-- The tangent bounds are the generic division of the sine bounds by the cosine bounds. -/
theorem tanBounds?_def (I : Interval ℚ) (terms : Nat) :
    tanBounds? I terms =
      div? Internal.rationalOutwardRounding (sinBounds I terms) (cosBounds I terms) :=
  Internal.divRational?_def _ _

/--
Enclose hyperbolic sine on an interval by its monotonicity, from a point enclosure `exp` of the
exponential: `(exp x - exp (-x)) / 2` at the two ends (`sinhWith_def`).
-/
def sinhWith (exp : ℚ → Interval ℚ) (I : Interval ℚ) : Interval ℚ :=
  monotoneBounds (fun x =>
    let positive := exp x
    let negative := exp (Kernel.Q.neg x)
    ⟨Kernel.Q.divPow2 (Kernel.Q.sub positive.lo negative.hi) 1,
      Kernel.Q.divPow2 (Kernel.Q.sub positive.hi negative.lo) 1⟩) I

/-- The hyperbolic sine enclosure, in ordinary notation. -/
theorem sinhWith_def (exp : ℚ → Interval ℚ) (I : Interval ℚ) :
    sinhWith exp I =
      monotoneBounds (fun x =>
        let positive := exp x
        let negative := exp (-x)
        ⟨(positive.lo - negative.hi) / 2, (positive.hi - negative.lo) / 2⟩) I := by
  unfold sinhWith
  simp only [Kernel.Q.divPow2_eq, Kernel.Q.sub_eq, Kernel.Q.neg_eq, pow_one]

/-- Enclose hyperbolic sine by `sinhWith` with the rational Taylor exponential of degree `terms`. -/
def sinhBounds (I : Interval ℚ) (terms : Nat) : Interval ℚ :=
  sinhWith (fun x => Enclosure.exp x terms) I

/--
Enclose hyperbolic cosine on an interval by monotonicity on the absolute-value range, from a point
enclosure `exp` of the exponential: `(exp x + exp (-x)) / 2` at the two ends, intersected with the
range `[1, ∞)` (`coshWith_def`).

An input crossing zero has lower bound one. Negative and positive intervals both keep their
endpoint-dependent lower bound, since hyperbolic cosine isn't monotone on the whole real line.
-/
def coshWith (exp : ℚ → Interval ℚ) (I : Interval ℚ) : Interval ℚ :=
  monotoneBounds (fun x =>
    let positive := exp x
    let negative := exp (Kernel.Q.neg x)
    ⟨Kernel.Q.max 1 (Kernel.Q.divPow2 (Kernel.Q.add positive.lo negative.lo) 1),
      Kernel.Q.divPow2 (Kernel.Q.add positive.hi negative.hi) 1⟩) (absBounds I)

/-- The hyperbolic cosine enclosure, in ordinary notation. -/
theorem coshWith_def (exp : ℚ → Interval ℚ) (I : Interval ℚ) :
    coshWith exp I =
      monotoneBounds (fun x =>
        let positive := exp x
        let negative := exp (-x)
        ⟨max 1 ((positive.lo + negative.lo) / 2), (positive.hi + negative.hi) / 2⟩)
        (absBounds I) := by
  unfold coshWith
  simp only [Kernel.Q.divPow2_eq, Kernel.Q.add_eq, Kernel.Q.neg_eq, Kernel.Q.max_eq, pow_one]

/-- Enclose hyperbolic cosine by `coshWith` with the rational Taylor exponential of degree
`terms`. -/
def coshBounds (I : Interval ℚ) (terms : Nat) : Interval ℚ :=
  coshWith (fun x => Enclosure.exp x terms) I

/--
Enclose hyperbolic tangent with a positive denominator from an interval enclosure `exp` of the
exponential, applied to the doubled interval (`tanhWith_def`).

The map `(u - 1) / (u + 1)` is monotone for `u ≥ 0`. Clamping the exponential bounds to this
domain keeps the result in `[-1, 1]` without dividing by an enclosure that could contain zero.
-/
def tanhWith (exp : Interval ℚ → Interval ℚ) (I : Interval ℚ) : Interval ℚ :=
  let E := exp ⟨Kernel.Q.mulPow2 I.lo 1, Kernel.Q.mulPow2 I.hi 1⟩
  let lo := Kernel.Q.max 0 E.lo
  let hi := Kernel.Q.max 0 E.hi
  ⟨Kernel.Q.div (Kernel.Q.sub lo 1) (Kernel.Q.add lo 1),
    Kernel.Q.div (Kernel.Q.sub hi 1) (Kernel.Q.add hi 1)⟩

/-- The hyperbolic tangent enclosure, in ordinary notation. -/
theorem tanhWith_def (exp : Interval ℚ → Interval ℚ) (I : Interval ℚ) :
    tanhWith exp I =
      (let E := exp ⟨2 * I.lo, 2 * I.hi⟩
       let lo := max 0 E.lo
       let hi := max 0 E.hi
       ⟨(lo - 1) / (lo + 1), (hi - 1) / (hi + 1)⟩) := by
  unfold tanhWith
  simp only [Kernel.Q.mulPow2_eq, Kernel.Q.max_eq, Kernel.Q.div_eq, Kernel.Q.sub_eq,
    Kernel.Q.add_eq, pow_one, mul_comm _ (2 : ℚ)]

/--
Enclose hyperbolic tangent by `tanhWith` with `expBounds` of Taylor degree `terms`, with a positive
denominator even at degree zero (`tanhBounds_def`).
-/
def tanhBounds (I : Interval ℚ) (terms : Nat) : Interval ℚ :=
  tanhWith (fun J => expBounds J terms) I

/-- The hyperbolic tangent bounds, in ordinary notation. -/
theorem tanhBounds_def (I : Interval ℚ) (terms : Nat) :
    tanhBounds I terms =
      (let E := expBounds ⟨2 * I.lo, 2 * I.hi⟩ terms
       let lo := max 0 E.lo
       let hi := max 0 E.hi
       ⟨(lo - 1) / (lo + 1), (hi - 1) / (hi + 1)⟩) :=
  tanhWith_def _ I

end FloatLib.Numerics.Interval
