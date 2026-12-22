/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Runtime
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Text.Formatting
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.Compare.Runtime

/-!
# Executable complex numbers over an arbitrary binary format

`ExecComplex fmt` stores one `Model fmt` for each Cartesian component. Nothing ties the format
to binary32, so the same definition supports binary16, bfloat16, binary64, binary128,
binary256, and custom exponent/fraction widths.

Complex multiplication `*` is the textbook formula: four scalar multiplications followed by one
subtraction and one addition. In floating point that order matters, so the semantic theorem in
`Complex.Semantics` states it. `mulFma` is the product with one fused multiply-add per component.

Division `/` is Smith's formula: it uses the larger denominator component to form a ratio. Where
the operands are finite and its denominator or a numerator overflows, it divides halved operands
instead, so an intermediate overflows only where the quotient does: with `M` the largest finite
value, `(M + 0 i) / (M + M i)` is `0.5 - 0.5 i`. Where no intermediate overflows or underflows,
the error is at most `√2 ((1 + u)⁴ / (1 - u)³ - 1)` times the norm of the quotient
(`Complex.ErrorBounds`); the halved operands have no error theorem. Near the subnormal range the
relative error can be much larger, and the result need not be the correctly rounded quotient.
Magnitude scales both components before squaring.

`*` and `/` are the formulas, not C's operators: the scalar kernels determine their exceptional
results, so `(∞ + NaN i) (1 + 0 i)`, `(1 + 0 i) / (0 + 0 i)` and `(1 + 0 i) / (∞ + ∞ i)` are
`NaN + NaN i`. `mulAnnexG` and `divAnnexG` are C's `*` and `/` (C23 G.5.2): they run the
formulas and, where both parts are NaN, recover the complex infinity or zero of G.5.2 ¶4, as the
example functions `_Cmultd` and `_Cdivd` there do.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange

/-- A complex value whose real and imaginary components share the binary format `fmt`. -/
structure ExecComplex (fmt : FloatFormat) where
  /-- Real component. -/
  re : Model fmt
  /-- Imaginary component. -/
  im : Model fmt
  deriving DecidableEq

/-- `#eval` shows both components as their values. -/
instance {fmt : FloatFormat} : Repr (ExecComplex fmt) where
  reprPrec z _ := f!"\{ re := {repr z.re}, im := {repr z.im} }"

namespace ExecComplex

/-- A complex value is finite if and only if both encoded components are finite. -/
@[inline] def isFinite {fmt : FloatFormat} (z : ExecComplex fmt) : Bool :=
  Model.isFinite z.re && Model.isFinite z.im

/-- Componentwise sign negation. -/
@[inline] def neg {fmt : FloatFormat} (z : ExecComplex fmt) : ExecComplex fmt :=
  ⟨Model.neg z.re, Model.neg z.im⟩

/-- Componentwise floating-point addition. -/
@[inline] def add {fmt : FloatFormat} (x y : ExecComplex fmt) : ExecComplex fmt :=
  ⟨Model.add x.re y.re, Model.add x.im y.im⟩

/-- Componentwise floating-point subtraction. -/
@[inline] def sub {fmt : FloatFormat} (x y : ExecComplex fmt) : ExecComplex fmt :=
  ⟨Model.sub x.re y.re, Model.sub x.im y.im⟩

namespace Internal

/-- Real component of the specified non-fused complex product. -/
@[noinline] def mulReal {fmt : FloatFormat} (x y : ExecComplex fmt) : Model fmt :=
  Model.sub (Model.mul x.re y.re) (Model.mul x.im y.im)

/-- Imaginary component of the specified non-fused complex product. -/
@[noinline] def mulImag {fmt : FloatFormat} (x y : ExecComplex fmt) : Model fmt :=
  Model.add (Model.mul x.re y.im) (Model.mul x.im y.re)

end Internal

/--
Floating-point complex multiplication with a fixed non-fused evaluation order.

This is the textbook formula `(a + b i) (c + d i) = (a c - b d) + (a d + b c) i`. Each of the
four component products is rounded in `fmt`, and the real subtraction and imaginary addition are
then rounded once more in the same format. Scalar kernels determine exceptional results, with no
complex infinity recovery: `(∞ + NaN i) (1 + 0 i)` is `NaN + NaN i`, where C23 G.5.2 ¶4 asks for
an infinity. `mulAnnexG` is the product with that recovery.
-/
@[inline] def mul {fmt : FloatFormat} (x y : ExecComplex fmt) : ExecComplex fmt :=
  ⟨Internal.mulReal x y, Internal.mulImag x y⟩

/--
Floating-point complex multiplication with one fused multiply-add per component:
`re = fma x.re y.re (-(x.im * y.im))` and `im = fma x.re y.im (x.im * y.re)`.

Two component products are rounded, and each fused multiply-add rounds once: four roundings
where `mul` has six. The negation is exact. As for `mul`, scalar kernels determine exceptional
results, with no complex infinity recovery (C23 G.5.2 ¶4).
-/
@[inline] def mulFma {fmt : FloatFormat} (x y : ExecComplex fmt) : ExecComplex fmt :=
  ⟨Model.fma x.re y.re (Model.neg (Model.mul x.im y.im)),
    Model.fma x.re y.im (Model.mul x.im y.re)⟩

/-- Conjugation negates the imaginary component using the format's zero and NaN conventions. -/
@[inline] def conj {fmt : FloatFormat} (z : ExecComplex fmt) : ExecComplex fmt :=
  ⟨z.re, Model.neg z.im⟩

/-- Squared magnitude with two rounded squares followed by a rounded sum. -/
@[inline] def normSq {fmt : FloatFormat} (z : ExecComplex fmt) : Model fmt :=
  Model.add (Model.mul z.re z.re) (Model.mul z.im z.im)

namespace Internal

/-- Exchange the real and imaginary coordinates. -/
@[inline] def swap {fmt : FloatFormat} (z : ExecComplex fmt) : ExecComplex fmt :=
  ⟨z.im, z.re⟩

/-- The strict comparison chooses the real component on a tie or an unordered comparison. -/
@[inline] def imagDominant {fmt : FloatFormat} (z : ExecComplex fmt) : Bool :=
  decide (Model.compare (Model.abs z.re) (Model.abs z.im) = some .lt)

/--
Ratio division with the real denominator component as pivot.

Every multiplication, sum, difference, and quotient gets its own rounding.
-/
@[inline] def divRealDominant {fmt : FloatFormat}
    (x y : ExecComplex fmt) : ExecComplex fmt :=
  let ratio := Model.div y.im y.re
  let denominator := Model.add y.re (Model.mul y.im ratio)
  ⟨Model.div (Model.add x.re (Model.mul x.im ratio)) denominator,
    Model.div (Model.sub x.im (Model.mul x.re ratio)) denominator⟩

/--
Whether the real-pivot branch overflows its rounded denominator at finite operands and a nonzero
divisor whose real component is the larger. The ratio and the product are then at most the
divisor components, so a nonfinite denominator is an overflow. A zero divisor gives the NaN of
`0 / 0` and does not count.
-/
@[inline] def denominatorOverflows {fmt : FloatFormat} (x y : ExecComplex fmt) : Bool :=
  let ratio := Model.div y.im y.re
  isFinite x && isFinite y && Model.isFinite ratio &&
    !Model.isFinite (Model.add y.re (Model.mul y.im ratio))

/-- Whether the real-pivot branch overflows one of its rounded numerators at finite operands and
a nonzero divisor whose real component is the larger. -/
@[inline] def numeratorOverflows {fmt : FloatFormat} (x y : ExecComplex fmt) : Bool :=
  let ratio := Model.div y.im y.re
  isFinite x && isFinite y && Model.isFinite ratio &&
    !(Model.isFinite (Model.add x.re (Model.mul x.im ratio)) &&
      Model.isFinite (Model.sub x.im (Model.mul x.re ratio)))

/--
Smith's formula with the larger denominator component as pivot. When the imaginary component is
larger, both inputs exchange coordinates and the computed quotient is conjugated, an exact sign
change after the final imaginary division.
-/
@[inline] def divRatio {fmt : FloatFormat} (x y : ExecComplex fmt) : ExecComplex fmt :=
  if imagDominant y then conj (divRealDominant (swap x) (swap y))
  else divRealDominant x y

/-- Whether the selected branch of `divRatio` overflows its denominator at finite operands. -/
@[inline] def divDenominatorOverflows {fmt : FloatFormat} (x y : ExecComplex fmt) : Bool :=
  if imagDominant y then denominatorOverflows (swap x) (swap y) else denominatorOverflows x y

/-- Whether the selected branch of `divRatio` overflows a numerator at finite operands. -/
@[inline] def divNumeratorOverflows {fmt : FloatFormat} (x y : ExecComplex fmt) : Bool :=
  if imagDominant y then numeratorOverflows (swap x) (swap y) else numeratorOverflows x y

/-- Both components doubled, `a + a`, which is exact unless it overflows. -/
@[inline] def double {fmt : FloatFormat} (z : ExecComplex fmt) : ExecComplex fmt :=
  ⟨Model.add z.re z.re, Model.add z.im z.im⟩

/-- Both components divided by two, each rounded once. -/
@[inline] def halve {fmt : FloatFormat} (z : ExecComplex fmt) : ExecComplex fmt :=
  let two := Model.add (Model.posOne fmt) (Model.posOne fmt)
  ⟨Model.div z.re two, Model.div z.im two⟩

/-- Larger component magnitude, with the real component selected on ties. -/
@[inline] def magnitudeScale {fmt : FloatFormat} (z : ExecComplex fmt) : Model fmt :=
  if imagDominant z then Model.abs z.im else Model.abs z.re

/-- Components divided by their common magnitude scale, each rounded once. -/
@[inline] def magnitudeRatios {fmt : FloatFormat} (z : ExecComplex fmt) : ExecComplex fmt :=
  let scale := magnitudeScale z
  ⟨Model.div z.re scale, Model.div z.im scale⟩

end Internal

/--
Complex division by Smith's formula (`Internal.divRatio`), the larger denominator component
forming the ratio. At finite operands, when that formula overflows its denominator, it runs on
both operands halved, `x / y = (x / 2) / (y / 2)`; when it overflows only a numerator, on the
halved numerator, and doubles the quotient, `x / y = 2 ((x / 2) / y)`. After that halving the
denominator and both numerators are at most the largest finite value, so an intermediate
overflows only where the quotient does. A halving rounds only a subnormal component, and the
doubling is exact unless it overflows.

Where no intermediate overflows the result is the formula's (`toComplex_div_eq_roundedDiv`),
within `√2 ((1 + u)⁴ / (1 - u)³ - 1) ‖x / y‖` of the exact quotient when no intermediate
underflows either (`norm_toComplex_div_sub_le`). An underflowing intermediate can cost much more
relative accuracy, and a quotient beyond the range of `fmt` overflows. Scalar kernels determine
exceptional results, and there is no complex infinity recovery (C23 G.5.2 ¶4): `divAnnexG` is
the division with it.
-/
@[inline] def div {fmt : FloatFormat} (x y : ExecComplex fmt) : ExecComplex fmt :=
  if Internal.divDenominatorOverflows x y then
    Internal.divRatio (Internal.halve x) (Internal.halve y)
  else if Internal.divNumeratorOverflows x y then
    Internal.double (Internal.divRatio (Internal.halve x) y)
  else Internal.divRatio x y

/--
Magnitude, computed by scaling before squaring and restoring the scale after the square root.

All finite arithmetic uses the component kernels, so the result need not be one rounding of the
exact norm, and a zero scale returns positive zero on finite IEEE inputs. An infinite component
gives positive infinity even beside a quiet NaN. If either component is a signaling NaN, or
neither is infinite, nonfinite inputs use the scalar sum of absolute components with its NaN
selection and quieting policy.

The format also needs range for the normalized intermediate sum. `FloatFormat.custom 2 2 2 .ieee`
maps `(0.5, 0.5)` to infinity because that sum, `2`, overflows, though the nearest rounded exact
norm is `0.75`. This custom bias also fails `fmt.isIEEE`, so the finite rounded-semantics theorem
does not apply.
-/
@[inline] def magnitude {fmt : FloatFormat} (z : ExecComplex fmt) : Model fmt :=
  if isFinite z then
    let scale := Internal.magnitudeScale z
    if Model.isZero scale then scale
    else Model.mul scale (Model.sqrt (normSq (Internal.magnitudeRatios z)))
  else if (Model.isInfinite z.re || Model.isInfinite z.im) &&
      !(Model.isSignaling z.re || Model.isSignaling z.im) then
    Model.posInf fmt
  else Model.add (Model.abs z.re) (Model.abs z.im)

namespace Internal

/-- C23 G.5.2 boxes an infinite component as a one and a finite one as a zero, keeping its sign. -/
@[inline] def boxInfinity {fmt : FloatFormat} (v : Model fmt) : Model fmt :=
  Model.copySign (if Model.isInfinite v then Model.posOne fmt else Model.posZero fmt) v

/-- A NaN component becomes a zero with its sign; any other component is unchanged. -/
@[inline] def zeroNaN {fmt : FloatFormat} (v : Model fmt) : Model fmt :=
  if Model.isNaN v then Model.copySign (Model.posZero fmt) v else v

/-- The product `x * y` of the boxed and NaN-cleared operands, each part times an infinity. -/
@[inline] def infiniteProduct {fmt : FloatFormat} (x y : ExecComplex fmt) : ExecComplex fmt :=
  ⟨Model.mul (Model.posInf fmt) (mulReal x y), Model.mul (Model.posInf fmt) (mulImag x y)⟩

end Internal

/--
C's complex multiplication `*` (C23 G.5.2): the textbook product `mul`, and where both of its parts
are NaN, the recovery of G.5.2 ¶4 as in its example function `_Cmultd`. An infinite operand is
boxed (an infinite component becomes a one and a finite one a zero, with their signs) and the NaN
components of the other operand become zeros; without an infinite operand, a product that
overflowed has its NaN components made zeros. The parts are then those of the product of the
new operands times an infinity. So the product of an infinity with a nonzero finite number or an
infinity is an infinity: `(∞ + NaN i) (1 + 0 i)` is `∞ + NaN i`.
-/
def mulAnnexG {fmt : FloatFormat} (x y : ExecComplex fmt) : ExecComplex fmt :=
  let product := mul x y
  if !(Model.isNaN product.re && Model.isNaN product.im) then product
  else
    let xInfinite := Model.isInfinite x.re || Model.isInfinite x.im
    let yInfinite := Model.isInfinite y.re || Model.isInfinite y.im
    if xInfinite || yInfinite then
      let x₁ : ExecComplex fmt := if xInfinite then
        ⟨Internal.boxInfinity x.re, Internal.boxInfinity x.im⟩ else x
      let y₁ : ExecComplex fmt := if xInfinite then
        ⟨Internal.zeroNaN y.re, Internal.zeroNaN y.im⟩ else y
      let x₂ : ExecComplex fmt := if yInfinite then
        ⟨Internal.zeroNaN x₁.re, Internal.zeroNaN x₁.im⟩ else x₁
      let y₂ : ExecComplex fmt := if yInfinite then
        ⟨Internal.boxInfinity y₁.re, Internal.boxInfinity y₁.im⟩ else y₁
      Internal.infiniteProduct x₂ y₂
    else if Model.isInfinite (Model.mul x.re y.re) || Model.isInfinite (Model.mul x.im y.im) ||
        Model.isInfinite (Model.mul x.re y.im) || Model.isInfinite (Model.mul x.im y.re) then
      Internal.infiniteProduct ⟨Internal.zeroNaN x.re, Internal.zeroNaN x.im⟩
        ⟨Internal.zeroNaN y.re, Internal.zeroNaN y.im⟩
    else product

/--
C's complex division `/` (C23 G.5.2): the real quotients of the parts over a zero, and otherwise
the division `div` and, where both of its parts are NaN, the recovery of G.5.2 ¶4 as in its
example function `_Cdivd`. A nonzero finite or infinite
numerator over a zero gives an infinity (`(1 + 0 i) / (0 + 0 i) = ∞ + NaN i`), an infinite
numerator over a finite divisor an infinity, and a finite numerator over an infinite divisor a
zero (`(1 + 0 i) / (∞ + ∞ i) = 0 - 0 i`). Over a zero each part is the real quotient by `±0` with
the sign of the divisor's real part, so in a format without an infinity a nonzero part gives the
overflow result `Model.nativeOverflow` of its sign, and a zero part gives `Model.invalidResult`.
Without a NaN either these are finite: in E2M1 `(1 + i) / (-0 + 0 i)` is `-6 - 6 i` and
`(1 + 0 i) / (0 + 0 i)` is `6 + 0 i`. The other infinities and the zeros take their
signs from the boxed operands, as in `_Cdivd`. The zero copies the sign of `a c + b d` or
`b c - a d` (`c`, `d` the boxed divisor), where `_Cdivd` multiplies them by zero, so a sum that
overflows still gives a zero:
`(M + M i) / (∞ + ∞ i)` is `0 + 0 i`.
-/
def divAnnexG {fmt : FloatFormat} (x y : ExecComplex fmt) : ExecComplex fmt :=
  if Model.isZero y.re && Model.isZero y.im && (!Model.isNaN x.re || !Model.isNaN x.im) then
    ⟨Model.div x.re y.re, Model.div x.im y.re⟩
  else
  let quotient := div x y
  if !(Model.isNaN quotient.re && Model.isNaN quotient.im) then quotient
  else if (Model.isInfinite x.re || Model.isInfinite x.im) && isFinite y then
    let a := Internal.boxInfinity x.re
    let b := Internal.boxInfinity x.im
    ⟨Model.mul (Model.posInf fmt) (Model.add (Model.mul a y.re) (Model.mul b y.im)),
      Model.mul (Model.posInf fmt) (Model.sub (Model.mul b y.re) (Model.mul a y.im))⟩
  else if (Model.isInfinite y.re || Model.isInfinite y.im) && isFinite x then
    let c := Internal.boxInfinity y.re
    let d := Internal.boxInfinity y.im
    ⟨Model.copySign (Model.posZero fmt) (Model.add (Model.mul x.re c) (Model.mul x.im d)),
      Model.copySign (Model.posZero fmt) (Model.sub (Model.mul x.im c) (Model.mul x.re d))⟩
  else quotient

instance {fmt : FloatFormat} : Neg (ExecComplex fmt) := ⟨neg⟩
instance {fmt : FloatFormat} : Add (ExecComplex fmt) := ⟨add⟩
instance {fmt : FloatFormat} : Sub (ExecComplex fmt) := ⟨sub⟩
instance {fmt : FloatFormat} : Mul (ExecComplex fmt) := ⟨mul⟩
instance {fmt : FloatFormat} : Div (ExecComplex fmt) := ⟨div⟩

/-- Boolean finiteness separates into the corresponding facts for both components. -/
theorem isFinite_eq_true_iff {fmt : FloatFormat} (z : ExecComplex fmt) :
    isFinite z = true ↔
      Model.isFinite z.re = true ∧ Model.isFinite z.im = true := by
  simp [isFinite]

end ExecComplex
end FloatLib.Floats.Formats.BinaryInterchange
