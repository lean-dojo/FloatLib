/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Quantization.Block.CodedDot
public import FloatLib.Floats.Formats.Block.Reduction
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Error
public import FloatLib.Floats.Formats.BinaryInterchange.Dyadic.Rational
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.RoundingSemantics.Executable
public import FloatLib.Floats.Formats.P3109.Arithmetic.Runtime -- shake: keep (public reexport)
public import FloatLib.Tactic.ReferencePaths

import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

/-!
# Dot products of stored block-scaled tensors

`Tensor.dotExact a b order` multiplies the decoded positions of two stored tensors, which may have
different formats, and accumulates the products in exact extended-rational arithmetic over the
positions of `order`. `OCP.MX.Dot fmt a b order reduction` uses the supplied reduction state and
rounds its decoded result once, to nearest even, into any binary descriptor (`Extended.round`).
The default reduction is exact. OCP MX 1.0, section 6.1, leaves internal precision to the
implementation: `Reduction.binary` supplies actual finite binary words as the intermediate states.

The products and sums are those of the closed extended-rational arithmetic
`P3109.Arithmetic.Multiply` and `P3109.Arithmetic.Add`, which this module shares with the P3109
block operations. The rules for values that are not finite are those of the extended rationals:

* NaN is absorbing, and so is a position that uses a scale with no finite value;
* zero times an infinity is NaN, and other products of infinities are signed;
* infinities of opposite sign sum to NaN;
* the sum starts at zero and runs in the order of `order`.

The final rounding writes these values with the descriptor's own words. A NaN is the descriptor's
NaN, or positive zero in a format without one (`Model.invalidResult`). An infinity, like a finite
value that overflows, is the native overflow value of its sign (`Model.nativeOverflow`): the
infinity of an IEEE descriptor, the NaN of a format that has NaNs and no infinities, such as E4M3
and the FNUZ formats, and the largest finite value of a format with neither, such as E2M1.

## Main results

* `Tensor.dotExact_finite`: with finite positions, the exact dot is the sum of the products.
* `Tensor.dotExact_eq_nan_of_left`, `Tensor.dotExact_eq_nan_of_right`,
  `Tensor.dotExact_eq_nan_of_scale`: one NaN position, or one scale with no finite value at a
  position of `order`, makes the dot NaN.
* `Tensor.isNaN_Dot`: a dot whose reduction ends in NaN is a NaN in every output descriptor that
  has one. `Tensor.isNaN_Dot_binary`: with a binary accumulator, so is a dot with one product that
  the projection sends to a NaN, since every later addition keeps it.
* `Tensor.toReal_Dot_eq_roundAt`, `Tensor.abs_toReal_Dot_sub_le`: for an IEEE descriptor and a
  finite result, the dot is one nearest-even rounding of the exact real sum, so its error is at
  most half an ulp for any number of positions and blocks.
* `Tensor.toReal_DotGeneral_eq_roundAt`: the same final-rounding contract for an ordered list
  of blocks, with the sum of the block sums as reference (OCP MX v1.0, §6.2).
* `Tensor.sum_value_mul_value`: block factorization. When the scales of both tensors are constant
  on the groups of `group`, the sum of the products of the rational values is the sum over the
  groups of the product of the two scales and the dot product of the stored elements.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Block

open FloatLib.Numerics FloatLib.Floats.Formats.BinaryInterchange

/-! ## Exact extended-rational arithmetic -/

namespace Extended

/--
One nearest-even projection into a binary descriptor, for every encoding. A finite value is
rounded once, with native overflow (`Model.roundRat`). An infinity is the native overflow value
of its sign (`Model.nativeOverflow`): the infinity of an IEEE descriptor, the NaN of one that has
NaNs and no infinities, and otherwise the largest finite value of that sign. An exceptional value,
such as a NaN, is `Model.invalidResult`: the descriptor's NaN, or positive zero when it has none.
-/
def round (fmt : FloatFormat) : NumericalValue Rat → Model fmt
  | .finite value => Model.roundRat fmt (value.num < 0) value.num.natAbs value.den
  | .infinity sign => Model.nativeOverflow fmt sign
  | .exceptional _ => Model.invalidResult fmt

/-- In every descriptor that has a NaN encoding, the projection of an exceptional value, such as
a NaN, is a NaN. -/
theorem isNaN_round_exceptional (fmt : FloatFormat) (hfmt : fmt.encoding ≠ .finite)
    (e : ExceptionalValue) : Model.isNaN (round fmt (.exceptional e)) = true := by
  cases h : fmt.encoding with
  | ieee => simpa [round, Model.invalidResult, h] using Model.isNaN_canonicalNaN h
  | finiteMaxNaN | finiteUnsignedZero =>
    simpa [round, Model.invalidResult, Model.propagatedNaN, h] using
      Model.isNaN_propagatedNaN fmt false 0 hfmt
  | finite => exact absurd h hfmt

private theorem signed_ratio_real (value : Rat) :
    Model.signedScaledRatToReal (value.num < 0) value.num.natAbs value.den 0 =
      (value : ℝ) := by
  rw [Rat.cast_def]
  by_cases h : value.num < 0
  · simp [Model.signedScaledRatToReal, Model.scaledRatToReal, Model.bpow, h, abs_of_neg h,
      neg_div]
  · simp [Model.signedScaledRatToReal, Model.scaledRatToReal, Model.bpow, h,
      abs_of_nonneg (le_of_not_gt h)]

/-- For an IEEE descriptor and a finite result, the projection of a finite exact value is its
nearest-even rounding. -/
theorem toReal_round_finite (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (value : Rat)
    (hfinite : Model.isFinite (round fmt (.finite value)) = true) :
    Model.toReal (round fmt (.finite value)) = Model.roundAt fmt (value : ℝ) := by
  by_cases hzero : value = 0
  · subst value
    simp [round]
  · rw [round, Model.roundRat,
      Model.toReal_roundRatScaled_eq_roundAt _ _ _ _ _ hfmt hfinite, signed_ratio_real]

end Extended

variable {ι γ γ' : Type} {F : CodedFormat ι γ} {G : CodedFormat ι γ'}

namespace Tensor

/--
OCP MX v1.0, §6.1: dot product with a supplied intermediate reduction and one
nearest-even final rounding into `fmt`. Operand codecs, scale levels, length,
order, reduction state and output descriptor are independent parameters.
The default exact reduction incurs no intermediate rounding.
-/
def _root_.FloatLib.Floats.Formats.OCP.MX.Dot
    (fmt : FloatFormat) (a : Tensor F) (b : Tensor G) (order : List ι)
    (reduction : Reduction := .exact) : Model fmt :=
  Extended.round fmt (reduction.run (products a b order))

open OCP.MX (Dot)

/--
OCP MX v1.0, §6.2: dot product over ordered blocks, with the supplied reduction
over their flattened positions and one nearest-even final rounding. The standard
recommends binary32 output and equal padded block lengths; other descriptors and
block shapes are extensions.
-/
def _root_.FloatLib.Floats.Formats.OCP.MX.DotGeneral
    (fmt : FloatFormat) (a : Tensor F) (b : Tensor G) (blocks : List (List ι))
    (reduction : Reduction := .exact) : Model fmt :=
  Dot fmt a b blocks.flatten reduction

/-- With no position the default exact reduction delivers positive zero. -/
@[simp] theorem Dot_nil (fmt : FloatFormat) (a : Tensor F) (b : Tensor G) :
    Dot fmt a b [] = Model.zero fmt false := by
  simp [Dot, products, Reduction.run, Reduction.fold, Reduction.exact, Extended.round]

/--
A dot whose reduction ends in an exceptional value is a NaN in every output descriptor that has a
NaN encoding, for every reduction, order and operand codecs. Under the default exact reduction the
premise is a NaN exact dot, which one NaN position or one scale with no finite value gives
(`dotExact_eq_nan_of_left`, `dotExact_eq_nan_of_right`, `dotExact_eq_nan_of_scale`).
`isNaN_Dot_binary` meets it for a binary accumulator.
-/
theorem isNaN_Dot (fmt : FloatFormat) (hfmt : fmt.encoding ≠ .finite) (a : Tensor F)
    (b : Tensor G) (order : List ι) (reduction : Reduction) {e : ExceptionalValue}
    (h : reduction.run (products a b order) = .exceptional e) :
    Model.isNaN (Dot fmt a b order reduction) = true := by
  change Model.isNaN (Extended.round fmt (reduction.run (products a b order))) = true
  rw [h]
  exact Extended.isNaN_round_exceptional fmt hfmt e

/-- A NaN word decodes to an exceptional value. -/
private theorem map_decodeModel_of_isNaN {acc : FloatFormat} (word : Model acc)
    (hnan : Model.isNaN word = true) :
    ∃ e, (Codec.decodeModel word).map SignedRat.value = .exceptional e := by
  have hnone : Model.toDyadic? word = none := by
    cases hd : Model.toDyadic? word with
    | none => rfl
    | some _ =>
      have hfinite := Model.isFinite_eq_true_of_toDyadic?_some hd
      rw [Model.isFinite_eq_false_of_isNaN hnan] at hfinite
      exact absurd hfinite Bool.false_ne_true
  have hinf : Model.isInfinite word = false := by
    cases hi : Model.isInfinite word with
    | false => rfl
    | true =>
      rw [Model.isNaN_eq_false_of_isInfinite_eq_true word hi] at hnan
      exact absurd hnan Bool.false_ne_true
  refine ⟨.nan (some (Model.nanPayload word)) (Model.signBit word) (Model.isSignaling word), ?_⟩
  simp [Codec.decodeModel, Model.exactNumericalSystem, hnone, hinf]

/--
OCP MX v1.0, §6.1: with a binary accumulator, a dot with one product that the projection sends to
a NaN is a NaN in every output descriptor that has one, for every accumulator, order and operand
codecs, since every later addition keeps the NaN (`Model.isNaN_add_of_isNaN`). The reference
projection `Extended.round acc` sends every NaN product to a NaN when the accumulator has one
(`Extended.isNaN_round_exceptional`).
-/
theorem isNaN_Dot_binary (fmt acc : FloatFormat) (hfmt : fmt.encoding ≠ .finite)
    (project : NumericalValue Rat → Model acc) (a : Tensor F) (b : Tensor G) (order : List ι)
    (h : ∃ v ∈ products a b order, Model.isNaN (project v) = true) :
    Model.isNaN (Dot fmt a b order (.binary acc project)) = true := by
  have keep : ∀ (values : List (NumericalValue Rat)) (sum : Model acc),
      Model.isNaN sum = true →
        Model.isNaN (values.foldl (fun sum v => Model.add sum (project v)) sum) = true := by
    intro values
    induction values with
    | nil => exact fun _ hsum => hsum
    | cons _ _ ih => exact fun _ hsum => ih _ (Model.isNaN_add_of_isNaN (Or.inl hsum))
  have reach : ∀ (values : List (NumericalValue Rat)) (sum : Model acc),
      (∃ v ∈ values, Model.isNaN (project v) = true) →
        Model.isNaN (values.foldl (fun sum v => Model.add sum (project v)) sum) = true := by
    intro values
    induction values with
    | nil => exact fun _ ⟨_, hv, _⟩ => absurd hv List.not_mem_nil
    | cons _ values ih =>
      intro _ ⟨v, hv, hnan⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact keep values _ (Model.isNaN_add_of_isNaN (Or.inr hnan))
      · exact ih _ ⟨v, hv, hnan⟩
  obtain ⟨e, he⟩ := map_decodeModel_of_isNaN _ (reach _ (Model.zero acc false) h)
  exact isNaN_Dot fmt hfmt a b order (.binary acc project) he

/-- For an IEEE descriptor, a finite dot is one nearest-even rounding of the exact real sum of
the products. -/
theorem toReal_Dot_eq_roundAt (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (a : Tensor F)
    (b : Tensor G) (order : List ι)
    (ha : ∀ i ∈ order, (a.decode i).isFinite = true)
    (hb : ∀ i ∈ order, (b.decode i).isFinite = true)
    (hfinite : Model.isFinite (Dot fmt a b order) = true) :
    Model.toReal (Dot fmt a b order) =
      Model.roundAt fmt (((order.map fun i => a.value i * b.value i).sum : ℚ) : ℝ) := by
  change Model.isFinite (Extended.round fmt (dotExact a b order)) = true at hfinite
  change Model.toReal (Extended.round fmt (dotExact a b order)) = _
  rw [dotExact_finite a b order ha hb] at hfinite ⊢
  exact Extended.toReal_round_finite fmt hfmt _ hfinite

/--
For an IEEE descriptor, the error of a finite dot is at most half an ulp of the exact sum. This
includes subnormal results and cancellation, and neither the number nor the order of the
positions adds error.
-/
theorem abs_toReal_Dot_sub_le (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (a : Tensor F)
    (b : Tensor G) (order : List ι)
    (ha : ∀ i ∈ order, (a.decode i).isFinite = true)
    (hb : ∀ i ∈ order, (b.decode i).isFinite = true)
    (hfinite : Model.isFinite (Dot fmt a b order) = true) :
    |Model.toReal (Dot fmt a b order) -
        (((order.map fun i => a.value i * b.value i).sum : ℚ) : ℝ)| ≤
      Model.halfUlpAt fmt (((order.map fun i => a.value i * b.value i).sum : ℚ) : ℝ) := by
  rw [toReal_Dot_eq_roundAt fmt hfmt a b order ha hb hfinite]
  exact Model.abs_roundAt_sub_le fmt _

/--
OCP MX v1.0, §6.2: finite blocks are reduced as the sum of their exact dot products,
then rounded once. This holds for any number, size and order of blocks.
-/
theorem toReal_DotGeneral_eq_roundAt (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (a : Tensor F) (b : Tensor G) (blocks : List (List ι))
    (ha : ∀ block ∈ blocks, ∀ i ∈ block, (a.decode i).isFinite = true)
    (hb : ∀ block ∈ blocks, ∀ i ∈ block, (b.decode i).isFinite = true)
    (hfinite : Model.isFinite (OCP.MX.DotGeneral fmt a b blocks) = true) :
    Model.toReal (OCP.MX.DotGeneral fmt a b blocks) =
      Model.roundAt fmt
        (((blocks.map fun block =>
          (block.map fun i => a.value i * b.value i).sum).sum : ℚ) : ℝ) := by
  have h := toReal_Dot_eq_roundAt fmt hfmt a b blocks.flatten
    (fun i hi => by
      obtain ⟨block, hblock, hi⟩ := List.mem_flatten.mp hi
      exact ha block hblock i hi)
    (fun i hi => by
      obtain ⟨block, hblock, hi⟩ := List.mem_flatten.mp hi
      exact hb block hblock i hi) hfinite
  simpa [OCP.MX.DotGeneral, List.map_flatten, List.sum_flatten, List.map_map,
    Function.comp_def] using h

end Tensor

end FloatLib.Floats.Formats.Block

namespace FloatLib.Floats.Formats.OCP.MX

reference_paths Dot DotGeneral

attribute [kernel_optimize unfold] FloatLib.Floats.Formats.Block.Tensor.products

end FloatLib.Floats.Formats.OCP.MX
