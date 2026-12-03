/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Saturating
public import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
public import FloatLib.Floats.Formats.Block.Binary
public import FloatLib.Floats.Formats.OCP.FP8.Conversion

/-!
# Saturating conversion

E5M2 has the largest finite value `57344`, the word `0x7B`, and E4M3 has `448`, the word `0x7E`.
The first section checks in the kernel what the saturating conversion from binary16 delivers on
an infinity, on a value beyond the range, on a NaN and on a value in range, and that the
executable OFP8 conversion with SAT delivers the same words. The second section applies the
theorems of `Conversion.Cast.Saturating`. The last one takes a conversion that a caller defined
through the quantizer and shows that it is `Model.saturatingCast`.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.Saturating

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics

/-- The saturating conversion of a binary16 word into `dst`, on encodings. -/
private abbrev saturate (dst : FloatFormat) (word : Nat) : Nat :=
  (Model.saturatingCast .binary16 dst (Model.ofNatBits word)).toNatBits

/-- The word that the executable OFP8 conversion with SAT delivers for a binary16 word. -/
private abbrev converted (dst : FloatFormat) (word : Nat) : Option Nat :=
  match OCP.FP8.convert dst .saturate (Model.ofNatBits (fmt := .binary16) word) with
  | .success value _ => some value.toNatBits
  | .failure _ => none

/-- Binary16 words: `+∞`, `-∞`, a quiet NaN, the largest finite value `65504`, `-65504`, `1`,
`448`, `480`, `57344`, `61440`, the least subnormal and `-0`. -/
private abbrev words : List Nat :=
  [0x7C00, 0xFC00, 0x7E00, 0x7BFF, 0xFBFF, 0x3C00, 0x5F00, 0x5F80, 0x7B00, 0x7B80, 0x0001, 0x8000]

/-! ## Words -/

-- Into E5M2: both infinities and everything beyond `57344` become the largest finite value of
-- the sign, `0x7B` or `0xFB`. `61440` is the tie between `57344` and the next grid value, and
-- rounds up out of the range. A NaN stays a NaN, and `-0` stays `-0`.
example : words.map (saturate .e5m2) =
    [0x7B, 0xFB, 0x7E, 0x7B, 0xFB, 0x3C, 0x5F, 0x60, 0x7B, 0x7B, 0x00, 0x80] := by
  decide +kernel

-- Into E4M3, which has no infinity: the largest finite value is `448`, the word `0x7E`, and
-- the NaN is `0x7F`.
example : words.map (saturate .e4m3) =
    [0x7E, 0xFE, 0x7F, 0x7E, 0xFE, 0x38, 0x7E, 0x7E, 0x7E, 0x7E, 0x00, 0x80] := by
  decide +kernel

-- The cast without saturation gives the overflow word instead: an infinity of E5M2 and the NaN
-- of E4M3.
example : (Model.cast .binary16 .e5m2 (Model.ofNatBits 0x7BFF)).toNatBits = 0x7C ∧
    (Model.cast .binary16 .e4m3 (Model.ofNatBits 0x7BFF)).toNatBits = 0x7F := by
  decide +kernel

-- The executable OFP8 conversion with SAT delivers the same words.
example : words.map (converted .e5m2) = words.map (fun word => some (saturate .e5m2 word)) ∧
    words.map (converted .e4m3) = words.map (fun word => some (saturate .e4m3 word)) := by
  decide +kernel

-- An E5M2 sum that overflows: `57344 + 57344` is `+∞` in binary16 and in E5M2, and `57344`
-- after the saturating conversion.
example : (Model.saturatingCast .binary16 .e5m2
      (Model.add (Model.cast .e5m2 .binary16 (Model.ofNatBits 0x7B))
        (Model.cast .e5m2 .binary16 (Model.ofNatBits 0x7B)))).toNatBits = 0x7B ∧
    (Model.add (Model.ofNatBits (fmt := .e5m2) 0x7B) (Model.ofNatBits 0x7B)).toNatBits = 0x7C := by
  decide +kernel

/-! ## The theorems -/

/-- The four cases, in every direction and for every pair of formats. -/
example {src dst : FloatFormat} (x : Model src) (mode : Model.IEEERoundingMode) :
    (Model.isNaN x = true → Model.saturatingCast src dst x mode = Model.cast src dst x mode) ∧
      (Model.isInfinite x = true →
        Model.saturatingCast src dst x mode = Model.maxFinite dst (Model.signBit x)) ∧
      (Model.isFinite (Model.cast src dst x mode) = true →
        Model.saturatingCast src dst x mode = Model.cast src dst x mode) ∧
      (Model.isNaN x = false → Model.isFinite (Model.cast src dst x mode) = false →
        Model.saturatingCast src dst x mode = Model.maxFinite dst (Model.signBit x)) :=
  ⟨fun h => Model.saturatingCast_of_isNaN h mode,
    fun h => Model.saturatingCast_of_isInfinite h mode, Model.saturatingCast_eq_cast,
    Model.saturatingCast_eq_maxFinite⟩

/-- Into E5M2 and into E4M3 the result is a NaN exactly when the operand is one, and the result
of a number is finite. -/
example (x : Model .binary16) (mode : Model.IEEERoundingMode) :
    Model.isNaN (Model.saturatingCast .binary16 .e5m2 x mode) = Model.isNaN x ∧
      Model.isNaN (Model.saturatingCast .binary16 .e4m3 x mode) = Model.isNaN x ∧
      (Model.isNaN x = false →
        Model.isFinite (Model.saturatingCast .binary16 .e4m3 x mode) = true) :=
  ⟨Model.isNaN_saturatingCast (by decide) x mode, Model.isNaN_saturatingCast (by decide) x mode,
    fun h => Model.isFinite_saturatingCast h mode⟩

/-- Odd on words, from binary16 into E5M2, for a number in every direction. -/
example (x : Model .binary16) (mode : Model.IEEERoundingMode) (hx : Model.isNaN x = false) :
    Model.saturatingCast .binary16 .e5m2 (Model.neg x) mode =
      Model.neg (Model.saturatingCast .binary16 .e5m2 x mode.negate) :=
  Model.saturatingCast_neg mode hx (.inl (by decide))

/-- Odd on words between two formats with one zero, from E5M2FNUZ into E4M3FNUZ. -/
example (x : Model .e5m2fnuz) (mode : Model.IEEERoundingMode) (hx : Model.isNaN x = false) :
    Model.saturatingCast .e5m2fnuz .e4m3fnuz (Model.neg x) mode =
      Model.neg (Model.saturatingCast .e5m2fnuz .e4m3fnuz x mode.negate) :=
  Model.saturatingCast_neg mode hx (.inr (.inl (by decide)))

/-- The value of a finite operand is the clipped grid rounding, the real saturating rounding of
the block formats, and the conversion is monotone. -/
example {src : FloatFormat} (dst : FloatFormat) {x y : Model src}
    (hx : Model.isFinite x = true) (hy : Model.isFinite y = true)
    (hxy : Model.toReal x ≤ Model.toReal y) :
    Model.toReal (Model.saturatingCast src dst x) =
        (Block.Rounding.saturating dst).round (Model.toReal x) ∧
      Model.toReal (Model.saturatingCast src dst x) ≤
        Model.toReal (Model.saturatingCast src dst y) :=
  ⟨Model.toReal_saturatingCast hx, Model.toReal_saturatingCast_mono hx hy hxy⟩

/-- A finite cast is one rounding in every destination encoding, E4M3 included. -/
example {x : Model .binary16} (hx : Model.isFinite x = true) :
    Model.RoundsTo .e4m3 .nearest (Model.toReal x) (Model.signBit x)
      (Model.cast .binary16 .e4m3 x) :=
  Model.cast_roundsTo hx

/-- The quantizer with the saturating policy: the nearest-even rounding when it is finite, and
the largest finite value of the sign otherwise. -/
example (fmt : FloatFormat) (entropy : Nat) (d : FloatLib.Numerics.Dyadic) :
    Model.Policy.roundDyadic fmt .saturating entropy d =
      if Model.isFinite (Model.roundDyadic fmt d) then Model.roundDyadic fmt d
      else Model.maxFinite fmt d.negative :=
  Model.Policy.roundDyadic_saturating fmt entropy d

/-- A saturating E5M2 or E4M3 sum or product is the saturating conversion of the binary16
one. -/
example {a b : Model .e5m2} (ha : Model.isFinite a = true) (hb : Model.isFinite b = true) :
    Model.addFinite? .e5m2 .saturating 0 a b =
        some (Model.saturatingCast .binary16 .e5m2
          (Model.add (Model.cast .e5m2 .binary16 a) (Model.cast .e5m2 .binary16 b))) ∧
      Model.mulFinite? .e5m2 .saturating 0 a b =
        some (Model.saturatingCast .binary16 .e5m2
          (Model.mul (Model.cast .e5m2 .binary16 a) (Model.cast .e5m2 .binary16 b))) :=
  ⟨Model.addFinite?_saturating (by decide) (by decide) (by decide) 0 ha hb,
    Model.mulFinite?_saturating (by decide) (by decide) (by decide) (by decide) 0 ha hb⟩

example {a b : Model .e4m3} (ha : Model.isFinite a = true) (hb : Model.isFinite b = true) :
    Model.addFinite? .e4m3 .saturating 0 a b =
        some (Model.saturatingCast .binary16 .e4m3
          (Model.add (Model.cast .e4m3 .binary16 a) (Model.cast .e4m3 .binary16 b))) ∧
      Model.mulFinite? .e4m3 .saturating 0 a b =
        some (Model.saturatingCast .binary16 .e4m3
          (Model.mul (Model.cast .e4m3 .binary16 a) (Model.cast .e4m3 .binary16 b))) :=
  ⟨Model.addFinite?_saturating (by decide) (by decide) (by decide) 0 ha hb,
    Model.mulFinite?_saturating (by decide) (by decide) (by decide) (by decide) 0 ha hb⟩

/-! ## A conversion that a caller defined through the quantizer -/

/-- A caller's saturating conversion: the quantizer with the saturating policy on a finite
value, the cast on a NaN, and the largest finite value of the sign on an infinity. -/
def satfinite (src dst : FloatFormat) (x : Model src) : Model dst :=
  match Model.Policy.castFinite? src dst .saturating 0 x with
  | some y => y
  | none => if Model.isNaN x then Model.cast src dst x else Model.maxFinite dst (Model.signBit x)

/-- It is `Model.saturatingCast`, on every word of every pair of formats. -/
theorem satfinite_eq (src dst : FloatFormat) (x : Model src) :
    satfinite src dst x = Model.saturatingCast src dst x := by
  cases hfinite : Model.isFinite x
  · have hnone : Model.Policy.castFinite? src dst .saturating 0 x = none := by
      simp [Model.Policy.castFinite?, Model.toDyadic?_eq_none_of_isFinite_eq_false hfinite]
    simp only [satfinite, hnone]
    cases hnan : Model.isNaN x
    · have hinfinite : Model.isInfinite x = true := by
        cases hinf : Model.isInfinite x
        · rw [Model.isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false x hnan hinf]
            at hfinite
          exact absurd hfinite (by decide)
        · rfl
      simp [Model.saturatingCast_of_isInfinite hinfinite]
    · simp [Model.saturatingCast_of_isNaN hnan]
  · simp [satfinite, Model.castFinite?_saturating 0 hfinite]

end FloatLibTests.Conformance.BinaryInterchange.Saturating
