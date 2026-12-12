/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Posit.Semantics.Positive.Order -- shake: keep (public reexport)

import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

/-!
# Semantics of interior Posit field layouts

The native guard/sticky packer builds an unsigned Posit from a regime prefix and a retained
exponent/fraction tail. A regime comes in one of two interior layouts, and this module proves what
each one means, independent of any representation:

* a positive regime is a run of ones followed by a zero terminator,
* a negative regime is a run of zeros followed by a one terminator.

The retained code and the standard's one-bit-wider rounding boundary both use these layouts. With
the decoder argument in this one place, the scalar, fixed-limb, division, and square-root kernels
share a single proof that doesn't depend on `UInt64`.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Posit.Model.GuardStickyRounding

/-- The leading-zero run of a value lying between two consecutive powers of two. -/
private theorem countLeadingRun_false_eq_of_two_pow_le_of_lt
    (value width trailing : Nat)
    (hlower : 2 ^ trailing ≤ value) (hupper : value < 2 ^ (trailing + 1))
    (hwidth : trailing + 1 ≤ width) :
    Model.countLeadingRun value width false = width - (trailing + 1) := by
  have hpos : 0 < value := (Nat.two_pow_pos trailing).trans_le hlower
  rw [Model.countLeadingRun_false_eq_log2 value width hpos
      (hupper.trans_le (Nat.pow_le_pow_right (by decide) hwidth)),
    (Nat.log2_eq_iff hpos.ne').2 ⟨hlower, hupper⟩]

/--
Decode a positive code from its regime bit, regime run length, and retained tail.

Both interior layouts and the full run of `maxPos` reduce to this bookkeeping about the decoder
projections once the raw code's leading bit, leading run, and low bits are known.
-/
private theorem nonnegativeRatAt_of_regimeRun
    (format : Format) (code run tail : Nat) (bit : Bool)
    (hcodePos : 0 < code) (hcode : code < 2 ^ format.payloadBits)
    (hbit : code.testBit (format.payloadBits - 1) = bit)
    (hrunLength : Model.countLeadingRun code format.payloadBits bit = run)
    (htail : code % 2 ^ (format.payloadBits - run - 1) = tail) :
    Model.nonnegativeRatAt format code =
      Model.trailingRat (format.payloadBits - run - 1) tail *
        (2 : Rat) ^ ((if bit then Int.ofNat run - 1 else -Int.ofNat run) * 4) := by
  have hcodeSign : code < format.signMaskNat := hcode
  let value := Model.ofNatBits (format := format) code
  have hsign : value.signBit = false :=
    Model.signBit_ofNatBits_eq_false format code hcodeSign
  have hmagnitude : value.magnitudeBits = code :=
    Model.magnitudeBits_ofNatBits_of_lt_signMask format code hcodeSign
  have hregimeBit : value.regimeBit = bit := by
    unfold Model.regimeBit
    rw [hmagnitude, hbit]
  have hrunLength' : value.regimeRunLength = run := by
    unfold Model.regimeRunLength
    rw [hmagnitude, hregimeBit, hrunLength]
  have htrailingBits : value.trailingBits = format.payloadBits - run - 1 := by
    rw [Model.trailingBits_eq, hrunLength']
  have hregimeValue :
      value.regimeValue = if bit then Int.ofNat run - 1 else -Int.ofNat run := by
    unfold Model.regimeValue
    rw [hregimeBit, hrunLength']
  rw [Model.nonnegativeRatAt_of_pos_lt_signMask format hcodePos hcodeSign,
    Model.decodeFields_toRat_eq_trailingRat_mul_regime value hsign]
  change
    Model.trailingRat value.trailingBits value.magnitudeBits *
        (2 : Rat) ^ (value.regimeValue * 4) = _
  rw [htrailingBits, hmagnitude, hregimeValue, ← htail, Model.trailingRat_mod_twoPow]

/--
Decode the all-ones positive payload.

`maxPos` has a regime run occupying the complete payload, no terminator, and no trailing field.
Its regime value is therefore `payloadBits - 1`.
-/
theorem nonnegativeRatAt_maxPositive
    (format : Format) :
    Model.nonnegativeRatAt format (format.signMaskNat - 1) =
      (2 : Rat) ^ ((Int.ofNat format.payloadBits - 1) * 4) := by
  have hpayload := format.payloadBits_pos
  have hmask : format.signMaskNat = 2 ^ format.payloadBits := rfl
  have hpower : 1 < 2 ^ format.payloadBits := Nat.one_lt_two_pow hpayload.ne'
  have hcode : format.signMaskNat - 1 < 2 ^ format.payloadBits := by omega
  rw [nonnegativeRatAt_of_regimeRun format (format.signMaskNat - 1) format.payloadBits 0 true
    (by omega) hcode (by simp [hmask, Nat.testBit_two_pow_sub_one, hpayload]) ?_
    (by rw [Nat.sub_self, Nat.zero_sub, Nat.pow_zero, Nat.mod_one])]
  · simp [Model.trailingRat, Model.natToRat]
  · rw [Model.countLeadingRun_true_eq_fixedComplement _ _ hcode, hmask]
    simp [Model.countLeadingRun_zero_false]

/-- The natural code of an interior regime and its retained tail. -/
abbrev interiorRegimeCode (payload run tail : Nat) (bit : Bool) : Nat :=
  if bit then (2 ^ run - 1) * 2 ^ (payload - run) + tail else 2 ^ (payload - run - 1) + tail

/-- An interior regime scales its retained tail by `16^(run-1)` for a leading one and
by `16^(-run)` for a leading zero. -/
theorem nonnegativeRatAt_interior (format : Format) (run tail : Nat) (bit : Bool)
    (hrunPos : 0 < run) (hrun : run < format.payloadBits)
    (htail : tail < 2 ^ (format.payloadBits - run - 1)) :
    Model.nonnegativeRatAt format (interiorRegimeCode format.payloadBits run tail bit) =
      Model.trailingRat (format.payloadBits - run - 1) tail *
        (2 : Rat) ^ ((if bit then Int.ofNat run - 1 else -Int.ofNat run) * 4) := by
  have hgapPow :
      2 ^ (format.payloadBits - run) = 2 ^ (format.payloadBits - run - 1) * 2 :=
    Nat.two_pow_pred_mul_two (by omega) |>.symm
  have hgapLe : 2 ^ (format.payloadBits - run) ≤ 2 ^ (format.payloadBits - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  let code := interiorRegimeCode format.payloadBits run tail bit
  let probe := if bit then 2 ^ format.payloadBits - 1 - code else code
  have htopPow := Nat.two_pow_pred_mul_two format.payloadBits_pos
  obtain ⟨hpos, hlt, hbit, hlo, hhi⟩ :
      0 < code ∧ code < 2 ^ format.payloadBits ∧ code.testBit (format.payloadBits - 1) = bit ∧
        2 ^ (format.payloadBits - run - 1) ≤ probe ∧ probe < 2 ^ (format.payloadBits - run) := by
    dsimp only [probe, code]
    cases bit with
    | false =>
      simp only [interiorRegimeCode, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, by omega, Nat.testBit_eq_false_of_lt (by omega), by omega, by omega⟩
    | true =>
      have hpowers : 2 ^ run * 2 ^ (format.payloadBits - run) = 2 ^ format.payloadBits := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' hrun.le]
      simp only [interiorRegimeCode, ↓reduceIte, Nat.sub_one_mul, hpowers]
      refine ⟨by omega, by omega, ?_, by omega, by omega⟩
      exact (Nat.testBit_eq_true_iff_two_pow_le_of_lt (by
        rw [Nat.sub_add_cancel format.payloadBits_pos]; omega)).2 (by omega)
  refine nonnegativeRatAt_of_regimeRun format code run tail bit hpos hlt hbit ?_ ?_
  · have hprobe : Model.countLeadingRun code format.payloadBits bit =
        Model.countLeadingRun probe format.payloadBits false := by
      cases bit with
      | false => rfl
      | true => exact Model.countLeadingRun_true_eq_fixedComplement _ _ hlt
    rw [hprobe, countLeadingRun_false_eq_of_two_pow_le_of_lt _ _ (format.payloadBits - run - 1)
      hlo (by rw [Nat.pow_succ]; omega) (by omega)]
    omega
  · dsimp only [code]
    cases bit with
    | false => exact (Nat.add_mod_left ..).trans (Nat.mod_eq_of_lt htail)
    | true =>
      simp only [interiorRegimeCode, ↓reduceIte, hgapPow, ← Nat.mul_assoc]
      rw [Nat.mul_right_comm, Nat.mul_add_mod', Nat.mod_eq_of_lt htail]

/--
Decode an interior positive-regime layout.

The hypotheses say that the regime run and its terminator fit in the payload and that `tail`
fits in every remaining position. The result exposes the exact tail value and regime scale while
hiding all variable-length decoder bookkeeping.
-/
theorem nonnegativeRatAt_positiveInterior
    (format : Format) (run tail : Nat)
    (hrunPos : 0 < run)
    (hrun : run < format.payloadBits)
    (htail : tail < 2 ^ (format.payloadBits - run - 1)) :
    let code :=
      (2 ^ run - 1) * 2 ^ (format.payloadBits - run) + tail
    Model.nonnegativeRatAt format code =
      Model.trailingRat (format.payloadBits - run - 1) tail *
        (2 : Rat) ^ ((Int.ofNat run - 1) * 4) :=
  nonnegativeRatAt_interior format run tail true hrunPos hrun htail

/--
Decode an interior negative-regime layout.

The terminator is the single one above `tail`. The leading-zero count therefore recovers `run`,
and the low tail positions have the same rational interpretation as in the positive layout.
-/
theorem nonnegativeRatAt_negativeInterior
    (format : Format) (run tail : Nat)
    (hrunPos : 0 < run)
    (hrun : run < format.payloadBits)
    (htail : tail < 2 ^ (format.payloadBits - run - 1)) :
    let code :=
      2 ^ (format.payloadBits - run - 1) + tail
    Model.nonnegativeRatAt format code =
      Model.trailingRat (format.payloadBits - run - 1) tail *
        (2 : Rat) ^ (-(Int.ofNat run) * 4) :=
  nonnegativeRatAt_interior format run tail false hrunPos hrun htail

/--
Decode the successor of a code that starts with `run` one bits and whose retained tail is all ones.

Adding one carries through the complete retained tail into the regime. For an interior run this
produces the zero-tail base of the next positive regime. At the final run it produces `maxPos`.
This is the representation lemma needed to prove that the native lower candidate and its packed
successor are adjacent Posits.
-/
theorem nonnegativeRatAt_positiveInteriorCarry
    (format : Format) (run : Nat)
    (hrun : run < format.payloadBits) :
    Model.nonnegativeRatAt format
        ((2 ^ run - 1) * 2 ^ (format.payloadBits - run) +
          (2 ^ (format.payloadBits - run - 1) - 1) + 1) =
      (2 : Rat) ^ (Int.ofNat run * 4) := by
  let nextTrailing := format.payloadBits - (run + 1) - 1
  let nextScale := format.payloadBits - (run + 1)
  have hgap :
      format.payloadBits - run = nextScale + 1 := by
    dsimp [nextScale]
    omega
  have hnextScalePos : 0 < 2 ^ nextScale :=
    Nat.two_pow_pos _
  have hcoefficient :
      2 * (2 ^ run - 1) + 1 = 2 ^ (run + 1) - 1 := by
    rw [Nat.pow_succ]
    have hrunPower := Nat.two_pow_pos run
    omega
  have hcode :
      (2 ^ run - 1) * 2 ^ (format.payloadBits - run) +
          (2 ^ (format.payloadBits - run - 1) - 1) + 1 =
        (2 ^ (run + 1) - 1) * 2 ^ nextScale := by
    rw [hgap, show nextScale + 1 - 1 = nextScale by omega,
      Nat.pow_succ]
    calc
      (2 ^ run - 1) * (2 ^ nextScale * 2) +
          (2 ^ nextScale - 1) + 1 =
        (2 ^ run - 1) * (2 ^ nextScale * 2) +
          2 ^ nextScale := by
            omega
      _ =
        (2 * (2 ^ run - 1) + 1) * 2 ^ nextScale := by
          rw [add_mul]; ac_rfl
      _ = (2 ^ (run + 1) - 1) * 2 ^ nextScale := by
        rw [hcoefficient]
  by_cases hnext : run + 1 < format.payloadBits
  · have hsemantic :=
      nonnegativeRatAt_positiveInterior
        format (run + 1) 0 (by omega) hnext (by simp)
    rw [show
      format.payloadBits - (run + 1) - 1 =
        nextTrailing by rfl] at hsemantic
    rw [hcode]
    change
      Model.nonnegativeRatAt format
          ((2 ^ (run + 1) - 1) *
            2 ^ (format.payloadBits - (run + 1)) + 0) =
        (2 : Rat) ^ (Int.ofNat run * 4)
    rw [hsemantic]
    norm_num [Model.trailingRat, Model.natToRat]
  · have hfull : run + 1 = format.payloadBits := by
      omega
    rw [hcode]
    have hnextScaleZero : nextScale = 0 := by
      dsimp [nextScale]
      omega
    rw [hnextScaleZero, Nat.pow_zero, Nat.mul_one, hfull]
    change
      Model.nonnegativeRatAt format (format.signMaskNat - 1) =
        (2 : Rat) ^ (Int.ofNat run * 4)
    rw [nonnegativeRatAt_maxPositive]
    have hregime :
        Int.ofNat format.payloadBits - 1 =
          Int.ofNat run := by
      rw [← hfull]
      simp
    rw [hregime]

/--
Decode the successor of a negative-regime code whose retained tail is all ones.

The carry shortens the run of leading zeros, so the successor is the zero-tail base of the next
larger regime. The `run = 1` case crosses the central regime boundary and gets a case of its own.
-/
theorem nonnegativeRatAt_negativeInteriorCarry
    (format : Format) (run : Nat)
    (hrunPos : 0 < run)
    (hrun : run < format.payloadBits) :
    Model.nonnegativeRatAt format
        (2 ^ (format.payloadBits - run - 1) +
          (2 ^ (format.payloadBits - run - 1) - 1) + 1) =
      (2 : Rat) ^ ((-(Int.ofNat run) + 1) * 4) := by
  let trailing := format.payloadBits - run - 1
  have hpowerPos : 0 < 2 ^ trailing :=
    Nat.two_pow_pos _
  have hcode :
      2 ^ (format.payloadBits - run - 1) +
          (2 ^ (format.payloadBits - run - 1) - 1) + 1 =
        2 ^ (trailing + 1) := by
    rw [show
      format.payloadBits - run - 1 = trailing by rfl]
    rw [Nat.pow_succ]
    omega
  by_cases hone : run = 1
  · subst run
    have hpayload : 1 < format.payloadBits := by
      omega
    have hsemantic :=
      nonnegativeRatAt_positiveInterior
        format 1 0 (by decide) hpayload (by simp)
    rw [hcode]
    have htrailingCode :
        trailing + 1 = format.payloadBits - 1 := by
      dsimp [trailing]
      omega
    rw [htrailingCode]
    simpa [Model.trailingRat, Model.natToRat] using hsemantic
  · have hrunPredPos : 0 < run - 1 := by
      omega
    have hrunPred : run - 1 < format.payloadBits := by
      omega
    have hsemantic :=
      nonnegativeRatAt_negativeInterior
        format (run - 1) 0 hrunPredPos hrunPred (by simp)
    have hexponent :
        -(Int.ofNat (run - 1)) * 4 =
          (-(Int.ofNat run) + 1) * 4 := by
      simp only [Int.ofNat_eq_natCast]
      rw [Int.ofNat_sub (m := 1) (n := run) (by omega)]
      omega
    rw [hexponent] at hsemantic
    rw [hcode]
    have htrailingCode :
        trailing + 1 =
          format.payloadBits - (run - 1) - 1 := by
      dsimp [trailing]
      omega
    rw [htrailingCode]
    simpa [Model.trailingRat, Model.natToRat] using hsemantic

/--
A tail of the retained width, extended by one appended bit, fits the one-bit-wider format, whose
trailing width is one larger.
-/
private theorem nextPrecision_tail_facts
    (format : Format) (run tail : Nat)
    (hrun : run < format.payloadBits)
    (htail : tail < 2 ^ (format.payloadBits - run - 1)) :
    run < format.nextPrecision.payloadBits ∧
      2 * tail + 1 < 2 ^ (format.nextPrecision.payloadBits - run - 1) ∧
      format.nextPrecision.payloadBits - run - 1 = format.payloadBits - run - 1 + 1 := by
  have hwidth :
      format.nextPrecision.payloadBits - run - 1 = format.payloadBits - run - 1 + 1 := by
    rw [Format.nextPrecision_payloadBits]
    omega
  refine ⟨by rw [Format.nextPrecision_payloadBits]; omega, ?_, hwidth⟩
  rw [hwidth, Nat.pow_succ]
  omega

/-- Appending a one to an interior code keeps its regime and appends the bit to its tail. -/
theorem nonnegativeRatAt_interiorThreshold (format : Format) (run tail : Nat) (bit : Bool)
    (hrunPos : 0 < run) (hrun : run < format.payloadBits)
    (htail : tail < 2 ^ (format.payloadBits - run - 1)) :
    Model.nonnegativeRatAt format.nextPrecision
        (2 * interiorRegimeCode format.payloadBits run tail bit + 1) =
      Model.trailingRat (format.payloadBits - run - 1 + 1) (2 * tail + 1) *
        (2 : Rat) ^ ((if bit then Int.ofNat run - 1 else -Int.ofNat run) * 4) := by
  obtain ⟨hrunNext, htailNext, hwidth⟩ := nextPrecision_tail_facts format run tail hrun htail
  have hcode : interiorRegimeCode format.nextPrecision.payloadBits run (2 * tail + 1) bit =
      2 * interiorRegimeCode format.payloadBits run tail bit + 1 := by
    cases bit <;> simp only [interiorRegimeCode, Bool.false_eq_true, ↓reduceIte]
    · rw [hwidth, Nat.pow_succ]; omega
    · rw [Format.nextPrecision_payloadBits, show format.payloadBits + 1 - run =
          format.payloadBits - run + 1 by omega, Nat.pow_succ, mul_add]
      ac_rfl
  simpa only [hcode, hwidth] using
    nonnegativeRatAt_interior format.nextPrecision run (2 * tail + 1) bit hrunPos hrunNext htailNext

/--
Decode the standard one-bit-wider boundary above a positive-regime retained code.

This is `nonnegativeRatAt_interiorThreshold` for a run of ones. Appending `1` leaves the regime
unchanged and makes the trailing field `2 * tail + 1`.
-/
theorem nonnegativeRatAt_positiveInteriorThreshold
    (format : Format) (run tail : Nat)
    (hrunPos : 0 < run)
    (hrun : run < format.payloadBits)
    (htail : tail < 2 ^ (format.payloadBits - run - 1)) :
    Model.nonnegativeRatAt format.nextPrecision
        (2 * ((2 ^ run - 1) * 2 ^ (format.payloadBits - run) + tail) + 1) =
      Model.trailingRat
          (format.payloadBits - run - 1 + 1) (2 * tail + 1) *
        (2 : Rat) ^ ((Int.ofNat run - 1) * 4) :=
  nonnegativeRatAt_interiorThreshold format run tail true hrunPos hrun htail

/--
Decode the standard one-bit-wider boundary above a negative-regime retained code.

This is `nonnegativeRatAt_interiorThreshold` for a run of zeros. Appending `1` preserves that
regime and extends its trailing field by one bit.
-/
theorem nonnegativeRatAt_negativeInteriorThreshold
    (format : Format) (run tail : Nat)
    (hrunPos : 0 < run)
    (hrun : run < format.payloadBits)
    (htail : tail < 2 ^ (format.payloadBits - run - 1)) :
    Model.nonnegativeRatAt format.nextPrecision
        (2 * (2 ^ (format.payloadBits - run - 1) + tail) + 1) =
      Model.trailingRat
          (format.payloadBits - run - 1 + 1) (2 * tail + 1) *
        (2 : Rat) ^ (-(Int.ofNat run) * 4) :=
  nonnegativeRatAt_interiorThreshold format run tail false hrunPos hrun htail

end FloatLib.Floats.Formats.Posit.Model.GuardStickyRounding
