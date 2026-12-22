/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public meta import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.LogAddExp
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.LogAddExpThrough
public import FloatLib.Tactic.Roundoff

/-!
# The logarithm of a sum of two exponentials at named formats

`Model.logAddExp` rounds `Numerics.logAddExp x y = log (exp x + exp y)` once where the result
is certified, for every IEEE descriptor and finite arguments. This module states that at named
formats, evaluates values in Lean's kernel with their certificates, and lets `roundoff` bound
programs that call the function.

* The real function: its definition, the shifted form, its range and its error bound.
* The theorems in binary32 and binary64.
* Values in binary32 with their certificates: equal arguments, arguments far apart, a result
  next to zero, results below the least positive number, and the largest finite number.
* The directions, values in binary64, the time of binary64 calls at arguments 746 apart, the
  special values, the running reduction of a list, the bounds that `roundoff` derives, and the
  function of E4M3 through binary32 on sixteen pairs.

The kernel evaluates the function at the listed words. A listed certificate makes the word the
real result rounded once, by `logAddExp_eq_roundReal`.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.LogAddExp

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics Model

/-- A binary32 word. -/
def single (bits : Nat) : Model FloatFormat.binary32 := Model.ofNatBits bits

/-- A binary64 word. -/
def double (bits : Nat) : Model FloatFormat.binary64 := Model.ofNatBits bits

/-! ## The real function -/

/-- The function is `log (exp x + exp y)` with Mathlib's logarithm and exponential, by
definition. It is symmetric, it is `max x y + log (1 + exp (-|x - y|))`, and it lies in
`(max x y, max x y + log 2]`. -/
example (x y : ℝ) :
    FloatLib.Numerics.logAddExp x y = Real.log (Real.exp x + Real.exp y) ∧
      FloatLib.Numerics.logAddExp x y = FloatLib.Numerics.logAddExp y x ∧
      FloatLib.Numerics.logAddExp x y = max x y + Real.log (1 + Real.exp (-|x - y|)) ∧
      max x y < FloatLib.Numerics.logAddExp x y ∧
      FloatLib.Numerics.logAddExp x y ≤ max x y + Real.log 2 :=
  ⟨rfl, logAddExp_comm x y, logAddExp_eq_max_add x y, max_lt_logAddExp x y,
    logAddExp_le_max_add_log_two x y⟩

/-- The function passes on the larger of the errors of its arguments, and the left reduction
of a list by it is the logarithm of the sum of the exponentials. -/
example (a b x y : ℝ) (rest : List ℝ) :
    |FloatLib.Numerics.logAddExp a b - FloatLib.Numerics.logAddExp x y| ≤
        max |a - x| |b - y| ∧
      Real.exp (rest.foldl FloatLib.Numerics.logAddExp x) =
        Real.exp x + (rest.map Real.exp).sum :=
  ⟨abs_logAddExp_sub_logAddExp_le a b x y, exp_foldl_logAddExp x rest⟩

/-- The enclosures behind the function converge to it at all rationals. -/
example (x y : ℚ) :
    RationalInterval.Converges (Enclosure.logAddExp x y) (FloatLib.Numerics.logAddExp x y) :=
  Enclosure.converges_logAddExp x y

/-! ## The theorems at named formats -/

/-- In binary64 and in every direction, a certified `logAddExp` of finite arguments is
`log (exp p + exp q)` rounded once, and it meets the contract of one rounding. -/
example (x y : Model FloatFormat.binary64) (p q : ℚ) (hx : toRat? x = some p)
    (hy : toRat? y = some q) (mode : IEEERoundingMode)
    (hcertified : logAddExpCertified x y mode = true) :
    logAddExp x y mode =
        roundReal FloatFormat.binary64 mode (FloatLib.Numerics.logAddExp p q) ∧
      RoundsTo FloatFormat.binary64 mode (FloatLib.Numerics.logAddExp p q)
        (decide (FloatLib.Numerics.logAddExp p q < 0)) (logAddExp x y mode) :=
  ⟨logAddExp_eq_roundReal (by decide) hx hy mode hcertified,
    logAddExp_roundsTo (by decide) hx hy mode hcertified⟩

/-- In binary32 and in every direction, `logAddExp` is finite and within `u |v| + 2 η` of
`v = log (exp x + exp y)` where `v` is at least half of `limitTolerance` below the largest
finite number. To nearest even every finite result has that bound. -/
example (x y : Model FloatFormat.binary32) (hx : isFinite x = true) (hy : isFinite y = true)
    (mode : IEEERoundingMode)
    (hrange : |FloatLib.Numerics.logAddExp (toReal x) (toReal y)| +
      (AlgebraicRounding.limitTolerance FloatFormat.binary32 : ℝ) / 2 ≤
        toReal (posMaxFinite FloatFormat.binary32)) :
    (isFinite (logAddExp x y mode) = true ∧
        MixedError (toReal (logAddExp x y mode))
          (FloatLib.Numerics.logAddExp (toReal x) (toReal y))
          (unitRoundoffIn FloatFormat.binary32 mode)
          (2 * underflowErrorIn FloatFormat.binary32 mode)) ∧
      (isFinite (logAddExp x y) = true →
        |toReal (logAddExp x y) - FloatLib.Numerics.logAddExp (toReal x) (toReal y)| ≤
          unitRoundoffAt FloatFormat.binary32 *
            |FloatLib.Numerics.logAddExp (toReal x) (toReal y)| +
              2 * underflowErrorAt FloatFormat.binary32) :=
  ⟨logAddExp_finite_rounding (by decide) hx hy hrange mode,
    abs_toReal_logAddExp_sub_le x y (by decide) hx hy⟩

/-! ## Values -/

/-- Certified results to nearest: `1.6931472` at `(1, 1)`, `log 2 = 0.69314718` at `(0, 0)`,
the same word at the least positive and the least negative number, `0.84439666` at `(0.1, 0.2)`
and `-0.68673831` at `(-1, -2)`. -/
example :
    logAddExpChecked (single 0x3F800000) (single 0x3F800000) = (single 0x3FD8B90C, true) ∧
      logAddExpChecked (single 0x00000000) (single 0x00000000) = (single 0x3F317218, true) ∧
      logAddExpChecked (single 0x00000001) (single 0x80000001) = (single 0x3F317218, true) ∧
      logAddExpChecked (single 0x3DCCCCCD) (single 0x3E4CCCCD) = (single 0x3F582A61, true) ∧
      logAddExpChecked (single 0xBF800000) (single 0xC0000000) = (single 0xBF2FCE15, true) := by
  decide +kernel

/-- Arguments far apart, certified results to nearest: the result rounds to `100` at
`(100, -100)`, to `10` at `(-10, 10)`, where it is `10 + 2.06e-9`, to `10 ^ 30` at
`(10 ^ 30, 1)`, to `-999.68674` at `(-1000, -1001)`, and to the largest finite number at two of
it. -/
example :
    logAddExpChecked (single 0x42C80000) (single 0xC2C80000) = (single 0x42C80000, true) ∧
      logAddExpChecked (single 0xC1200000) (single 0x41200000) = (single 0x41200000, true) ∧
      logAddExpChecked (single 0x7149F2CA) (single 0x3F800000) = (single 0x7149F2CA, true) ∧
      logAddExpChecked (single 0xC47A0000) (single 0xC47A4000) = (single 0xC479EBF4, true) ∧
      logAddExpChecked (single 0x7F7FFFFF) (single 0x7F7FFFFF) = (single 0x7F7FFFFF, true) := by
  decide +kernel

/-- A result next to zero: `-1.9046543e-9` at two arguments equal to the binary32 number
nearest to `-log 2`. Small results: `1.9287498e-22` at `(0, -50)`, the subnormal number
`3.72e-44` at `(0, -100)`, and `+0` at `(0, -200)`, where the result `1.38e-87` is below the
least positive number. Each is certified. -/
example :
    logAddExpChecked (single 0xBF317218) (single 0xBF317218) = (single 0xB102E308, true) ∧
      logAddExpChecked (single 0x00000000) (single 0xC2480000) = (single 0x1B692BEB, true) ∧
      logAddExpChecked (single 0x00000000) (single 0xC2C80000) = (single 0x0000001B, true) ∧
      logAddExpChecked (single 0x00000000) (single 0xC3480000) = (single 0x00000000, true) := by
  decide +kernel

/-- The directions at `(1, 1)` and at `(0, -200)`, where rounding up gives the least positive
number, and binary64 at `(1, 1)`, `(0.1, 0.2)`, `(-745, -745)`, `(0, -710)` with a subnormal
result, and at two arguments equal to the binary64 number nearest to `-log 2`. -/
example :
    logAddExpChecked (single 0x3F800000) (single 0x3F800000) .down =
        (single 0x3FD8B90B, true) ∧
      logAddExpChecked (single 0x3F800000) (single 0x3F800000) .up =
        (single 0x3FD8B90C, true) ∧
      logAddExpChecked (single 0x00000000) (single 0xC3480000) .up =
        (single 0x00000001, true) ∧
      logAddExpChecked (double 0x3FF0000000000000) (double 0x3FF0000000000000) =
        (double 0x3FFB17217F7D1CF8, true) ∧
      logAddExpChecked (double 0x3FB999999999999A) (double 0x3FC999999999999A) =
        (double 0x3FEB054C24FBC383, true) ∧
      logAddExpChecked (double 0xC087480000000000) (double 0xC087480000000000) =
        (double 0xC08742746F404172, true) ∧
      logAddExpChecked (double 0x0000000000000000) (double 0xC086300000000000) =
        (double 0x00033802FD28B3C3, true) ∧
      logAddExpChecked (double 0xBFE62E42FEFA39EF) (double 0xBFE62E42FEFA39EF) =
        (double 0x3C7ABC9E3B39803F, true) := by
  decide +kernel

set_option compiler.extract_closed false in
-- binary64 arguments 746 apart, `(0, -746)` and `(1, -745)`, in the six directions within one
-- second: the logarithm of `1 + exp (-746)` starts at the degree that an argument next to one asks
-- for (`Enclosure.logStartDegree`).
#eval show IO Unit from do
  let start ← IO.monoMsNow
  let words ← IO.lazyPure fun _ => IEEERoundingMode.all.flatMap fun mode =>
    [(logAddExpChecked (double 0) (double 0xC087500000000000) mode).1.toNatBits,
      (logAddExpChecked (double 0x3FF0000000000000) (double 0xC087480000000000) mode).1.toNatBits]
  let stop ← IO.monoMsNow
  unless stop - start ≤ 1000 do
    throw <| IO.userError s!"logAddExp of far-apart arguments took {stop - start} ms ({words})"

/-- Special values: `+∞` where an operand is `+∞`, the other operand where one is `-∞`, with a
positive zero for a zero, `-∞` at two of them, and a NaN gives that NaN quieted. -/
example :
    logAddExp (single 0x7F800000) (single 0x3F800000) = single 0x7F800000 ∧
      logAddExp (single 0xFF800000) (single 0x7F800000) = single 0x7F800000 ∧
      logAddExp (single 0xFF800000) (single 0x3F800000) = single 0x3F800000 ∧
      logAddExp (single 0xC0000000) (single 0xFF800000) = single 0xC0000000 ∧
      logAddExp (single 0xFF800000) (single 0x80000000) = single 0x00000000 ∧
      logAddExp (single 0xFF800000) (single 0xFF800000) = single 0xFF800000 ∧
      logAddExp (single 0x7FA00001) (single 0x3F800000) = single 0x7FE00001 := by
  decide +kernel

/-! ## The running reduction of a list -/

/-- The running reduction of four zeros is `0`, `log 2`, `log 3`, `log 4` in binary32, and that
of `1, 2, 3` is `1`, `2.3132617`, `3.4076059`. Each step rounds the logarithm of the sum of
the exponentials of the rounded total and of the next entry. -/
example :
    cumLogSumExp [single 0, single 0, single 0, single 0] =
        [single 0, single 0x3F317218, single 0x3F8C9F54, single 0x3FB17218] ∧
      cumLogSumExp [single 0x3F800000, single 0x40000000, single 0x40400000] =
        [single 0x3F800000, single 0x40140C7B, single 0x405A1637] ∧
      cumLogSumExp ([] : List (Model FloatFormat.binary32)) = [] := by
  decide +kernel

/-- The running reduction is the scan of the list by `logAddExp` from its first entry: it has
the length of the list, and its last entry is the reduction of the whole list. -/
example (x : Model FloatFormat.binary32) (rest : List (Model FloatFormat.binary32)) :
    cumLogSumExp (x :: rest) = rest.scanl (fun total y => Model.logAddExp total y) x ∧
      (cumLogSumExp (x :: rest)).length = rest.length + 1 ∧
      (cumLogSumExp (x :: rest)).getLast? =
        some (rest.foldl (fun total y => Model.logAddExp total y) x) :=
  ⟨cumLogSumExp_cons x rest, by rw [length_cumLogSumExp, List.length_cons],
    getLast?_cumLogSumExp x rest⟩

/-! ## `roundoff` -/

/-- One call of `logAddExp` with a finite result, in the mixed form. -/
roundoff mixed theorem logAddExp_mixed :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x y : Model fmt)
      (hout : isFinite (logAddExp x y) = true) =>
    Model.toReal (logAddExp x y)

/-- The same call in the absolute analysis. -/
roundoff theorem logAddExp_bound :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x y : Model fmt)
      (hout : isFinite (logAddExp x y) = true) =>
    Model.toReal (logAddExp x y)

/-- `logAddExp` of a computed sum and a computed product: the larger of the two errors is
passed on. -/
roundoff theorem logAddExp_of_sum :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x y z : Model fmt)
      (hout : isFinite (logAddExp (Model.add x y) (Model.mul y z)) = true) =>
    Model.toReal (logAddExp (Model.add x y) (Model.mul y z))

/-! ## E4M3 through binary32 -/

/-- At the sixteen pairs of the words `0x30`, `0x38`, `0xB8` and `0x48` of E4M3, the arguments
`1 / 2`, `1`, `-1` and `4`, the binary32 result of `logAddExp` passes `throughChecked₂`. In
E4M3 the result at `(1, 1)` is `1.75`, the word nearest to `1.6931`. -/
theorem logAddExp_sixteen_pairs :
    [0x30, 0x38, 0xB8, 0x48].all (fun first => [0x30, 0x38, 0xB8, 0x48].all fun second =>
      throughChecked₂ FloatFormat.e4m3 FloatFormat.binary32 (fun u v => logAddExpChecked u v)
        (Model.ofNatBits first) (Model.ofNatBits second)) = true ∧
      through₂ FloatFormat.e4m3 FloatFormat.binary32 (fun u v => logAddExp u v)
        (Model.ofNatBits 0x38) (Model.ofNatBits 0x38) = Model.ofNatBits 0x3E := by
  decide +kernel

/-- In E4M3, `logAddExp 1 1` computed in binary32 and rounded back is `log (2 e)` rounded
once. -/
theorem logAddExp_one_one_e4m3 :
    RoundsTo FloatFormat.e4m3 .nearest
      (FloatLib.Numerics.logAddExp ((1 : ℚ) : ℝ) ((1 : ℚ) : ℝ))
      (decide (FloatLib.Numerics.logAddExp ((1 : ℚ) : ℝ) ((1 : ℚ) : ℝ) < 0))
      (through₂ FloatFormat.e4m3 FloatFormat.binary32 (fun u v => logAddExp u v)
        (Model.ofNatBits 0x38) (Model.ofNatBits 0x38)) := by
  have hx : toRat? (Model.ofNatBits 0x38 : Model FloatFormat.e4m3) = some 1 := by
    decide +kernel
  exact through_logAddExp_roundsTo (by decide) (by decide) (by decide) hx hx
    (by decide +kernel)

-- The theorems rest on the three standard axioms only.
run_cmd do
  for name in [``logAddExp_eq_roundReal, ``logAddExp_roundsTo, ``logAddExp_finite_rounding,
      ``logAddExp_rounding, ``abs_toReal_logAddExp_sub_le, ``isFinite_logAddExp_of_mixedError,
      ``Enclosure.converges_logAddExp, ``logAddExp_eq_max_add,
      ``abs_logAddExp_sub_logAddExp_le, ``exp_foldl_logAddExp, ``through_logAddExp_roundsTo,
      ``logAddExp_mixed, ``logAddExp_bound, ``logAddExp_of_sum, ``logAddExp_sixteen_pairs,
      ``logAddExp_one_one_e4m3] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.LogAddExp
