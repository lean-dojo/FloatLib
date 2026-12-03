/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Approximation
public import FloatLib.Numerics.Enclosure.Elementary.BinaryGridProof
public import FloatLib.Numerics.Enclosure.Elementary.Convergence
public import FloatLib.Numerics.Enclosure.Increasing

/-!
# Logarithms and exponentials of rational enclosures

`Enclosure.log x degree` encloses the logarithm of one positive rational, and it converges as the
degree grows (`converges_log`, and `converges_exp` for the exponential). `Enclosure.expGrid q`
are enclosures of `exp q` that start on a binary grid, where the numbers stay short, and go on
with the rational Taylor enclosures, whose convergence is proved (`converges_expGrid`). A real
that is itself
known by an enclosure `[a, b]` of positive rationals has its logarithm between `log a` and
`log b`, since the logarithm increases. `Enclosure.logInterval interval precision` is the lower
end of an enclosure of `log a` and the upper end of one of `log b`, each at most
`2 ^ -precision` wide.

* `contains_logInterval`: it contains the logarithm of every real of the interval.
* `logInterval_bounds`: its ends are within `2 ^ -precision` of `log a` and `log b`.
* `Converges.log`: the logarithms of enclosures that converge to a positive real, at the
  precisions `0, 1, 2, …`, converge to the logarithm of that real.

The exponential of a real known by enclosures is their image under the exponential function,
an instance of `Increasing.image`: `Enclosure.expImage`, with `Converges.exp`. The enclosures
are rounded outward to a binary grid first, so the exponential is taken at short rationals.
-/

@[expose] public section

namespace FloatLib.Numerics.Enclosure

open Filter RationalInterval
open scoped Topology

/-- The enclosures `Enclosure.exp x` converge to `exp x` at every rational `x`. -/
theorem converges_exp (x : ℚ) : Converges (exp x) (Real.exp x) :=
  ⟨contains_exp x, tendsto_exp_lo x, tendsto_exp_hi x⟩

/-- Enclosures of `exp q` at a rational `q`: on a binary grid at the indices below `2 ^ 20`, and
the rational Taylor enclosures `Enclosure.exp q` after them. -/
def expGrid (q : ℚ) : ℕ → RationalInterval :=
  prefixed (fun n => BinaryGrid.exp q (n / 8 + 8) (n + expScale q + 16)) (2 ^ 20)
    (fun n => exp q n)

/-- The enclosures `expGrid q` converge to `exp q` at every rational `q`. -/
theorem converges_expGrid (q : ℚ) : Converges (expGrid q) (Real.exp q) :=
  (converges_exp q).prefixed fun _ _ => BinaryGrid.contains_exp q _ _

/-- The enclosures `Enclosure.log x` converge to `log x` at every positive rational `x`. -/
theorem converges_log {x : ℚ} (hx : 0 < x) : Converges (log x) (Real.log x) :=
  ⟨fun n => contains_log x n hx, tendsto_log_lo x hx, tendsto_log_hi x hx⟩

/--
An enclosure of the logarithms of the reals of an interval of positive rationals: the lower end
of an enclosure of the logarithm of the lower endpoint and the upper end of one of the upper
endpoint, each at most `2 ^ -precision` wide. An interval with an endpoint that is not positive
gives the point `0`.
-/
def logInterval (interval : RationalInterval) (precision : Nat) : RationalInterval :=
  if h : 0 < interval.lo ∧ 0 < interval.hi then
    ⟨(narrow (log interval.lo) (1 / 2 ^ precision) (2 * precision / 3 + 4)
        (exists_width_two_pow_le (converges_log h.1) (by positivity) _)).lo,
      (narrow (log interval.hi) (1 / 2 ^ precision) (2 * precision / 3 + 4)
        (exists_width_two_pow_le (converges_log h.2) (by positivity) _)).hi⟩
  else point 0

/-- `logInterval` at an interval with positive endpoints. -/
theorem logInterval_of_pos {interval : RationalInterval} (hlo : 0 < interval.lo)
    (hhi : 0 < interval.hi) (precision : Nat) :
    logInterval interval precision =
      ⟨(narrow (log interval.lo) (1 / 2 ^ precision) (2 * precision / 3 + 4)
          (exists_width_two_pow_le (converges_log hlo) (by positivity) _)).lo,
        (narrow (log interval.hi) (1 / 2 ^ precision) (2 * precision / 3 + 4)
          (exists_width_two_pow_le (converges_log hhi) (by positivity) _)).hi⟩ := by
  simp only [logInterval, hlo, hhi, and_self, ↓reduceDIte]

/-- `logInterval` contains the logarithm of every real of an interval with a positive lower
end. -/
theorem contains_logInterval {interval : RationalInterval} (hlo : 0 < interval.lo) {x : ℝ}
    (hx : interval.Contains x) (precision : Nat) :
    (logInterval interval precision).Contains (Real.log x) := by
  have hloReal : (0 : ℝ) < interval.lo := by exact_mod_cast hlo
  have hxpos : 0 < x := hloReal.trans_le hx.1
  have hhiReal : (0 : ℝ) < interval.hi := hxpos.trans_le hx.2
  have hhi : 0 < interval.hi := by exact_mod_cast hhiReal
  have hlower := contains_narrow (fun n => contains_log interval.lo n hlo) (1 / 2 ^ precision)
    (2 * precision / 3 + 4) (exists_width_two_pow_le (converges_log hlo) (by positivity) _)
  have hupper := contains_narrow (fun n => contains_log interval.hi n hhi) (1 / 2 ^ precision)
    (2 * precision / 3 + 4) (exists_width_two_pow_le (converges_log hhi) (by positivity) _)
  rw [logInterval_of_pos hlo hhi]
  exact ⟨hlower.1.trans (Real.log_le_log hloReal hx.1),
    (Real.log_le_log hxpos hx.2).trans hupper.2⟩

/-- The ends of `logInterval` are within `2 ^ -precision` of the logarithms of the endpoints. -/
theorem logInterval_bounds {interval : RationalInterval} (hlo : 0 < interval.lo)
    (hhi : 0 < interval.hi) (precision : Nat) :
    Real.log interval.lo - 1 / 2 ^ precision ≤ (logInterval interval precision).lo ∧
      ((logInterval interval precision).hi : ℝ) ≤ Real.log interval.hi + 1 / 2 ^ precision := by
  have hlower := contains_narrow (fun n => contains_log interval.lo n hlo) (1 / 2 ^ precision)
    (2 * precision / 3 + 4) (exists_width_two_pow_le (converges_log hlo) (by positivity) _)
  have hupper := contains_narrow (fun n => contains_log interval.hi n hhi) (1 / 2 ^ precision)
    (2 * precision / 3 + 4) (exists_width_two_pow_le (converges_log hhi) (by positivity) _)
  have hlowerWidth := Rat.cast_le (K := ℝ).mpr (narrow_width_le (log interval.lo)
    (1 / 2 ^ precision) (2 * precision / 3 + 4)
    (exists_width_two_pow_le (converges_log hlo) (by positivity) _))
  have hupperWidth := Rat.cast_le (K := ℝ).mpr (narrow_width_le (log interval.hi)
    (1 / 2 ^ precision) (2 * precision / 3 + 4)
    (exists_width_two_pow_le (converges_log hhi) (by positivity) _))
  push_cast at hlowerWidth hupperWidth
  rw [logInterval_of_pos hlo hhi]
  exact ⟨by linarith [hlower.2], by linarith [hupper.1]⟩

/-- The exponential function with its enclosures at the rationals, on an interval with distinct
ends. -/
def expIncreasing {lo hi : ℚ} (h : lo < hi) : Increasing lo hi :=
  ⟨expGrid, h, Real.exp, Real.exp_strictMono.strictMonoOn _, fun q _ _ => converges_expGrid q⟩

/-- The enclosures of `expIncreasing` are those of the exponential function. -/
theorem expIncreasing_encloses {lo hi : ℚ} (h : lo < hi) :
    (expIncreasing h).Encloses Real.exp :=
  ⟨Real.exp_strictMono.strictMonoOn _, fun q _ _ => converges_expGrid q⟩

/-- Enclosures of `exp x` for a real `x` known by the enclosures `X`: the image under the
exponential function of `X` with its ends rounded outward to multiples of `2 ^ -(n + 2)`, on
the interval that reaches one beyond the first enclosure on each side. -/
def expImage (X : ℕ → RationalInterval) (n : ℕ) : RationalInterval :=
  if h : (X 0).lo - 1 < (X 0).hi + 1 then
    (expIncreasing h).image (fun m => (X m).dyadicHull (m + 2)) n
  else point 0

end FloatLib.Numerics.Enclosure

namespace FloatLib.Numerics.RationalInterval

open Filter
open scoped Topology

/-- The logarithms of enclosures with positive lower ends that converge to `x`, the enclosure
`n` at the precision `n`, converge to `log x`. -/
theorem Converges.log {intervals : Nat → RationalInterval} {x : ℝ} (h : Converges intervals x)
    (hpos : ∀ n, 0 < (intervals n).lo) :
    Converges (fun n => Enclosure.logInterval (intervals n) n) (Real.log x) := by
  have hx : 0 < x := lt_of_lt_of_le (by exact_mod_cast hpos 0) (h.contains 0).1
  have hhi : ∀ n, 0 < (intervals n).hi := fun n => by
    exact_mod_cast hx.trans_le (h.contains n).2
  have hpow : Tendsto (fun n : Nat => (1 : ℝ) / 2 ^ n) atTop (𝓝 0) := by
    have hhalf := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)
    refine hhalf.congr fun n => ?_
    rw [one_div_pow]
  have hlo := (Real.continuousAt_log hx.ne').tendsto.comp h.lo
  have hhigh := (Real.continuousAt_log hx.ne').tendsto.comp h.hi
  refine ⟨fun n => Enclosure.contains_logInterval (hpos n) (h.contains n) n, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hlo.sub hpow)
      tendsto_const_nhds (fun n => (Enclosure.logInterval_bounds (hpos n) (hhi n) n).1)
      (fun n => (Enclosure.contains_logInterval (hpos n) (h.contains n) n).1)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hhigh.add hpow)
      (fun n => (Enclosure.contains_logInterval (hpos n) (h.contains n) n).2)
      (fun n => (Enclosure.logInterval_bounds (hpos n) (hhi n) n).2)

/-- The images under `exp` of enclosures that converge to `x` converge to `exp x`. -/
theorem Converges.exp {intervals : Nat → RationalInterval} {x : ℝ} (h : Converges intervals x) :
    Converges (Enclosure.expImage intervals) (Real.exp x) := by
  have hfirst := h.contains 0
  have horder : (intervals 0).lo ≤ (intervals 0).hi := lo_le_hi hfirst
  have hlt : (intervals 0).lo - 1 < (intervals 0).hi + 1 := by linarith
  have hfun : Enclosure.expImage intervals =
      (Enclosure.expIncreasing hlt).image fun m => (intervals m).dyadicHull (m + 2) := by
    funext n
    simp only [Enclosure.expImage, hlt, ↓reduceDIte]
  have hmem : x ∈ Set.Icc (((intervals 0).lo - 1 : ℚ) : ℝ) (((intervals 0).hi + 1 : ℚ) : ℝ) := by
    constructor
    · push_cast
      linarith [hfirst.1]
    · push_cast
      linarith [hfirst.2]
  rw [hfun]
  exact (Enclosure.expIncreasing hlt).converges_image (Enclosure.expIncreasing_encloses hlt)
    (h.dyadicHull 2) hmem Real.continuous_exp.continuousWithinAt

end FloatLib.Numerics.RationalInterval
