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
`2 ^ -precision` wide. Each starts at the degree that its endpoint asks for
(`logStartDegree`), so an endpoint next to one, such as `1 + exp (-746)`, takes a few terms of its
series and not a degree that grows with the precision.

* `contains_logInterval`: it contains the logarithm of every real of the interval.
* `logInterval_bounds`: its ends are within `2 ^ -precision` of `log a` and `log b`.
* `Converges.log`: the logarithms of enclosures that converge to a positive real, at the
  precisions `0, 1, 2, …`, converge to the logarithm of that real.

The exponential of a real known by enclosures is their image under the exponential function,
an instance of `Increasing.image`: `Enclosure.expImage`, with `Converges.exp`. The enclosures
are rounded outward to a binary grid first, so the exponential is taken at short rationals. The
image rounds its ends to absolute multiples of a power of two, so each enclosure first gives up a
multiple of `log 2` (`expShift`, `expReduced`) that comes back as a power of two. The upper end of
the reduced enclosure is then next to zero, and the bits of the exponential are relative to its
size there, for a tiny and for a huge one. The multiple follows the upper end of the enclosure at
hand, so it stays right while the enclosures are wide. Each multiple gives its own enclosures and
all of them the same limit.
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
The degree at which `logInterval` first encloses the logarithm of a positive rational `q` to
`precision` bits: the degree `BinaryGrid.logSeriesDegree q precision` that the series in
`(q - 1) / (q + 1)` asks for, a few terms near one, and at most `2 * precision / 3 + 4`, the degree
that `log 2` asks for. `narrow` doubles it while the enclosure is too wide.
-/
def logStartDegree (q : ℚ) (precision : Nat) : Nat :=
  min (2 * precision / 3 + 4) (BinaryGrid.logSeriesDegree q precision)

/--
An enclosure of the logarithms of the reals of an interval of positive rationals: the lower end
of an enclosure of the logarithm of the lower endpoint and the upper end of one of the upper
endpoint, each at most `2 ^ -precision` wide, from the degree `logStartDegree` of each endpoint.
An interval with an endpoint that is not positive gives the point `0`.
-/
def logInterval (interval : RationalInterval) (precision : Nat) : RationalInterval :=
  if h : 0 < interval.lo ∧ 0 < interval.hi then
    ⟨(narrow (log interval.lo) (1 / 2 ^ precision) (logStartDegree interval.lo precision)
        (exists_width_two_pow_le (converges_log h.1) (by positivity) _)).lo,
      (narrow (log interval.hi) (1 / 2 ^ precision) (logStartDegree interval.hi precision)
        (exists_width_two_pow_le (converges_log h.2) (by positivity) _)).hi⟩
  else point 0

/-- `logInterval` at an interval with positive endpoints. -/
theorem logInterval_of_pos {interval : RationalInterval} (hlo : 0 < interval.lo)
    (hhi : 0 < interval.hi) (precision : Nat) :
    logInterval interval precision =
      ⟨(narrow (log interval.lo) (1 / 2 ^ precision) (logStartDegree interval.lo precision)
          (exists_width_two_pow_le (converges_log hlo) (by positivity) _)).lo,
        (narrow (log interval.hi) (1 / 2 ^ precision) (logStartDegree interval.hi precision)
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
    (logStartDegree interval.lo precision)
    (exists_width_two_pow_le (converges_log hlo) (by positivity) _)
  have hupper := contains_narrow (fun n => contains_log interval.hi n hhi) (1 / 2 ^ precision)
    (logStartDegree interval.hi precision)
    (exists_width_two_pow_le (converges_log hhi) (by positivity) _)
  rw [logInterval_of_pos hlo hhi]
  exact ⟨hlower.1.trans (Real.log_le_log hloReal hx.1),
    (Real.log_le_log hxpos hx.2).trans hupper.2⟩

/-- The ends of `logInterval` are within `2 ^ -precision` of the logarithms of the endpoints. -/
theorem logInterval_bounds {interval : RationalInterval} (hlo : 0 < interval.lo)
    (hhi : 0 < interval.hi) (precision : Nat) :
    Real.log interval.lo - 1 / 2 ^ precision ≤ (logInterval interval precision).lo ∧
      ((logInterval interval precision).hi : ℝ) ≤ Real.log interval.hi + 1 / 2 ^ precision := by
  have hlower := contains_narrow (fun n => contains_log interval.lo n hlo) (1 / 2 ^ precision)
    (logStartDegree interval.lo precision)
    (exists_width_two_pow_le (converges_log hlo) (by positivity) _)
  have hupper := contains_narrow (fun n => contains_log interval.hi n hhi) (1 / 2 ^ precision)
    (logStartDegree interval.hi precision)
    (exists_width_two_pow_le (converges_log hhi) (by positivity) _)
  have hlowerWidth := Rat.cast_le (K := ℝ).mpr (narrow_width_le (log interval.lo)
    (1 / 2 ^ precision) (logStartDegree interval.lo precision)
    (exists_width_two_pow_le (converges_log hlo) (by positivity) _))
  have hupperWidth := Rat.cast_le (K := ℝ).mpr (narrow_width_le (log interval.hi)
    (1 / 2 ^ precision) (logStartDegree interval.hi precision)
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

/--
The power of two that `expImage` takes out of the exponential of a real that is at most `hi`:
`2 ^ k` for the integer `k` next to `hi / log 2` (with `1 / log 2` taken as `1.4427`), cut to
magnitudes of at most `2 ^ 20`, so that `2 ^ k` stays a short number however large `hi` is.
-/
def expShift (hi : ℚ) : ℤ :=
  max (-2 ^ 20) (min (2 ^ 20) ⌊hi * (14427 / 10000)⌋)

/-- The power of two is one of finitely many. -/
theorem expShift_mem (hi : ℚ) : expShift hi ∈ Finset.Icc (-2 ^ 20 : ℤ) (2 ^ 20) :=
  Finset.mem_Icc.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- An enclosure of `x - k log 2` from the enclosure `interval` of `x`, with the enclosure of
`log 2` of degree `n + log₂ |k|`, so that its multiple is about `3 ^ -n` wide: `interval` itself
when `k = 0`. -/
def expReduced (k : ℤ) (n : ℕ) (interval : RationalInterval) : RationalInterval :=
  if k = 0 then interval else interval.sub ((log 2 (n + k.natAbs.log2)).scale k)

/-- Enclosures that converge to `x` give reduced enclosures that converge to `x - k log 2`. -/
theorem converges_expReduced {X : ℕ → RationalInterval} {x : ℝ} (h : Converges X x) (k : ℤ) :
    Converges (fun n => expReduced k n (X n)) (x - k * Real.log 2) := by
  unfold expReduced
  split
  · simpa [‹k = 0›] using h
  · simpa using h.sub (((converges_log (by norm_num : (0 : ℚ) < 2)).comp
      (tendsto_add_atTop_nat k.natAbs.log2)).scale k)

/-- Enclosure `n` of `exp x = 2 ^ k * exp (x - k log 2)` for a real `x` with the enclosures `first`
and `interval`, the first one and the one at the index `n`: the image under the exponential function
of the reduced `interval`, with its ends rounded outward to multiples of `2 ^ -(n + 2)`, on the
interval that reaches one beyond the reduced `first` on each side, scaled by `2 ^ k`. -/
def expImageAt (k : ℤ) (first interval : RationalInterval) (n : ℕ) : RationalInterval :=
  if h : (expReduced k 0 first).lo - 1 < (expReduced k 0 first).hi + 1 then
    let reduced := (expReduced k n interval).dyadicHull (n + 2)
    ((expIncreasing h).image (fun _ => reduced) n).scale ((2 : ℚ) ^ k)
  else point 0

/-- For every power of two taken out, the enclosures converge to the exponential. -/
theorem converges_expImageAt {X : ℕ → RationalInterval} {x : ℝ} (h : Converges X x) (k : ℤ) :
    Converges (fun n => expImageAt k (X 0) (X n) n) (Real.exp x) := by
  have hreduced := converges_expReduced h k
  have hfirst := hreduced.contains 0
  have horder := lo_le_hi hfirst
  have hlt : (expReduced k 0 (X 0)).lo - 1 < (expReduced k 0 (X 0)).hi + 1 := by linarith
  have hmem : x - k * Real.log 2 ∈ Set.Icc (((expReduced k 0 (X 0)).lo - 1 : ℚ) : ℝ)
      (((expReduced k 0 (X 0)).hi + 1 : ℚ) : ℝ) := by
    rw [Rat.cast_sub, Rat.cast_add, Rat.cast_one]
    exact ⟨by linarith [hfirst.1], by linarith [hfirst.2]⟩
  have himage := ((expIncreasing hlt).converges_image (expIncreasing_encloses hlt)
    (hreduced.dyadicHull 2) hmem Real.continuous_exp.continuousWithinAt).scale ((2 : ℚ) ^ k)
  have hvalue : (((2 : ℚ) ^ k : ℚ) : ℝ) * Real.exp (x - k * Real.log 2) = Real.exp x := by
    rw [Real.exp_sub, Real.exp_intCast_mul, Real.exp_log two_pos]
    push_cast
    field_simp
  have hfun : (fun n => expImageAt k (X 0) (X n) n) = fun n =>
      ((expIncreasing hlt).image (fun m => (expReduced k m (X m)).dyadicHull (m + 2)) n).scale
        ((2 : ℚ) ^ k) := by
    funext n
    simp only [expImageAt, hlt, ↓reduceDIte]
    rfl
  rw [hfun, ← hvalue]
  exact himage

/-- Enclosures of `exp x` for a real `x` known by the enclosures `X`: enclosure `n` is
`expImageAt k` of `X 0` and `X n` for `k = expShift (X n).hi`. While the upper end of `X n` is at
most about `2 ^ 20 log 2 ≈ 726,800` in magnitude, the upper end of the reduced `X n - k log 2` lies
between about `0` and `log 2`, so the rounding keeps about `n` bits relative to the upper end, for
a tiny `exp x` such as `exp (-703)` and for a huge one. The reduced enclosure is as wide as `X n`:
at `[-1000, 0]` the shift is zero and the exponential is taken down to `-1000`. Beyond that
magnitude the rest of the exponent is left to the exponential. The power of two follows `X n` and
not an earlier enclosure, which may be wide: a power of two far below `exp x` would ask for the
bits between the two. Another choice of the power of two gives other enclosures at an index, with
the same limit: `Converges.exp` takes the limit over the finitely many powers that `expShift`
allows (`Converges.select`). -/
def expImage (X : ℕ → RationalInterval) (n : ℕ) : RationalInterval :=
  let interval := X n
  expImageAt (expShift interval.hi) (X 0) interval n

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
  have hpow := tendsto_const_div_two_pow 1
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
    Converges (Enclosure.expImage intervals) (Real.exp x) :=
  Converges.select (fun k _ => Enclosure.converges_expImageAt h k)
    fun n => Enclosure.expShift_mem (intervals n).hi

end FloatLib.Numerics.RationalInterval
