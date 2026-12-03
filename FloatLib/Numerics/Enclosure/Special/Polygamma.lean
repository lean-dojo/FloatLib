/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Special.Zeta
public import FloatLib.Numerics.SpecialFunctions.Polygamma

/-!
# Enclosures of the polygamma functions

`Enclosure.polygamma n x` are rational enclosures of `Numerics.polygamma n x = ψ⁽ⁿ⁾ x` for
`n ≥ 1` at a rational `x`, and they converge to it (`converges_polygamma`). They are an instance
of the enclosures of the Hurwitz zeta function at the integer `s = n + 1`, where every power is
rational: `ψ⁽ⁿ⁾ x = (-1) ^ (n + 1) n ! (∑ i < m, 1 / (x + i) ^ (n + 1) + ζ (n + 1, x + m))` with
as many steps `m` as make `x + m` positive (`polygammaShift`).
-/

@[expose] public section

open scoped Nat

namespace FloatLib.Numerics.Enclosure

open Filter RationalInterval
open scoped Topology

/-- The number of steps that carry `x` to a positive argument: `⌊-x⌋ + 1` for `x ≤ 0`, and none
for `0 < x`. -/
def polygammaShift (x : ℚ) : ℕ :=
  (⌊-x⌋ + 1).toNat

/-- The shifted argument is positive. -/
theorem add_polygammaShift_pos (x : ℚ) : 0 < x + (polygammaShift x : ℚ) := by
  have hfloor : -x < (⌊-x⌋ : ℚ) + 1 := Int.lt_floor_add_one (-x)
  have hnat : (((⌊-x⌋ + 1 : ℤ)) : ℚ) ≤ ((⌊-x⌋ + 1).toNat : ℚ) := by
    exact_mod_cast Int.self_le_toNat (⌊-x⌋ + 1)
  rw [polygammaShift]
  push_cast at hnat
  linarith

/-- The sum `∑ i < m, 1 / (x + i) ^ (n + 1)` of the shift. -/
def polygammaSum (n : ℕ) (x : ℚ) (m : ℕ) : ℚ :=
  ((List.range m).map fun i : ℕ => 1 / (x + (i : ℚ)) ^ (n + 1)).sum

/-- The sum of the shift, as a sum over a range. -/
theorem polygammaSum_eq (n : ℕ) (x : ℚ) (m : ℕ) :
    polygammaSum n x m = ∑ i ∈ Finset.range m, 1 / (x + (i : ℚ)) ^ (n + 1) := by
  rw [polygammaSum, sum_map_range]

/-- Enclosures of `ψ⁽ⁿ⁾ x` for `n ≥ 1` at a rational `x`: those of `ζ (n + 1, x + m)` plus the
sum of the shift, times `(-1) ^ (n + 1) n !`. -/
def polygamma (n : ℕ) (x : ℚ) (precision : ℕ) : RationalInterval :=
  ((zeta ((n + 1 : ℕ) : ℚ) (x + (polygammaShift x : ℚ)) (add_polygammaShift_pos x)
    precision).add (point (polygammaSum n x (polygammaShift x)))).scale
      ((-1) ^ (n + 1) * (n ! : ℚ))

/--
**The enclosures of the polygamma functions converge.** For `n ≥ 1` and every rational `x`, the
enclosures `Enclosure.polygamma n x` contain `Numerics.polygamma n x`, and their endpoints tend
to it.
-/
theorem converges_polygamma {n : ℕ} (hn : n ≠ 0) (x : ℚ) :
    Converges (polygamma n x) (Numerics.polygamma n (x : ℝ)) := by
  have hs : (1 : ℚ) < ((n + 1 : ℕ) : ℚ) := by
    have : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    exact_mod_cast Nat.lt_succ_of_le this
  have hpositive := add_polygammaShift_pos x
  have hreal : (0 : ℝ) < (x : ℝ) + (polygammaShift x : ℝ) := by exact_mod_cast hpositive
  have h := ((converges_zeta hs hpositive).add
    (Converges.const (polygammaSum n x (polygammaShift x)))).scale
      ((-1) ^ (n + 1) * (n ! : ℚ))
  have hvalue : (((-1) ^ (n + 1) * (n ! : ℚ) : ℚ) : ℝ) *
      (Numerics.zeta ((((n + 1 : ℕ) : ℚ)) : ℝ) (((x + (polygammaShift x : ℚ) : ℚ)) : ℝ) +
        ((polygammaSum n x (polygammaShift x) : ℚ) : ℝ)) = Numerics.polygamma n (x : ℝ) := by
    rw [Numerics.polygamma_eq_sum_add hn hreal, polygammaSum_eq]
    push_cast
    ring
  rw [hvalue] at h
  exact h

end FloatLib.Numerics.Enclosure
