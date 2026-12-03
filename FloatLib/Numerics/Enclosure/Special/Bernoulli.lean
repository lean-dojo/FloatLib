/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Kernel.QProof
public import Mathlib.NumberTheory.Bernoulli

/-!
# A table of Bernoulli numbers

Mathlib's `bernoulli'` is defined by a recursion over all smaller indices, which neither Lean's
kernel nor compiled code can run beyond the first few. `Numerics.bernoulliTable n` is the list
`[B'_0, …, B'_{n-1}]`, built one entry at a time from the entries before it with running
binomial coefficients, in about `n ^ 2 / 2` rational operations. `bernoulliTable_eq` says that it
is Mathlib's numbers, and `getD_bernoulliTable` reads one entry.
-/

@[expose] public section

namespace FloatLib.Numerics

/--
The sum `∑ C(n, i) / (n - i + 1) * b_i` over the entries `b_i` of a list, where the first entry
has the index `k` and `c` is the binomial coefficient `C(n, k)`.
-/
def bernoulliSum (n : ℕ) : List ℚ → ℕ → ℕ → ℚ
  | [], _, _ => 0
  | b :: rest, k, c =>
      Kernel.Q.add (Kernel.Q.mul (Kernel.Q.mk (Int.ofNat c) (n - k + 1)) b)
        (bernoulliSum n rest (k + 1) (c * (n - k) / (k + 1)))

/-- The list `[B'_0, …, B'_{n-1}]` of the first `n` Bernoulli numbers, in Mathlib's convention
`bernoulli'` with `B'_1 = 1 / 2`. -/
def bernoulliTable : ℕ → List ℚ
  | 0 => []
  | n + 1 => bernoulliTable n ++ [Kernel.Q.sub 1 (bernoulliSum n (bernoulliTable n) 0 1)]

/-- `bernoulliSum` over the values of `f` at `k, …, k + m - 1`, with the binomial coefficient of
the first index. -/
theorem bernoulliSum_eq (n : ℕ) (f : ℕ → ℚ) (m k : ℕ) (hk : k + m ≤ n) :
    bernoulliSum n ((List.range' k m).map f) k (n.choose k) =
      ∑ i ∈ Finset.range m, (n.choose (k + i) : ℚ) / ((n : ℚ) - ((k + i : ℕ) : ℚ) + 1) *
        f (k + i) := by
  induction m generalizing k with
  | zero => simp [bernoulliSum]
  | succ m ih =>
    have hnext : n.choose k * (n - k) / (k + 1) = n.choose (k + 1) := by
      rw [← Nat.choose_succ_right_eq]
      exact Nat.mul_div_cancel _ (Nat.succ_pos k)
    have hden : (((n - k + 1 : ℕ) : ℤ) : ℚ) = (n : ℚ) - (k : ℚ) + 1 := by
      have hle : k ≤ n := by omega
      push_cast [Nat.cast_sub hle]
      ring
    rw [List.range'_succ, List.map_cons, bernoulliSum, hnext, ih (k + 1) (by omega),
      Kernel.Q.add_eq, Kernel.Q.mul_eq, Kernel.Q.mk_eq, Rat.mkRat_eq_div, Finset.sum_range_succ']
    have hfirst : ((Int.ofNat (n.choose k) : ℤ) : ℚ) / (((n - k + 1 : ℕ) : ℤ) : ℚ) * f k =
        (n.choose (k + 0) : ℚ) / ((n : ℚ) - ((k + 0 : ℕ) : ℚ) + 1) * f (k + 0) := by
      rw [hden]
      simp
    have hshift : ∀ i : ℕ, k + 1 + i = k + (i + 1) := fun i => by omega
    simp only [hshift]
    rw [add_comm]
    congr 1

/-- The table is Mathlib's Bernoulli numbers `bernoulli'`. -/
theorem bernoulliTable_eq (n : ℕ) : bernoulliTable n = (List.range n).map bernoulli' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsum := bernoulliSum_eq n bernoulli' n 0 (by omega)
    rw [List.range'_eq_map_range] at hsum
    simp only [Nat.zero_add, Nat.choose_zero_right, List.map_id'] at hsum
    rw [bernoulliTable, ih, List.range_succ, List.map_append, List.map_singleton,
      Kernel.Q.sub_eq, bernoulli'_def n, hsum]

/-- The entry `j` of a table with more than `j` entries is the Bernoulli number `bernoulli' j`. -/
theorem getD_bernoulliTable {n j : ℕ} (hj : j < n) :
    (bernoulliTable n).getD j 0 = bernoulli' j := by
  rw [bernoulliTable_eq, List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

end FloatLib.Numerics
