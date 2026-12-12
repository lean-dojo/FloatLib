module

public import Mathlib.Init
public import Mathlib.Tactic.TypeStar

/-!
# Choosing between adjacent codes at a threshold

Only the two comparisons with the threshold matter. A stream of bits and a rational target can
therefore make the same choice without sharing either their values or their thresholds.
-/

@[expose] public section

namespace FloatLib.Numerics

/-- Choose the lower code below the threshold, its successor above, and the even code otherwise. -/
abbrev nearestCodeAt {α : Type*} [LT α] [DecidableLT α] (lower : Nat) (target threshold : α) :
    Nat :=
  if target < threshold then lower else if threshold < target then lower + 1
  else if lower % 2 = 0 then lower else lower + 1

/-- The threshold decision stays in the closed interval between the two adjacent codes. -/
theorem nearestCodeAt_bounds {α : Type*} [LT α] [DecidableLT α] (lower : Nat)
    (target threshold : α) :
    lower ≤ nearestCodeAt lower target threshold ∧
      nearestCodeAt lower target threshold ≤ lower + 1 := by
  unfold nearestCodeAt
  repeat' split
  all_goals exact ⟨by omega, by omega⟩

/-- Agreement of the two strict comparisons suffices for the same threshold decision. -/
theorem nearestCodeAt_congr {α β : Type*} [LT α] [DecidableLT α] [LT β] [DecidableLT β]
    (lower : Nat) {target threshold : α} {other boundary : β}
    (hbelow : target < threshold ↔ other < boundary)
    (habove : threshold < target ↔ boundary < other) :
    nearestCodeAt lower target threshold = nearestCodeAt lower other boundary := by
  simp only [nearestCodeAt, hbelow, habove]

end FloatLib.Numerics
