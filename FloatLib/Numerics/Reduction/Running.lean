/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import Mathlib.Init -- Standard source linters.
public import Mathlib.Tactic.TypeStar

/-!
# Running reductions of a list

`Numerics.runningReduction op values` lists the reductions of the nonempty prefixes of `values`
from the left by `op`: entry `k` is `op` reduced over the first `k + 1` entries, and the first
entry is the first entry of the list. `Numerics.runningFrom op total values` is the same from a
starting value `total`, which it lists first.

Both are scans of the list (`runningFrom_eq_scanl`, `runningReduction_cons`). They are written
by structural recursion so that the kernel evaluates them at literals. The running reductions
of the library by one operation, such as `Model.cumLogSumExp`, are instances.
-/

@[expose] public section

namespace FloatLib.Numerics

variable {α : Type*} {β : Type*}

/-- The reductions of the prefixes of `values` from the left by `op`, starting from `total`:
`total` first, then `total` reduced with one more entry at a time. -/
def runningFrom (op : α → β → α) (total : α) : List β → List α
  | [] => [total]
  | value :: rest => total :: runningFrom op (op total value) rest

/-- The reductions of the prefixes from a starting value are the scan of the list. -/
theorem runningFrom_eq_scanl (op : α → β → α) (total : α) (values : List β) :
    runningFrom op total values = values.scanl op total := by
  induction values generalizing total with
  | nil => simp [runningFrom]
  | cons value rest ih => simp [runningFrom, ih]

/-- The reductions of the nonempty prefixes of a list from the left by `op`: entry `k` is `op`
reduced over the first `k + 1` entries. The empty list has none. -/
def runningReduction (op : α → α → α) : List α → List α
  | [] => []
  | first :: rest => runningFrom op first rest

/-- The running reduction of a nonempty list is its scan by `op` from its first entry. -/
theorem runningReduction_cons (op : α → α → α) (first : α) (rest : List α) :
    runningReduction op (first :: rest) = rest.scanl op first :=
  runningFrom_eq_scanl op first rest

/-- The running reduction has one entry for each entry of the list. -/
theorem length_runningReduction (op : α → α → α) (values : List α) :
    (runningReduction op values).length = values.length := by
  cases values with
  | nil => rfl
  | cons first rest => rw [runningReduction_cons, List.length_scanl, List.length_cons]

/-- The last entry of the running reduction is the reduction of the whole list. -/
theorem getLast?_runningReduction (op : α → α → α) (first : α) (rest : List α) :
    (runningReduction op (first :: rest)).getLast? = some (rest.foldl op first) := by
  rw [runningReduction_cons]
  exact List.getLast?_scanl

end FloatLib.Numerics
