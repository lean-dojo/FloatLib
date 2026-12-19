/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Refine.Arithmetic
public import FloatLib.Numerics.Exact.RationalRoot.Runtime

/-!
# Any format, from the values of its words

A `Table` lists the words of a format with their values and sign bits, and gives the smallest
normal magnitude if the format has subnormals. That is the whole description: `Table.arithmetic`
derives the arithmetic that the contracts need, so every profile, check, refutation and
implementation theorem of `Refine.Contract` and `Refine.Profile` applies to the format at once. A
new format, designed by hand or by a program (a 4-bit float, a codebook, a lookup table), needs no
other code. `Table.symmetric` builds the usual layout from the positive finite values, and
`Table.features` says which features of the IEEE 754 binary formats the format has.

The rounding is exact, by comparison with every word:

* a rational `q` rounds between the largest finite value at most `q` and the smallest at least
  `q`, and a square root `√q` between the values whose squares bracket `q`. Since the format has a
  zero, a nonzero value never lies between neighbours of opposite signs;
* `.towardZero`, `.up`, `.down` and `.away` take the neighbour their name says. `.nearest` takes
  the nearer one and breaks a tie toward the lower neighbour when its position in the list is even
  and the upper one otherwise (the even code, for a list in code order with one word per value);
  `.nearestAway` breaks it toward the larger magnitude; `.stochastic` takes the lower neighbour
  for even entropy and the upper one for odd entropy;
* beyond the finite values, `.native` overflow gives the infinity of the sign, or the format's NaN
  when it has no infinity, once the direction rounds away from the last finite value: `.up`,
  `.down` or `.away` toward the overflow, and the nearest directions past half the gap between the
  last two finite values (the IEEE 754 threshold, for a format whose last gap is its last ulp).
  `.saturate` gives the last finite value, and so does `.native` in a format with neither an
  infinity nor a NaN. The gap is the distance from the last finite value to the nearest finite
  value inward, of either sign, and zero when there is none;
* a result of value zero is the zero of the exact value's sign. `.flushToZero` replaces a result
  below the smallest normal magnitude by that zero as well. `.flushTinyAfterRounding` has no
  rounding here: its tininess test needs a precision, which a list of values does not give, so
  contracts under it constrain only exact zero results in a table format.

`next` steps to the word of the next larger value (the first such word in the list), and to an
infinity at the end; `prev` steps down the same way. Two words with one value are never steps
apart, and the step from `-1/2` is to the first zero in the list.
-/

@[expose] public section

namespace FloatLib.Numerics.Refine

/-- Whether an exact value is negative. -/
def Exact.negative : Exact → Bool
  | .rat q => decide (q < 0)
  | .sqrt _ => false

/-- A format given by its words: the value and the sign bit of each, in code order. -/
structure Table where
  /-- The value and the sign bit of each word. -/
  words : List (NumericalValue ℚ × Bool)
  /-- A format has a word. -/
  nonempty : 0 < words.length := by decide
  /-- A format has a zero, which every rounding toward it and every flush needs. -/
  zero_mem : words.any (·.1 == .finite 0) = true := by decide
  /-- The smallest normal magnitude, when the format has subnormals below it. -/
  minNormal : Option ℚ := none

namespace Table

variable (T : Table)

/-- The words, as positions in the list. -/
abbrev Word : Type := Fin T.words.length

/-- The value of a word. -/
def value (w : T.Word) : NumericalValue ℚ := (T.words.get w).1

/-- The sign bit of a word. -/
def signBit (w : T.Word) : Bool := (T.words.get w).2

/-- Every word, in code order. -/
def all : List T.Word := List.finRange T.words.length

/-- The finite words with their values, in code order. -/
def finite : List (T.Word × ℚ) :=
  T.all.filterMap fun w => (T.value w).finite?.map (w, ·)

/-- The first word with value `v` and sign bit `sign`. -/
def find? (v : NumericalValue ℚ) (sign : Bool) : Option T.Word :=
  T.all.find? fun w => T.value w == v && T.signBit w == sign

/-- The zero of a sign: the zero with that sign bit, else the other zero (`zero_mem` says there is
one; the first word is the unreachable last resort). -/
def zero (sign : Bool) : T.Word :=
  (T.find? (.finite 0) sign).getD <| (T.find? (.finite 0) !sign).getD ⟨0, T.nonempty⟩

/-- The infinity of a sign, if the format has one. -/
def infinity? (negative : Bool) : Option T.Word :=
  T.all.find? fun w => T.value w == .infinity negative

/-- A NaN or other exceptional word, if the format has one. -/
def exceptional? : Option T.Word :=
  T.all.find? fun w => !(T.value w).isFinite && match T.value w with
    | .infinity _ => false
    | _ => true

/-- A word below the smallest normal magnitude that is not zero. -/
def isSubnormal (q : ℚ) : Bool :=
  match T.minNormal with
  | some m => q != 0 && decide (|q| < m)
  | none => false

/-- The operand read with subnormals as zeros. -/
def flush (w : T.Word) : T.Word :=
  match T.value w with
  | .finite q => if T.isSubnormal q then T.zero (T.signBit w) else w
  | _ => w

/-- The first finite word whose value is least, or greatest when `greatest`, among those `keep`
accepts. -/
def best (greatest : Bool) (keep : ℚ → Bool) : Option (T.Word × ℚ) :=
  (T.finite.filter fun p => keep p.2).foldl
    (fun acc p => match acc with
      | none => some p
      | some a => if (if greatest then a.2 < p.2 else p.2 < a.2) then some p else some a)
    none

/-- Where an exact value lies against a finite value `v`: `.lt` below, `.eq` on it, `.gt` above.
Square roots compare by exact integer powers (`compareRoot`). -/
def compareExact : Exact → ℚ → Ordering
  | .rat q, v => compare q v
  | .sqrt q, v => compareRoot q 2 v

/-- The magnitude test of `.towardZero` and `.away`: whether the lower neighbour is the one of
smaller magnitude. -/
def lowerIsSmaller (e : Exact) : Bool := !e.negative

/-- The choice between the neighbours `l` below and `u` above an exact value: `true` for `l`. -/
def pickLower (p : QuantizationPolicy) (stochasticLower : Bool) (e : Exact)
    (l u : T.Word × ℚ) : Bool :=
  match p.rounding with
  | .towardZero => Table.lowerIsSmaller e
  | .up => false
  | .down => true
  | .away => !Table.lowerIsSmaller e
  | .nearest =>
      match compareExact e ((l.2 + u.2) / 2) with
      | .lt => true
      | .gt => false
      | .eq => l.1.val % 2 == 0
  | .nearestAway =>
      match compareExact e ((l.2 + u.2) / 2) with
      | .lt => true
      | .gt => false
      | .eq => !Table.lowerIsSmaller e
  | .stochastic => stochasticLower

/-- `pickLower` uses its stochastic choice only for stochastic rounding. -/
theorem pickLower_entropy {p : QuantizationPolicy} (h : p.rounding ≠ .stochastic) (b : Bool)
    (e : Exact) (l u : T.Word × ℚ) : T.pickLower p b e l u = T.pickLower p false e l u := by
  unfold pickLower
  cases hr : p.rounding <;> simp_all

/-- Whether a value beyond the last finite value `last`, with `gap` the distance to the one before,
rounds past it: the overflow of the rounding direction, for an exact value above (`up`) or below. -/
def overflows (p : QuantizationPolicy) (above : Bool) (e : Exact) (last gap : ℚ) : Bool :=
  let beyondHalf := compareExact e (if above then last + gap / 2 else last - gap / 2)
  match p.rounding with
  | .towardZero => false
  | .up => above
  | .down => !above
  | .away => true
  | .nearest | .nearestAway | .stochastic =>
      if above then beyondHalf != .lt else beyondHalf != .gt

/-- The result beyond the last finite word `last`: an infinity, the NaN, or `last`. -/
def overflowResult (p : QuantizationPolicy) (above : Bool) (e : Exact) (last : T.Word × ℚ)
    (gap : ℚ) : T.Word :=
  if p.overflow == .native && overflows p above e last.2 gap then
    (T.infinity? !above).getD (T.exceptional?.getD last.1)
  else last.1

/-- The gap between the last finite value and the nearest finite value inward of it, of either sign;
`0` when there is none. -/
def lastGap (above : Bool) (last : ℚ) : ℚ :=
  match T.best above (fun v => if above then v < last else last < v) with
  | some p => |last - p.2|
  | none => 0

/-- The rounding before the underflow rule, with the stochastic choice `b`. -/
def roundGradual (p : QuantizationPolicy) (b : Bool) (e : Exact) : T.Word :=
  let lower := T.best true fun v => compareExact e v != .lt
  let upper := T.best false fun v => compareExact e v != .gt
  match lower, upper with
  | some l, some u =>
      if compareExact e l.2 == .eq then l.1
      else if compareExact e u.2 == .eq then u.1
      else if T.pickLower p b e l u then l.1 else u.1
  | some l, none => T.overflowResult p true e l (T.lastGap true l.2)
  | none, some u => T.overflowResult p false e u (T.lastGap false u.2)
  | none, none => T.zero false

/-- The rounding of a nonzero exact value with the stochastic choice `b`, then the underflow
rule. -/
def roundChoice (p : QuantizationPolicy) (b : Bool) (e : Exact) : T.Word :=
  let r := T.roundGradual p b e
  let tiny := match T.value r with
    | .finite v => T.isSubnormal v
    | _ => false
  let r := if T.value r == .finite 0 then T.zero e.negative else r
  match p.underflow with
  | .gradual => r
  | .flushToZero | .flushTinyAfterRounding => if tiny then T.zero e.negative else r

/-- The rounding of a nonzero exact value; `none` under `.flushTinyAfterRounding`, whose tininess
test needs a precision that a list of values does not give. -/
def round (p : QuantizationPolicy) (entropy : ℕ) (e : Exact) : Option T.Word :=
  if p.underflow == .flushTinyAfterRounding then none
  else some (T.roundChoice p (entropy % 2 == 0) e)

/-- The next word up: the first word of the next larger finite value, or the positive infinity. -/
def next (w : T.Word) : T.Word :=
  let up (v : ℚ) := (T.best false fun u => v < u).map (·.1)
  match T.value w with
  | .finite v => (up v).getD ((T.infinity? false).getD w)
  | .infinity true => ((T.best false fun _ => true).map (·.1)).getD w
  | _ => w

/-- The next word down: the first word of the next smaller finite value, or the negative
infinity. -/
def prev (w : T.Word) : T.Word :=
  let down (v : ℚ) := (T.best true fun u => u < v).map (·.1)
  match T.value w with
  | .finite v => (down v).getD ((T.infinity? true).getD w)
  | .infinity false => ((T.best true fun _ => true).map (·.1)).getD w
  | _ => w

/-- The text of a word: its value, with `-0` for a negative zero. -/
def text (w : T.Word) : String :=
  if T.value w == .finite 0 && T.signBit w then "-0" else toString (T.value w)

/-- The words the searches try: all of them up to 64, and every word of a regular sample beyond. -/
def probes : List T.Word :=
  let n := T.words.length
  if n ≤ 64 then T.all else T.all.filter fun w => w.val % (n / 32) == 0 || w.val + 1 == n

/-- Which of the features of the IEEE 754 binary formats the format has: both signed zeros, both
infinities, a NaN, subnormal values, and a set of finite values closed under negation. -/
def features : List (String × Bool) :=
  [("signed zeros", (T.find? (.finite 0) true).isSome && (T.find? (.finite 0) false).isSome),
    ("infinities", (T.infinity? false).isSome && (T.infinity? true).isSome),
    ("NaN", T.exceptional?.isSome),
    ("subnormals", T.finite.any fun p => T.isSubnormal p.2),
    ("closed under negation", T.finite.all fun p => T.finite.any fun p' => p'.2 == -p.2)]

/-- The arithmetic of the format. -/
def arithmetic : Arithmetic where
  Word := T.Word
  value := T.value
  signBit := T.signBit
  zero := T.zero
  flush := T.flush
  round := T.round
  round_entropy p e v h := by
    unfold round roundChoice roundGradual
    simp only [T.pickLower_entropy h]
  round_isSome p e v := by
    simp only [round]
    split <;> rfl
  next := T.next
  prev := T.prev
  probes := T.probes
  text := T.text

/-- A symmetric format: `+0` and `-0`, the positive finite values `positive` and their negatives,
the infinities when `infinities`, a NaN when `nan`, and subnormals below `minNormal`. -/
def symmetric (positive : List ℚ) (infinities nan : Bool := false) (minNormal : Option ℚ := none) :
    Table where
  words :=
    ((.finite 0, false) :: positive.map fun v => (.finite v, false)) ++
    (if infinities then [(.infinity false, false)] else []) ++
    ((.finite 0, true) :: positive.map fun v => (.finite (-v), true)) ++
    (if infinities then [(.infinity true, true)] else []) ++
    (if nan then [(.exceptional (.nan), false)] else [])
  nonempty := by simp
  zero_mem := by simp
  minNormal := minNormal

end Table

/-- A table is used where an arithmetic is expected, as in `#refines P, Q in e2m1`. -/
instance : CoeOut Table Arithmetic := ⟨Table.arithmetic⟩

end FloatLib.Numerics.Refine
