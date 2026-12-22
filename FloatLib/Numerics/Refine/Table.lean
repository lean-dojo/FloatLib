/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Refine.Arithmetic
public import FloatLib.Numerics.Exact.RationalRoot.Runtime

/-!
# A format from the values of its words

A `Table` lists the words of a format with their values and sign bits, and gives the smallest
normal magnitude if the format has subnormals. The finite values are rationals, and one of them is
zero (`zero_mem`). `Table.arithmetic` derives from them the arithmetic that the contracts need, so
every profile, check, refutation and implementation theorem of `Refine.Contract` and
`Refine.Profile` applies to the format at once. It rounds by value, by the rules below, so a
format whose standard rounds that way, designed by hand or by a program (a 4-bit float, an integer
grid, a codebook), needs no other code. Where a standard rounds by other rules, the contracts of
its table differ from it at the inputs where the rules differ. Posits and takums round in the bit
string, where the boundary between two adjacent words is the value of the code one bit longer
between them, which can differ from their midpoint, and they never round a nonzero value to zero.
In a table of the 6-bit posit values `2^-10 + 2^-10` rounds to `2^-10`, where the Posit Standard
gives `2^-8`, and `2^-16 * 2^-16` rounds to zero, where it gives `2^-16`. Such a format needs an
`Arithmetic` of its own, as the binary formats have one (`BinaryInterchange.Model.arithmetic`). A
format without a zero, such as OCP E8M0, or with values that are not rationals, such as a
logarithmic format with fraction bits in its exponent, has no table, and an `Arithmetic` asks for
rational values and a zero as well. `Table.symmetric` builds the usual layout from the positive
finite values, and `Table.features` says which features of the IEEE 754 binary formats the format
has.

The rounding is exact, by comparison with every word, and depends on the values of the words, not
on their order in the list:

* a rational `q` rounds between the largest finite value at most `q` and the smallest at least
  `q`, and a square root `√q` between the values whose squares bracket `q`. Since the format has a
  zero, a nonzero value never lies between neighbours of opposite signs;
* `.towardZero`, `.up`, `.down` and `.away` take the neighbour their name says. `.nearest` takes
  the nearer one and breaks a tie toward the neighbour at an even `place`: zero is at place `0` and
  the values of each sign at places `1, 2, …` by increasing magnitude, so of two adjacent values
  exactly one is at an even place. In a binary format the place of a value is its code without the
  sign bit, so this is IEEE 754 roundTiesToEven for both signs, however the list is ordered.
  `.nearestAway` breaks a tie toward the larger magnitude; `.stochastic` takes the lower neighbour
  for even entropy and the upper one for odd entropy, so the entropies `0` and `1` give both;
* beyond the last finite value the next value is taken to lie one gap further, at the next place,
  where the gap is the distance from the last finite value to the nearest finite value inward, of
  either sign, and zero when there is none (the IEEE 754 threshold, for a format whose last gap is
  its last ulp). `.native` overflow gives the infinity of the sign, or else a NaN of that sign (else
  the format's first NaN), once the direction rounds to that next value: `.up`, `.down` or `.away`
  toward it; the nearest directions past half the gap, and at half the gap `.nearestAway` and, when
  the next place is even, `.nearest`; `.stochastic` with one of its two choices within a whole gap,
  and from a whole gap on with both. `.saturate` gives the last finite value, and so does `.native`
  in a format with neither an infinity nor a NaN. A word whose value is not a real but no NaN
  either (a posit's NaR, a reserved word) is never an overflow result;
* a result of value zero is the zero of the exact value's sign. `.flushToZero` replaces a result
  below the smallest normal magnitude by that zero as well. `.flushTinyAfterRounding` has no
  rounding here: its tininess test needs a precision, which a list of values does not give, so
  contracts under it constrain only exact zero results in a table format.

A rounding takes time linear in the number of words, except at a tie of `.nearest`, which counts
the distinct values below it in time quadratic in their number (`place`).

`next` and `prev` step as IEEE 754-2019 §5.3.1 `nextUp` and `nextDown` do: to the first word of the
next larger (smaller) finite value, and to the infinity of that side past the last finite value. A
step up from a negative value to zero lands on the zero with a set sign bit when the format has one
(`nextUp` of the negative value of least magnitude is `-0`), a step down from a positive value
lands on the zero with a clear sign bit, and both zeros step to the values of least magnitude. A
signaling NaN steps to the quiet NaN of its payload and sign when the format has one; any other
word that is not finite stays where it is. Within no steps each zero is only itself. From one step
on the two zeros count as one word (`Arithmetic.Within`), so `k ≥ 1` steps from either reach both
zeros and the values up to `k` places below zero and up to `k` places above it. Any other two words
with one value are never steps apart. So a table of the words of a binary format, in code order,
has the steps of `Model.arithmetic`.
-/

@[expose] public section

namespace FloatLib.Numerics.Refine

/-- Whether an exact value is negative. -/
def Exact.negative : Exact → Bool
  | .rat q => decide (q < 0)
  | .sqrt _ => false

/-- A format given by its words: the value and the sign bit of each, in code order. The finite
values are rationals and one of them is zero; the table rounds by value (see the module docs). -/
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

/-- Every word with its value and sign bit, in code order, built in one pass: the searches below
scan it, so that each scan takes time linear in the number of words. -/
def indexed : List (T.Word × NumericalValue ℚ × Bool) := T.all.zip T.words

/-- The first word whose value and sign bit `keep` accepts. -/
def first? (keep : NumericalValue ℚ → Bool → Bool) : Option T.Word :=
  (T.indexed.find? fun p => keep p.2.1 p.2.2).map (·.1)

/-- The finite words with their values, in code order. -/
def finite : List (T.Word × ℚ) :=
  T.indexed.filterMap fun p => p.2.1.finite?.map (p.1, ·)

/-- The first word with value `v` and sign bit `sign`. -/
def find? (v : NumericalValue ℚ) (sign : Bool) : Option T.Word :=
  T.first? fun value s => value == v && s == sign

/-- The zero of a sign: the zero with that sign bit, else the other zero (`zero_mem` says there is
one; the first word is the unreachable last resort). -/
def zero (sign : Bool) : T.Word :=
  (T.find? (.finite 0) sign).getD <| (T.find? (.finite 0) !sign).getD ⟨0, T.nonempty⟩

/-- The infinity of a sign, if the format has one. -/
def infinity? (negative : Bool) : Option T.Word :=
  T.first? fun value _ => value == .infinity negative

/-- The NaN of the format that an overflow of sign `negative` gives when it has no infinity: the
first NaN word of that sign, else its first NaN word. Words whose value is not a real but no NaN
either (`.notAReal`, `.reserved`, `.undefined`) are never taken. -/
def nan? (negative : Bool) : Option T.Word :=
  let firstNaN (keep : Bool → Bool) : Option T.Word := T.first? fun value _ => match value with
    | .exceptional (.nan _ sign _) => keep sign
    | _ => false
  (firstNaN (· == negative)).orElse fun _ => firstNaN fun _ => true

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

/-- The place of the value `v` among the finite values of its sign, by increasing magnitude: `0`
for zero, and for a nonzero value the number of finite values of its sign with a magnitude at
most its own, each value counted once. A nonzero value and the next one of its sign, or the least
magnitude of each sign and zero, are at places one apart. `.nearest` breaks ties toward an even
place. Counting the distinct values with `List.eraseDups` takes time quadratic in their number; a
sort (`List.mergeSort`) would be faster as compiled code, but `decide +kernel` does not reduce it,
and the kernel evaluates `place` at every tie of a proof. -/
def place (v : ℚ) : ℕ :=
  ((T.finite.map (·.2)).filter fun u =>
    u != 0 && decide (0 < u) == decide (0 < v) && decide (|u| ≤ |v|)).eraseDups.length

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
      | .eq => T.place l.2 % 2 == 0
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

/-- Whether an exact value `e` beyond the last finite value `last`, above it when `above` and below
it otherwise, rounds to the next value, one `gap` past `last` at the next place: the overflow of
the rounding direction, with `b` the stochastic choice of the lower neighbour. At half the gap
`.nearest` overflows when the next place is even, as `last + gap` would then be the even
neighbour. -/
def overflows (p : QuantizationPolicy) (b above : Bool) (e : Exact) (last gap : ℚ) : Bool :=
  let against (d : ℚ) := compareExact e (if above then last + d else last - d)
  let outward : Ordering := if above then .gt else .lt
  match p.rounding with
  | .towardZero => false
  | .up => above
  | .down => !above
  | .away => true
  | .nearest =>
      against (gap / 2) == outward || (against (gap / 2) == .eq && T.place last % 2 == 1)
  | .nearestAway => against (gap / 2) != outward.swap
  | .stochastic => against gap != outward.swap || b != above

/-- `overflows` uses its stochastic choice only for stochastic rounding. -/
theorem overflows_entropy {p : QuantizationPolicy} (h : p.rounding ≠ .stochastic) (b above : Bool)
    (e : Exact) (last gap : ℚ) :
    T.overflows p b above e last gap = T.overflows p false above e last gap := by
  unfold overflows
  cases hr : p.rounding <;> simp_all

/-- The result beyond the last finite word `last`, with the stochastic choice `b`: the infinity of
the sign, else a NaN (`nan?`), or `last`. -/
def overflowResult (p : QuantizationPolicy) (b above : Bool) (e : Exact) (last : T.Word × ℚ)
    (gap : ℚ) : T.Word :=
  if p.overflow == .native && T.overflows p b above e last.2 gap then
    (T.infinity? !above).getD ((T.nan? !above).getD last.1)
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
  | some l, none => T.overflowResult p b true e l (T.lastGap true l.2)
  | none, some u => T.overflowResult p b false e u (T.lastGap false u.2)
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

/-- The word a step lands on at the finite word and value `p`: its word, or for the value zero the
zero with sign bit `negative` (the other zero when there is none). -/
def landing (negative : Bool) (p : T.Word × ℚ) : T.Word :=
  if p.2 = 0 then T.zero negative else p.1

/-- The quiet NaN of the payload and sign of a signaling NaN `w`, when the format has one; every
other word itself. -/
def quiet (w : T.Word) : T.Word :=
  match T.value w with
  | .exceptional (.nan payload negative true) =>
      (T.first? fun value _ => value == .exceptional (.nan payload negative false)).getD w
  | _ => w

/-- The next word up, as IEEE 754-2019 §5.3.1 `nextUp`: the word of the next larger finite value
(`-0` when that value is zero and the format has it), or the positive infinity. -/
def next (w : T.Word) : T.Word :=
  let up (v : ℚ) := (T.best false fun u => v < u).map (T.landing true)
  match T.value w with
  | .finite v => (up v).getD ((T.infinity? false).getD w)
  | .infinity true => ((T.best false fun _ => true).map (T.landing true)).getD w
  | _ => T.quiet w

/-- The next word down, as IEEE 754-2019 §5.3.1 `nextDown`: the word of the next smaller finite
value (`+0` when that value is zero), or the negative infinity. -/
def prev (w : T.Word) : T.Word :=
  let down (v : ℚ) := (T.best true fun u => u < v).map (T.landing false)
  match T.value w with
  | .finite v => (down v).getD ((T.infinity? true).getD w)
  | .infinity false => ((T.best true fun _ => true).map (T.landing false)).getD w
  | _ => T.quiet w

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
    ("NaN", (T.nan? false).isSome),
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
    unfold round roundChoice roundGradual overflowResult
    simp only [T.pickLower_entropy h, T.overflows_entropy h]
  round_isSome p e v := by
    simp only [round]
    split <;> rfl
  entropies _ := [0, 1]
  round_mem p e v := by
    unfold round
    rcases Nat.mod_two_eq_zero_or_one e with h | h <;> simp [h]
  next := T.next
  prev := T.prev
  probes := T.probes
  text := T.text

/-- A symmetric format: `+0` and `-0`, the positive finite values `positive` and their negatives,
the infinities when `infinities`, one NaN with a clear sign bit when `nan` (so without infinities an
overflow of either sign gives it), and subnormals below `minNormal`. -/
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
