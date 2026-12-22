/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
import FloatLib
import FloatLib.Tactic.ComplexRule
import FloatLib.Tactic.IeeeConfiguredFunctions
import FloatLib.Tactic.KernelTables
import FloatLib.Tactic.NativeRule
import FloatLib.Tactic.PackedRow
import FloatLib.Tactic.PackedValues
import FloatLib.Tactic.Roundoff.Check
import FloatLib.Tactic.Roundoff.Stochastic

/-!
# The words of FloatLib's commands stay free for names

A string in a `syntax` declaration becomes a keyword of every file that imports it, unless it is
written `&"word"`. This file has no `module` line, so it sees the keywords of every module below
its imports, the private imports included, and a `module` file sees a part of them. The imports
are `FloatLib` and the modules outside it that declare commands.

Each word inside a command is used here as the name of a definition, as a term and as a binder,
and the commands are run where these names are in scope. The last check reads the keyword table:
apart from `roundoff`, `selection` and `stdfix`, which begin a command, FloatLib adds no keyword
that is a plain word.
-/

namespace FloatLibTests.Plain.Words

/-! ## Names -/

#guard and true false = false

def and : ℕ := 1
def as : ℕ := 2
def cost : ℕ := 3
def errors : ℕ := 4
def inlining : ℕ := 5
def into : ℕ := 6
def of : ℕ := 7
def on : ℕ := 8
def spec : ℕ := 9
def stochastic : ℕ := 10
def via : ℕ := 11
def without : ℕ := 12

#guard and + as + cost + errors + inlining + into + of + on + spec + stochastic + via +
  without = 78

example (and : ℕ) : and + 0 = and := rfl
example (as : ℕ) : as + 0 = as := rfl
example (cost : ℕ) : cost + 0 = cost := rfl
example (errors : ℕ) : errors + 0 = errors := rfl
example (inlining : ℕ) : inlining + 0 = inlining := rfl
example (into : ℕ) : into + 0 = into := rfl
example (of : ℕ) : of + 0 = of := rfl
example (on : ℕ) : on + 0 = on := rfl
example (spec : ℕ) : spec + 0 = spec := rfl
example (stochastic : ℕ) : stochastic + 0 = stochastic := rfl
example (via : ℕ) : via + 0 = via := rfl
example (without : ℕ) : without + 0 = without := rfl

/-! ## The commands beside these names -/

#guard_msgs (drop info) in
#float_info [errors] FloatLib.Floats.Binary32

#guard_msgs (drop info) in
#float_info! [errors] FloatLib.Floats.Binary32

/-- One more than `inlining`. -/
def next (x : ℕ) : ℕ := x + inlining

/-- Two more than `inlining`, in two steps. -/
def twice (x : ℕ) : ℕ := next (next x)

kernel_shape twice inlining [next]

example : @twice = @twice.kernel := twice.kernel_eq

/-! ## The keyword table -/

open Lean Parser

/-- Whether a keyword is made of letters and digits only, as a name in a user's file can be. -/
def isPlainWord (token : String) : Bool :=
  token.front.isAlpha && token.all Char.isAlphanum

/-- The plain words that begin a command of FloatLib. -/
def commandWords : List String := ["roundoff", "selection", "stdfix"]

run_cmd do
  let env ← getEnv
  let mut others : Std.HashSet String := .ofArray (← builtinTokenTable.get).values
  let mut added : Array (String × Name) := #[]
  for i in [0:env.header.moduleNames.size] do
    let name := env.header.moduleNames[i]!
    for entry in parserExtension.ext.getModuleEntries env i do
      let .global (.token token) := entry | continue
      if name.getRoot == `FloatLib then added := added.push (token, name)
      else others := others.insert token
  let plain := added.filter fun (token, _) => isPlainWord token && !others.contains token
  for word in commandWords do
    unless plain.any (·.1 == word) do throwError "`{word}` is not a keyword of FloatLib"
  for (token, name) in plain do
    unless commandWords.contains token do
      throwError "`{name}` makes the plain word `{token}` a keyword: write `&\"{token}\"`, or, \
        after a term, a word that Lean reserves"

end FloatLibTests.Plain.Words
