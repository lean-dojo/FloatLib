/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-!
# Axiom checks for FloatLib tests

The conformance tests and the library-wide audit use the same three permitted axioms.
-/

public meta section

namespace FloatLibTests.Support

/-- Check the transitive axiom dependencies of a declaration. -/
def checkAxioms (name : Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  for dependency in ← Lean.collectAxioms name do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains dependency do
      throwError "{name} depends on unexpected axiom {dependency}"

end FloatLibTests.Support
