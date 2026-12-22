/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Tactic.FloatInfo.Command

public import FloatLib.Tactic.FloatInfo.Render

/-!
# Format inspection

`#float_info` reports a numerical type's format, backends, and theorems. `#float_info!` lists every
theorem name with its scope, and `#float_help` lists the command options.

The work is split four ways. `FloatInfo.Profile` defines the report data and checks theorem
references, `FloatInfo.Inspection` discovers capabilities and backend metadata, `FloatInfo.Render`
formats the report, and `FloatInfo.Command` defines the syntax. Format families register renderers
in their own modules under `FloatInfo`.
-/

@[expose] public section

namespace FloatLib.Floats.ExecFloat.Inspection

/--
Attach conversion capabilities discovered for a value type, validate the declarations relevant
to the report mode, and render the profile. Format modules supply representation and semantics.

The report names the inspected type as the command wrote it, which `subjectText` reads from the
reference syntax that `FloatInfo.Command.withElaboratedType` sets for every renderer.
-/
meta def renderProfile
    (profile : FormatProfile) (valueType : Lean.Expr)
    (operations : CoreOperationCoverage) : Lean.Meta.MetaM Lean.MessageData := do
  let profile ← withConversions profile valueType
  profile.validateDeclarations
  FloatLib.Floats.ExecFloat.renderFormatInfo (← subjectText) profile operations

/-- Render a profile using the universal operations actually installed for an `ExecFloat` family. -/
meta def renderExecProfile
    (profile : FormatProfile) (valueType family : Lean.Expr) :
    Lean.Meta.MetaM Lean.MessageData := do
  renderProfile profile valueType (← coreOperations family)

end FloatLib.Floats.ExecFloat.Inspection
