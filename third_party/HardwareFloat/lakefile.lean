/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
import Lake
open Lake DSL

/-!
# FloatLib and lean-hardware-float

An optional package. `lake -d third_party/HardwareFloat build` checks it; nothing in FloatLib imports
it, and only this package fetches lean-hardware-float.
-/

/-- The linters of the library (`linterOptions` in the root `lakefile.lean`). -/
def linterOptions : Array LeanOption := #[
  ⟨`weak.linter.mathlibStandardSet, true⟩,
  ⟨`weak.linter.style.header.license,
    "Released under MIT license as described in the file LICENSE."⟩,
  ⟨`weak.linter.style.longFile, .ofNat 1500⟩,
  ⟨`weak.linter.missingDocs, true⟩,
  ⟨`weak.linter.unusedVariables.analyzeTactics, true⟩,
  ⟨`weak.linter.redundantVisibility, true⟩,
  ⟨`weak.linter.omit, true⟩,
  ⟨`weak.linter.extra, true⟩,
  ⟨`weak.linter.style.admit, true⟩,
  ⟨`weak.linter.docPrime, true⟩]

package floatlibHardware where
  packagesDir := "../../.lake/packages"
  buildDir :=
    (get_config? buildDir).map System.FilePath.mk |>.getD <|
      run_io do
        return (← IO.getEnv "FLOATLIB_BUILD_DIR")
          |>.map System.FilePath.mk
          |>.getD defaultBuildDir
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩] ++ linterOptions

require floatlib from "../.."

require hardwarefloat from git
  "https://github.com/kim-em/lean-hardware-float" @ "v4.37.0"

@[default_target]
lean_lib FloatLibHardware where
  roots := #[`FloatLibHardware]

/--
Compares the arithmetic of the two libraries on boundary and random operands. It is not a default
target because it compiles the executable implementations of lean-hardware-float.
-/
lean_exe hardwareFloatCheck where
  root := `HardwareFloatCheck
