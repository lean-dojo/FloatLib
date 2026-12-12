import Lean

open Lean

/-- Read one `module<TAB>path` per line and list the constants in each public `.olean`, including
generated names but omitting private names and internal details. -/
def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  for line in input.splitOn "\n" do
    if line.isEmpty then continue
    let [mod, path] := line.splitOn "\t" | throw <| IO.userError "expected module and path"
    let (data, _) ← readModuleData path
    for info in data.constants do
      unless info.name.isInternalDetail || isPrivateName info.name do
        IO.println s!"{mod}\t{info.name}"
