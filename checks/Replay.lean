import Lean
import LeanChecker.Replay

open Lean

/- Run after a successful Lake build. Read the module names and theorem
names from the import/axiom checklist, and use Lean's kernel to replay
the package over its external imports. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← IO.FS.readFile (args.headD "checks/AllResults.lean")
  let lines := (src.splitOn "\n").map (fun s => s.trimAscii.toString)
  let modules := (lines.filter (·.startsWith "import ")).map
    (fun s => (s.drop 7).toString.toName)
  let names := (lines.filter (·.startsWith "#print axioms ")).map
    (fun s => (s.drop 14).toString.toName)
  if modules.isEmpty || names.isEmpty then throw (IO.userError "Empty checklist")
  let mut imports : Array Import := #[]
  let mut constants : Std.HashMap Name ConstantInfo := {}
  for mod in modules do
    let path ← findOLean mod
    let parts ← readModuleDataParts #[path]
    let some (info, _) := parts[0]? | throw (IO.userError s!"Cannot read {mod}")
    for imp in info.imports do
      if !modules.contains imp.module && !imports.any (·.module == imp.module) then
        imports := imports.push imp
    for ci in info.constants do
      constants := constants.insert ci.name ci
  for name in names do
    let some (.thmInfo _) := constants[name]? | throw (IO.userError s!"Missing theorem {name}")
  IO.println s!"Loaded {modules.length} project modules and located {names.length} theorems and lemmas."
  IO.println s!"Importing {imports.size} external modules. No project module is included in the base environment."
  let env ← importModules imports {}
  for name in names do
    if (env.toKernelEnv.find? name).isSome then
      throw (IO.userError s!"Theorem already present in imports: {name}")
  let checked ← env.replay' constants
  for name in names do
    let some (.thmInfo proof) := checked.toKernelEnv.find? name |
      throw (IO.userError s!"Not replayed: {name}")
    if proof.type != constants[name]!.type then
      throw (IO.userError s!"Type mismatch after replay: {name}")
  IO.println s!"Kernel replay succeeded for {modules.length} modules containing {names.length} listed theorems and lemmas."
