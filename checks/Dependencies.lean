import Lean
open Lean

/- This check uses Lean's own dependency traversal with a shared visited
set. It checks the union for every group of declarations with a common
recorded dependency list, and checks each entry is a theorem. The
individual reports are printed in the project sources and AllResults. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let manifest ← IO.ofExcept <| Json.parse (← IO.FS.readFile (args.headD "audit.json"))
  let entries ← IO.ofExcept <| (manifest.getObjVal? "declarations").bind Json.getArr?
  let mut imports : Array Import := #[]
  let mut groups : Std.HashMap (List String) (Array Name) := {}
  let mut seen : NameSet := {}
  let permitted := ["Classical.choice", "Quot.sound", "propext"]
  for entry in entries do
    let file : String ← IO.ofExcept <| entry.getObjValAs? String "file"
    let name := (← IO.ofExcept <| entry.getObjValAs? String "name").toName
    if seen.contains name then throw (IO.userError s!"Duplicate {name}")
    seen := seen.insert name
    let axioms ← IO.ofExcept <| entry.getObjValAs? (List String) "axioms"
    if !axioms.all (permitted.contains ·) then throw (IO.userError "Unapproved dependency")
    let moduleName := (file.dropEnd 5).toString.toName
    if !imports.any (·.module == moduleName) then
      imports := imports.push { module := moduleName }
    let key := axioms.mergeSort
    groups := groups.insert key ((groups.getD key #[]).push name)
  if entries.isEmpty then throw (IO.userError "Empty list")
  let env ← importModules imports {}
  for (key, names) in groups.toList do
    for name in names do
      let some (.thmInfo _) := env.toKernelEnv.find? name |
        throw (IO.userError s!"Missing theorem {name}")
    let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
    let actual := (s.axioms.toList.map Name.toString).mergeSort
    if actual != key then throw (IO.userError s!"Expected {key}, found {actual}")
    IO.println s!"{names.size} declarations · combined dependencies {actual}"
  IO.println s!"Lean verified the dependency groups for all {entries.size} declarations in {imports.size} modules."
