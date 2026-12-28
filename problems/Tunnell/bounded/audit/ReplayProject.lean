import Lean.Replay
import Lean.Util.Path
import Lean.Util.FoldConsts

/- Standalone verification program. The only preloaded theorem library is
   the pinned Mathlib. Read each project's object in topological order,
   including the private proof bodies when there are multiple parts.
   Lean's built-in kernel replay skips unsafe and partial constants.
   We count those explicitly and reject new axiom declarations. If a theorem
   name is already present, Lean may merge the declaration. Check that proof
   body again under a fresh name in a temporary kernel environment. -/

open Lean

private def moduleBody (name : Name) : IO ModuleData := do
  let path ← findOLean name
  let server := OLeanLevel.server.adjustFileName path
  let priv := OLeanLevel.private.adjustFileName path
  let split ← server.pathExists
  if split != (← priv.pathExists) then
    throw <| IO.userError s!"Incomplete object parts for {name}"
  let files := if split then #[path, server, priv] else #[path]
  let data ← readModuleDataParts files
  let some first := data[0]? | throw <| IO.userError s!"Empty module {name}"
  if first.1.isModule != split || data.size != files.size then
    throw <| IO.userError s!"Unexpected object layout for {name}"
  let some last := data.back? | throw <| IO.userError s!"Empty module {name}"
  if last.1.isModule != split || last.1.constNames != last.1.constants.map (·.name) then
    throw <| IO.userError s!"Inconsistent kernel declaration table for {name}"
  return last.1

/-- Follow proof objects in the kernel environment, without consulting any
    precomputed axiom extensions from imported files. -/
private def auditTheorems (env : Kernel.Environment) (roots extra : Array Name) : IO Unit := do
  if roots.isEmpty then throw <| IO.userError "No theorem roots"
  let mut todo := roots ++ extra
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut count := 0
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  while let some name := todo.back? do
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    count := count + 1
    let some ci := env.find? name | throw <| IO.userError s!"Missing kernel dependency {name}"
    if let .axiomInfo _ := ci then
      unless allowed.contains name do
        throw <| IO.userError s!"Unapproved axiom dependency {name}"
      axioms := axioms.insert name
    for k in ci.getUsedConstantsAsSet do
      unless seen.contains k do todo := todo.push k
  for key in allowed do
    unless axioms.contains key do throw <| IO.userError s!"Unexpectedly absent axiom {key}"
  IO.println s!"PASS direct kernel dependency walk from {roots.size} theorem entries over {count} constants. Axioms [propext, Classical.choice, Quot.sound]."

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "Expected a local module list"
  initSearchPath (← findSysroot)
  let modules := (← IO.FS.lines file).filter (· != "")
  if modules.isEmpty then throw <| IO.userError "Empty list"
  let base ← importModules #[{module := `Mathlib}] {}
  let mut env := base.toKernelEnv
  let mut decls := 0
  let mut roots : Array Name := #[]
  let mut extra : Array Name := #[]
  let mut proofs := 0
  let mut skipped := 0
  let mut duplicates := 0
  let mut done := 0
  let mut seen : NameSet := {}
  for str in modules do
    let name := str.toName
    if seen.contains name then throw <| IO.userError s!"Duplicate module {name}"
    seen := seen.insert name
    let body ← moduleBody name
    let mut block : Std.HashMap Name ConstantInfo := {}
    let mut repeated : Array TheoremVal := #[]
    for ci in body.constants do
      if block.contains ci.name then
        throw <| IO.userError s!"Duplicate declaration {ci.name} within {name}"
      if let .thmInfo info := ci then
        if (env.find? ci.name).isSome then
          repeated := repeated.push info
          for k in ci.getUsedConstantsAsSet do extra := extra.push k
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"New axiom {ci.name} in {name}"
      if ci.isUnsafe || ci.isPartial then
        if ci.isTheorem then throw <| IO.userError s!"Skipped theorem {ci.name} in {name}"
        skipped := skipped + 1
      if ci.isTheorem then
        proofs := proofs + 1
        roots := roots.push ci.name
      block := block.insert ci.name ci
    try
      env ← env.replay block
    catch e =>
      throw <| IO.userError s!"Kernel replay failed in {name}: {e}"
    for original in repeated do
      let fresh := Name.num `_tunnellReplayCheck duplicates
      if (env.find? fresh).isSome then throw <| IO.userError s!"Replay check name collision {fresh}"
      let probe := { original with name := fresh, all := [fresh] }
      match env.addDeclCore 0 0 (.thmDecl probe) (cancelTk? := none) with
      | .ok _ => duplicates := duplicates + 1
      | .error ex =>
        let msg ← ex.toMessageData {} |>.toString
        throw <| IO.userError s!"Duplicate theorem body failed {original.name} in {name}: {msg}"
    for ci in body.constants do
      if ci.isTheorem then
        let some (.thmInfo checked) := env.find? ci.name
          | throw <| IO.userError s!"Missing theorem {ci.name} in {name}"
        if checked.type != ci.type || checked.levelParams != ci.levelParams then
          throw <| IO.userError s!"Different statement for {ci.name} in {name}"
    decls := decls + body.constants.size
    done := done + 1
    if done ≤ 3 || done % 100 == 0 || done == modules.size then
      IO.println s!"Replayed {done} of {modules.size} through {name}"
      (← IO.getStdout).flush
  auditTheorems env roots extra
  IO.println s!"Duplicate theorem bodies rechecked under temporary names {duplicates}."
  IO.println s!"PASS kernel replay on Mathlib. Modules {done}, declarations {decls}, theorem constants {proofs}, unsafe or partial skipped {skipped}, theorems skipped 0, new axioms 0."
