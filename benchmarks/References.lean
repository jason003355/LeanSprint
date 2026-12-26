import Lean

open Lean

/-- Read only the reference project's compiled theorem bodies. This is an
    evaluation step run after ranking, separate from the proof assistant. -/
def inspect (path : System.FilePath) : IO (Array (String × Array String)) := do
  let priv := OLeanLevel.private.adjustFileName path
  let mut files := #[path]
  if ← priv.pathExists then
    files := files ++ #[OLeanLevel.server.adjustFileName path, priv]
  let parts ← readModuleDataParts files
  let some (mod, _) := parts.back? | throw <| IO.userError "Missing module"
  let mut refs := #[]
  for ci in mod.constants do
    let .thmInfo thm := ci | continue
    let n := privateToUserName thm.name
    if n.isInternal then continue
    let names := thm.value.getUsedConstants.map privateToUserName
    refs := refs.push (n.toString, names.filterMap fun d =>
      if d.isInternal then none else some d.toString)
  Runtime.forget parts
  return refs

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let path := line.trimAscii.toString
    stdout.putStrLn (toJson (← inspect path)).compress
