import Lean.Replay

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let f :: _ := args | throw <| IO.userError "Give a trusted .olean"
  let path : System.FilePath := f
  let priv := OLeanLevel.private.adjustFileName path
  let mut files := #[path]
  if ← priv.pathExists then
    files := files ++ #[OLeanLevel.server.adjustFileName path, priv]
  let parts ← readModuleDataParts files
  let some (mod, _) := parts.back? | throw <| IO.userError "empty .olean"
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for ci in mod.constants do
    if ci.isUnsafe || ci.isPartial then continue
    decls := decls.insert ci.name ci
  let start ← IO.monoMsNow
  let base ← importModules mod.imports {} (leakEnv := true) (loadExts := false)
  let env := base.toKernelEnv
  for (n, _) in decls do
    if (env.find? n).isSome then throw <| IO.userError s!"Duplicate {n}"
  let out ← IO.getStdout
  out.putStrLn s!"ready {decls.size} {(← IO.monoMsNow) - start}"
  out.flush
  repeat
    let input ← (← IO.getStdin).getLine
    if input.isEmpty then break
    let some rounds := input.trimAscii.toString.toNat? | break
    let t ← IO.monoNanosNow
    for _ in [0:rounds] do
      let _ ← env.replay decls
    out.putStrLn s!"checked {(← IO.monoNanosNow) - t}"
    out.flush
  Runtime.forget parts
