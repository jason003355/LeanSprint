import Lean

/- Parse a candidate once, identify broken theorem bodies and recheck the draft
   before making its declarations available to other unfinished files. -/
open Lean Elab

namespace Recover

structure Request where
  source : String
  moduleName : String
  output : String
  options : Array (String × String)
  deriving FromJson

def setFlag (opts : Options) (kv : String × String) : IO Options := do
  let key := kv.1.toName
  if let some decl := (← getOptionDecls).find? key then
    Language.Lean.setOption opts decl key kv.2
  else
    return opts.set key kv.2

partial def proof? (stx : Syntax) : Option Syntax.Range := do
  if stx.isOfKind `Lean.Parser.Command.«in» then return ← proof? stx[2]
  let decl := stx[1]
  guard ((stx.isOfKind `Lean.Parser.Command.declaration &&
    decl.isOfKind `Lean.Parser.Command.theorem) || stx.isOfKind `«lemma»)
  let value := decl[3]
  guard (value.isOfKind `Lean.Parser.Command.declValSimple && !stx.hasMissing)
  let r ← value[1].getRange? (canonicalOnly := true)
  let cmd ← stx.getRange? (canonicalOnly := true)
  guard (r.stop == cmd.stop)
  return r

def permitted (msg : Message) : Bool :=
  msg.severity == .information || (msg.severity == .warning && msg.kind == `hasSorry)

def run (q : Request) : IO Json := do
  let ctx := Parser.mkInputContext q.source "<stdin>"
  let (head, parser, log) ← Parser.parseHeader ctx
  let opts ← q.options.foldlM setFlag (Elab.async.set {} true)
  let opts := (opts.setBool `warningAsError false).setBool `warn.sorry true
  let (env, log) ← processHeader head opts log ctx (mainModule := q.moduleName.toName) (leakEnv := true)
  for msg in log.toList do
    unless msg.severity == .information do throw <| IO.userError (← msg.toString)
  let initial := Command.mkState env log (← Language.Lean.reparseOptions opts)
  let first ← IO.processCommandsIncrementally ctx parser initial none
  let mut invalid := #[]
  for msg in first.commandState.messages.toList do
    unless permitted msg do
      let pos := ctx.fileMap.ofPosition msg.pos
      invalid := invalid.push (pos.byteIdx, msg)
  let mut spans := #[]
  let mut offset : String.Pos.Raw := 0
  let mut out := ""
  if !invalid.isEmpty then
    for stx in first.commands do
      let some r := proof? stx | continue
      let bad := invalid.filter fun (p, _) => r.start.byteIdx ≤ p && p < r.stop.byteIdx
      if bad.isEmpty then continue
      invalid := invalid.filter fun (p, _) => p < r.start.byteIdx || r.stop.byteIdx ≤ p
      out := out ++ String.Pos.Raw.extract q.source offset r.start ++ "by sorry"
      offset := r.stop
      spans := spans.push (r.start.byteIdx, r.stop.byteIdx, (← bad[0]!.2.toString))
    if !invalid.isEmpty then throw <| IO.userError (← invalid[0]!.2.toString)
  let checked ← if spans.isEmpty then pure first else do
    let draft := out ++ String.Pos.Raw.extract q.source offset q.source.rawEndPos
    let input := Parser.mkInputContext draft "<stdin>"
    let (_, next, _) ← Parser.parseHeader input
    IO.processCommandsIncrementally input next initial (some first)
  let mut holes := #[]
  if checked.commands.size != first.commands.size then
    throw <| IO.userError "Changing proof bodies changed the command boundaries"
  for msg in checked.commandState.messages.toList do
    unless permitted msg do throw <| IO.userError (← msg.toString)
    if msg.kind == `hasSorry then holes := holes.push msg.pos.line
  if !spans.isEmpty && holes.isEmpty then
    throw <| IO.userError "The replacement did not produce an open declaration"
  let options := checked.commandState.scopes[0]!.opts
  writeModule (writeIR := !Compiler.compiler.postponeCompile.get options)
    checked.commandState.env q.output
  return Json.mkObj [("spans", toJson spans), ("holes", toJson holes)]

end Recover

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let data ← (← IO.getStdin).getLine
  let q ← IO.ofExcept <| (Json.parse data).bind (fromJson? (α := Recover.Request))
  let result ← Recover.run q
  IO.println ("RECOVER " ++ result.compress)
