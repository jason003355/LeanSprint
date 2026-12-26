import Lean

open Lean Elab

/- One process per stable import header. The Python driver restarts it whenever
   the header or a local dependency changes. No server, ports or cache files. -/

private def respond (marker : String) (messages : MessageLog) : IO Unit := do
  let mut failed := false
  let mut lines := #[]
  for m in messages.toList do
    if m.severity != .information then failed := true
    lines := lines.push (← m.toString)
  let out ← IO.getStdout
  out.putStrLn (marker ++ (toJson (failed, String.intercalate "\n" lines.toList)).compress)
  out.flush

private def readSource : IO (Option String) := do
  let raw ← (← IO.getStdin).getLine
  if raw.isEmpty then return none
  match Json.parse raw >>= (fromJson? (α := String)) with
  | .ok body => return some body
  | .error reason => throw (IO.userError reason)

unsafe def main (args : List String) : IO Unit := do
  let [marker] := args | throw (IO.userError "Use lean_batch.py loop")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let some body ← readSource | return
  let input := Parser.mkInputContext body "<stdin>"
  let (head, state, messages) ← Parser.parseHeader input
  let opts := (Elab.async.set {} true).setBool `warningAsError true
  let (env, log) ← processHeader head opts messages input (mainModule := `LeanSprintBatch)
  if log.hasErrors then
    respond marker log
    return
  let init := Command.mkState env log opts
  let mut prev := none
  let mut source := body
  repeat
    let ctx := Parser.mkInputContext source "<stdin>"
    let result ← IO.processCommandsIncrementally ctx state init prev
    respond marker result.commandState.messages
    prev := some result
    let some s ← readSource | break
    source := s
