import Lean

open Lean Elab

/-- The broker assigns bounded slots. A branch can extend any retained snapshot. -/
structure Request where
  slot : Nat
  parent : Nat
  text : String
  deriving FromJson

structure Result where
  slot : Nat
  ok : Bool
  output : String
  millis : Nat
  errors : Nat
  warnings : Nat
  deriving ToJson

def respond (marker : String) (value : Json) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn (marker ++ value.compress)
  out.flush

def messages (log : MessageLog) : IO (Bool × String) := do
  let mut ok := true
  let mut lines := #[]
  for msg in log.toList do
    if msg.severity != .information then ok := false
    lines := lines.push (← msg.toString)
  return (ok, String.intercalate "\n" lines.toList)

def handle (r : Request) (header : String) (init : Command.State)
    (old : Option IncrementalState) : IO (Result × Option IncrementalState) := do
  let start ← IO.monoMsNow
  let ctx := Parser.mkInputContext r.text "<stdin>"
  let (h, parser, log) ← Parser.parseHeader ctx
  if log.hasErrors || h.raw.reprint.getD "" != header then
    return (⟨r.slot, false, "Import header changed. Start a new worker.", 0, 1, 0⟩, none)
  let state ← IO.processCommandsIncrementally ctx parser init old
  let log := state.commandState.messages
  let (ok, out) ← messages log
  let errors := log.toList.countP (·.severity == .error)
  let warnings := log.toList.countP (·.severity == .warning)
  return (⟨r.slot, ok, out, (← IO.monoMsNow) - start, errors, warnings⟩, some state)

/-- Metadata and the environment use separate regions. Each image is private
    to one exact worker build. Validate it before using the environment. -/
structure ImportImage where
  env : Environment
  init : Array Nat
  snapshot? : Option IncrementalState

structure InputFile where
  path : System.FilePath
  bytes : USize
  modified : UInt64

structure ImportIndex where
  header : String
  roots : Array (Name × System.FilePath)
  paths : Array System.FilePath
  parts : Nat
  dirs : Array (String × Array (String × UInt64 × UInt64))

@[extern "lf_file_stamp"]
opaque fileStamp (path : @& String) (size : USize) : IO UInt64

abbrev Entries := Array (String × UInt64 × UInt64)

@[extern "lf_directory_ok"]
opaque directoryOK (pattern : @& String) (entries : @& Entries) : IO Bool

def byDirectory (files : Array InputFile) : Array (String × Entries) := Id.run do
  let mut dirs : Std.HashMap String Entries := {}
  for f in files do
    let key := (f.path.parent.getD "." / "*").toString
    let item := (f.path.fileName.getD "", f.bytes.toUInt64, f.modified)
    dirs := dirs.insert key ((dirs.getD key #[]).push item)
  return dirs.toArray.map fun (k, es) => (k, es.qsort (fun a b => a.1 < b.1))

def current (dirs : Array (String × Entries)) : IO Bool := do
  let mut tasks := #[]
  for i in 0...8 do
    tasks := tasks.push (← IO.asTask (prio := .dedicated) (do
      let mut j := i
      while j < dirs.size do
        let (pattern, es) := dirs[j]!
        unless ← directoryOK pattern es do return false
        j := j + 8
      return true))
  let mut valid := true
  for task in tasks do
    let ok ← IO.ofExcept task.get
    valid := valid && ok
  return valid

@[extern "lf_linked"]
opaque linked (s : @& String) : Bool

-- The source parser and environment at every command remain available.
-- Goal info for an already closed declaration can be reconstructed locally.
def compactState (st : Command.State) : Command.State :=
  { st with messages := {}, infoState.trees := {}, traceState := {}, snapshotTasks := #[],
            codeQualityEntryTasks := #[] }

open Language Language.Lean in
partial def compactChain (node : CommandParsedSnapshot) : IO CommandParsedSnapshot := do
  let next ← node.nextCmdSnap?.mapM fun n => do
    let tail ← compactChain n.get
    return SnapshotTask.finished none tail
  let short := { node with nextCmdSnap? := none }
  let log := (toSnapshotTree short).getAll.map (·.diagnostics.msgLog) |>.foldl (· ++ ·) {}
  let command := compactState node.elabSnap.resultSnap.get.cmdState
  let result : CommandResultSnapshot := { diagnostics := .empty, cmdState := command }
  return {
    diagnostics := ← Snapshot.Diagnostics.ofMessageLog log
    stx := node.stx
    parserState := node.parserState
    elabSnap := {
      diagnostics := .empty
      elabSnap := default
      resultSnap := .finished node.stx result
      infoTreeSnap := .finished none { diagnostics := .empty }
      reportSnap := default
    }
    nextCmdSnap? := next
  }

partial def finishSnapshot (node : Language.SnapshotTree) : BaseIO Unit := do
  for child in node.children do
    if let some t := child.cancelTk? then t.set
    finishSnapshot child.get

def compactSnapshot (s : IncrementalState) : IO IncrementalState := do
  finishSnapshot (Language.toSnapshotTree s.initialSnap)
  return { s with commandState := compactState s.commandState, initialSnap := ← compactChain s.initialSnap }

unsafe def prepareImports (cutoff : UInt64) (dir : System.FilePath) (env : Environment) (header : String) (snap : Option IncrementalState) : IO Unit := do
  let mut roots := #[]
  let mut known : NameSet := {}
  for mod in env.header.modules do
    let n := mod.module.getRoot
    unless known.contains n do
      roots := roots.push (n, ← findOLean n)
      known := known.insert n
  let mut files := #[]
  for r in env.header.regions do
    let time ← fileStamp r.filePath.toString r.size
    if time == 0 || time >= cutoff then throw (IO.userError s!"Missing or unstable dependency {r.filePath}")
    files := files.push (InputFile.mk r.filePath r.size time)
  -- Preserve the initializers of *all* linked modules (including native
  -- tactics) as well as modules with interpreted [init] entries. Only the
  -- pinned registry can supply native symbols. Keep dependency order.
  let regular := getRegularInitAttrModIdxs env
  let mut inits := #[]
  for i in 0...env.header.modules.size do
    let mod := env.header.modules[i]!.module
    let pkg := env.getModulePackageByIdx? i
    if regular.contains i || #[IRPhases.all, .runtime, .comptime].any (fun phase =>
        linked (mkModuleInitializationFunctionName mod pkg phase)) then
      inits := inits.push i
  -- With a body checkpoint, keep the original dependency regions as
  -- references. The self-contained import image prioritizes load latency.
  let mut prev := none
  let mut parts := 0
  let mut paths := #[]
  if snap.isNone then
    -- Save the original module roots in bounded parts. Chaining one Lean
    -- compactor preserves object sharing across parts and the final Environment.
    -- Windows Lean 4.36 cannot stat a single region above 2 GiB.
    let mut chunks : Array (Array CompactedRegion) := #[]
    let mut chunk := #[]
    let mut bytes := 0
    for r in env.header.regions do
      if !chunk.isEmpty && bytes + r.size.toNat > 1024 * 1024 * 1024 then
        chunks := chunks.push chunk
        bytes := 0
        chunk := #[]
      bytes := bytes + r.size.toNat
      chunk := chunk.push r
    if !chunk.isEmpty then chunks := chunks.push chunk
    for part in chunks, i in 0...* do
      prev := some (← CompactedRegion.save (dir / s!"modules-{i}") (.num `_leansprintModules i)
        part #[] prev (allowClosures := true))
    parts := chunks.size
  else
    paths := files.map (·.path)
  let deps := if snap.isSome then env.header.regions else #[]
  let image := ImportImage.mk env inits snap
  let data ← CompactedRegion.save (dir / "imports") `_leansprintData image deps prev
    (allowClosures := true)
  Runtime.forget data
  let dirs := byDirectory files
  unless ← current dirs do throw (IO.userError "Dependencies changed during preparation")
  let index ← CompactedRegion.save (dir / "index") `_leansprintIndex
    (ImportIndex.mk header roots paths parts dirs) #[] none
  Runtime.forget index

unsafe def restoreImports (dir : System.FilePath) (header : String) (opts : Options) :
    IO (Option ImportImage) := do
  let (idx, _) ← CompactedRegion.read (α := ImportIndex) (dir / "index") #[]
  if idx.header != header then return none
  for (n, path) in idx.roots do
    if (← findOLean n) != path then return none
  if idx.parts == 0 && !(← current idx.dirs) then return none
  let mut deps := #[]
  for i in 0...idx.parts do
    let (_, r) ← CompactedRegion.read (α := Array CompactedRegion) (dir / s!"modules-{i}") deps
    deps := deps.push r
  let mut chain := #[]
  for file in idx.paths do
    if file.extension != some "private" && file.extension != some "server" &&
        !(file.extension == some "ir" && chain.back?.any (fun (x : CompactedRegion) =>
          x.filePath == file.addExtension "sig")) then chain := #[]
    let (_, r) ← CompactedRegion.read (α := ModuleData) file chain
    deps := deps.push r
    chain := chain.push r
  let (image, _) ← CompactedRegion.read (α := ImportImage) (dir / "imports") deps
  unless ← current idx.dirs do return none
  -- Mapped regions remain alive for the lifetime of this process.
  withImporting do runInitAttrsForModules image.env image.init opts
  return some image

@[extern "lf_before_import"]
opaque beforeImport : IO UInt64

structure Probe where
  slot : Nat
  line : Nat
  column : Nat
  tactics : Array String
  deriving FromJson

structure Trial where
  status : String
  detail : String
  millis : Nat := 0
  deriving ToJson

def trialCore (g : MVarId) (code : String) (explain : Bool) : MetaM Trial := do
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic code "<trial>"
    | return ⟨"error", "Expected one complete tactic", 0⟩
  try
    let (remaining, _) ← Elab.runTactic g stx
    let msgs ← Core.getMessageLog
    if !explain && (!remaining.isEmpty || msgs.toList.any (·.severity != .information)) then
      return ⟨"open", "", 0⟩
    let (clean, log) ← if explain then messages msgs else pure (true, "")
    unless clean do return ⟨"error", log, 0⟩
    unless remaining.isEmpty do
      let goals ← remaining.mapM fun m => do pure (toString (← Meta.ppGoal m))
      return ⟨"open", String.intercalate "\n\n" goals, 0⟩
    let proof ← instantiateMVars (mkMVar g)
    if proof.hasSorry || proof.hasExprMVar then
      return ⟨"error", "Incomplete proof term", 0⟩
    -- Lean makes the recursive declaration available as an auxiliary local
    -- before checking termination. It is not a hypothesis for a closing trial.
    for d in ← getLCtx do
      if d.isAuxDecl && proof.containsFVar d.fvarId then
        return ⟨"error", "Trial refers to a recursive declaration", 0⟩
    Meta.check proof
    unless ← Meta.isDefEq (← Meta.inferType proof) (← g.getType) do
      return ⟨"error", "Type mismatch", 0⟩
    return ⟨"solved", log, 0⟩
  catch e =>
    return ⟨"error", ← if explain then e.toMessageData.toString else pure "", 0⟩

def trial (g : MVarId) (code : String) (explain := true) : MetaM Trial :=
  tryCatchRuntimeEx (Core.withCurrHeartbeats <| trialCore g code explain) fun _ =>
    pure ⟨"error", "Trial exceeded a Lean resource limit", 0⟩

def runTrials (g : MVarId) (codes : Array String) : MetaM (String × Array Trial) :=
  g.withContext do
    let goal := toString (← Meta.ppGoal g)
    let saved ← Meta.saveState
    let mut results := #[]
    for code in codes do
      let start ← IO.monoMsNow
      let r ← trial g code
      -- Lean restores assignments, diagnostics and the environment, and handles
      -- cache validity itself. No cache crosses a goal or snapshot boundary.
      saved.restore
      results := results.push { r with millis := (← IO.monoMsNow) - start }
    return (goal, results)

/-- A final InfoTree may see its own declaration, including a draft proof.
    Pair every tactic with the environment *before* its enclosing command. -/
partial def commandTrees (before : Environment) (snap : Language.Lean.CommandParsedSnapshot)
    (acc : Array (Environment × InfoTree) := #[]) (skip := 0) : Array (Environment × InfoTree) :=
  let acc := if skip > 0 then acc else match snap.elabSnap.infoTreeSnap.get.infoTree? with
    | some tree => acc.push (before, tree)
    | none => acc
  match snap.nextCmdSnap? with
  | some next => commandTrees snap.elabSnap.resultSnap.get.cmdState.env next.task.get acc (skip-1)
  | none => acc

partial def recoverTree (ctx : Parser.InputContext) (parser : Parser.ModuleParserState)
    (before : Command.State) (node : Language.Lean.CommandParsedSnapshot)
    (pos : String.Pos.Raw) : IO (Option (Environment × InfoTree)) := do
  if pos < node.parserState.pos then
    if node.elabSnap.infoTreeSnap.get.infoTree?.isSome then return none
    let src := String.Pos.Raw.extract ctx.fileMap.source 0 node.parserState.pos
    let localCtx := Parser.mkInputContext src ctx.fileName
    let checked ← IO.processCommandsIncrementally localCtx parser before none
    let first := checked.initialSnap
    if !(first.stx.eqWithInfo node.stx) then return none
    return first.elabSnap.infoTreeSnap.get.infoTree?.map (before.env, ·)
  let some next := node.nextCmdSnap? | return none
  recoverTree ctx node.parserState node.elabSnap.resultSnap.get.cmdState next.get pos

def probe (init : Command.State) (state : IncrementalState) (q : Probe) : IO Json := do
  let map := state.inputCtx.fileMap
  let pos := map.ofPosition ⟨q.line, q.column - 1⟩
  let mut hits := []
  for (before, tree) in commandTrees init.env state.initialSnap do
    for h in tree.goalsAt? map pos do
      if !h.useAfter && h.tacticInfo.stx.getPos? == some pos then hits := (before, h) :: hits
  if hits.isEmpty then
    let (_, parser, _) ← Parser.parseHeader state.inputCtx
    if let some (before, tree) ← recoverTree state.inputCtx parser init state.initialSnap pos then
      for h in tree.goalsAt? map pos do
        if !h.useAfter && h.tacticInfo.stx.getPos? == some pos then hits := (before, h) :: hits
  let [(before, h)] := hits | throw <| IO.userError "Expected one tactic starting at this position"
  let g :: rest := h.tacticInfo.goalsBefore | throw <| IO.userError "No goal here"
  let info := h.ctxInfo
  let act := (runTrials g q.tactics).run {} { mctx := h.tacticInfo.mctxBefore }
  let (((goal, results), _), _) ← (withOptions (fun _ => info.options) act).toIO
    { currNamespace := info.currNamespace, openDecls := info.openDecls
      fileName := "<trial>", fileMap := default }
    { env := before, ngen := info.ngen }
  return Json.mkObj [("goal", toJson goal), ("other_goals", toJson rest.length),
                     ("trials", toJson results)]

/-- All positions are taken from the elaborated tactic syntax of one snapshot.
    Never scan source text for placeholders inside strings or comments. -/
structure Hint where
  line : Nat
  column : Nat
  tactics : Array String
  deriving FromJson

structure SolveRequest where
  slot : Nat
  cached : Array (Nat × Nat)
  transferred : Array (Nat × Nat) := #[]
  firstLine : Nat
  lastLine : Nat
  tactics : Array String
  hints : Array Hint
  limit : Nat
  lanes : Nat
  budget : Nat
  guided : Bool
  split : Bool
  fix : Bool
  outline : Bool := false
  deriving FromJson

inductive GoalSource where
  | tactic (mctx : MetavarContext) (goal : MVarId)
  | term (lctx : LocalContext) (expected : Expr)

structure Site where
  line : Nat
  column : Nat
  width : Nat
  ctx : ContextInfo
  origin : GoalSource

structure Refinement where
  tactic : String
  goals : Array String
  deriving ToJson

structure Attempt where
  line : Nat
  column : Nat
  width : Nat
  selected : Option String
  attempts : Nat
  goal : String
  millis : Nat
  relevant : Array String := #[]
  refinement : Option Refinement := none
  term : Bool := false
  facts : Array (String × String) := #[]
  deriving ToJson

def candidate? (info : Info) (fix : Bool) : Option (Syntax × Bool × GoalSource) := do
  match info with
  | .ofTermInfo t =>
    guard (t.stx.isOfKind `Lean.Parser.Term.sorry)
    return (t.stx, true, .term t.lctx (← t.expectedType?))
  | .ofTacticInfo ti =>
    let hole := ti.stx.getKind == `Lean.Parser.Tactic.tacticSorry ||
      ti.stx.getKind == `Lean.Parser.Tactic.tacticAdmit
    guard (hole || (fix && ti.stx[0].isAtom && [
      "exact", "apply", "assumption", "trivial", "rfl", "rw", "simp", "simpa", "simp_all",
      "contradiction", "decide", "grind", "omega", "ring", "linarith", "nlinarith",
      "positivity", "norm_num", "aesop", "fail"].contains ti.stx[0].getAtomVal))
    return (ti.stx, hole, .tactic ti.mctxBefore (← ti.goalsBefore.head?))
  | _ => none

def collectSites (init : Environment) (state : IncrementalState) (q : SolveRequest) (skip := 0) :
    Array Site := Id.run do
  let map := state.inputCtx.fileMap
  let mut sites := #[]
  let errors := if q.fix then
      (state.commandState.messages.toList.filter (·.severity == .error)).map (·.pos)
    else []
  for (before, tree) in commandTrees init state.initialSnap (skip := skip) do
    sites := tree.foldInfo (init := sites) fun ctx info acc => Id.run do
      let some (stx, hole, origin) := candidate? info q.fix | return acc
      let some r := stx.getRange? (canonicalOnly := true) | return acc
      let pos := map.toPosition r.start
      unless q.firstLine ≤ pos.line && pos.line ≤ q.lastLine do return acc
      if q.transferred.contains (pos.line, pos.column + 1) then return acc
      let stop := map.toPosition r.stop
      if pos.line != stop.line || stop.column ≤ pos.column then return acc
      if !hole && !(errors.any fun p =>
          p.line == pos.line && pos.column ≤ p.column && p.column < stop.column) then return acc
      return acc.push (Site.mk pos.line (pos.column + 1) (stop.column - pos.column)
        { ctx with env := before } origin)
  return sites.qsort fun a b => a.line < b.line || (a.line == b.line && a.column < b.column)

/-- Use definitions visible at this goal. Restrict suggestions to simple names
    from this file or project, and keep the search independent of later commands. -/
def localSimp (g : MVarId) : MetaM (Array String) := do
  let env ← getEnv
  let ns ← getCurrNamespace
  let mut names := #[]
  for n in (← instantiateMVars (← g.getType)).getUsedConstants do
    if names.size == 3 then break
    if n.isInternal || (env.getModuleIdxFor? n).isSome && n.getRoot != ns.getRoot then continue
    let some ci := env.find? n | continue
    unless ci.isDefinition do continue
    let s := n.toString
    unless s.toList.all (fun c => c.isAlphanum || c == '_' || c == '.' || c == '\'') do continue
    names := names.push s
  let mut codes := #[]
  for s in names do codes := codes.push ("simp [" ++ s ++ ", *]")
  if names.size > 1 then
    codes := codes.push ("simp [" ++ String.intercalate ", " names.toList ++ ", *]")
  return codes

/-- Limit suggestion search to local declarations and the libraries that
    define the project's symbols, using only the pre-command environment. -/
def rankFacts (env : Environment) (root : Name) (symbols : Array Name)
    (score : ConstantInfo → Nat) : Array Name := Id.run do
  let mut hits : Array (Nat × Name) := #[]
  for (n, ci) in env.constants.map₂.toList do
    let weight := score ci
    if weight > 0 then hits := hits.push (2 * weight + 1, n)
  if !root.isAnonymous && ![`Lean, `Init, `Std, `Mathlib].contains root then
    let mut libraries : NameSet := ({} : NameSet).insert root
    for sym in symbols do
      if let some idx := env.getModuleIdxFor? sym then
        if let some imp := env.header.modules[idx.toNat]? then
          let lib := imp.module.getRoot
          unless [`Lean, `Init, `Std, `Mathlib].contains lib do
            libraries := libraries.insert lib
    for imp in env.header.modules, md in env.header.moduleData do
      if !libraries.contains imp.module.getRoot then continue
      for ci in md.constants do
        let weight := score ci
        if weight > 0 && env.contains ci.name then hits := hits.push (2 * weight, ci.name)
  let top := hits.qsort fun a b => a.1 > b.1 || (a.1 == b.1 && Name.quickLt a.2 b.2)
  return (top.take 20).map Prod.snd

/-- Rank declarations by the project symbols shared with this goal.
    For contradictions, also use the types of the local hypotheses. -/
def premises (g : MVarId) : MetaM (Array Name) := do
  let target := (← instantiateMVars (← g.getType)).getForallBody
  let env ← getEnv
  let root := (← getCurrNamespace).getRoot
  let mut symbols := target.getUsedConstants
  if target.isFalse then
    for d in ← getLCtx do
      if !d.isImplementationDetail && (← Meta.isProp d.type) then
        symbols := symbols ++ d.type.getUsedConstants
  symbols := symbols.filter fun n =>
    (!root.isAnonymous && n.getRoot == root) || (env.getModuleIdxFor? n).isNone
  if symbols.isEmpty then return #[]
  let head := target.getAppFn.constName?
  let score (ci : ConstantInfo) : Nat := Id.run do
    let name := privateToUserName ci.name
    if name.isInternal || !(ci.isTheorem || (ci.isAxiom && env.isImportedConst ci.name) ||
        (env.getProjectionFnInfo? ci.name).isSome) then return 0
    let body := ci.type.getForallBody
    let names := body.getUsedConstants
    let shared := (symbols.filter (fun n => names.contains n)).size
    if shared == 0 then return 0
    let same := body.getAppFn.constName? == head || (target.isFalse && body.isAppOf ``Not)
    let direct := body.getAppArgs.filter fun e =>
      e.getAppFn.constName?.any fun n => symbols.contains n
    let localMatch := (names.filter fun n => n.getRoot == root && !symbols.contains n).size
    return shared * 3 + direct.size * 5 + (if same then 3 else 0) - min localMatch 4
  return rankFacts env root symbols score

def bridgeNames (goal : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let ns ← getCurrNamespace
  let root := ns.getRoot
  let keep := fun n : Name => !n.isInternal && !n.isAnonymous &&
    ((!root.isAnonymous && n.getRoot == root) || (env.getModuleIdxFor? n).isNone)
  let focus := goal.getForallBody.getUsedConstants.filter keep
  let mut premises := goal.getUsedConstants.filter keep
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isAuxDecl || d.binderInfo.isInstImplicit then continue
    if goal.containsFVar d.fvarId || (← Meta.isProp d.type) then
      premises := premises ++ d.type.getUsedConstants.filter keep
  let context := premises.toList.eraseDups.toArray.filter (!focus.contains ·)
  let mut adjacent := #[]
  for n in focus ++ context do
    let some (.defnInfo d) := env.find? n | continue
    if (env.getProjectionFnInfo? n).isSome || d.value.approxDepth ≥ 80 then continue
    for a in d.value.getUsedConstants do
      if keep a && !focus.contains a && !adjacent.contains a then adjacent := adjacent.push a
  if context.isEmpty && adjacent.isEmpty then return #[]
  let head := goal.getForallBody.getAppFn.constName?
  let score (ci : ConstantInfo) : Nat := Id.run do
    let name := privateToUserName ci.name
    if name.isInternal || !(ci.isTheorem || (ci.isAxiom && env.isImportedConst ci.name) ||
        (env.getProjectionFnInfo? ci.name).isSome) then return 0
    let ty := ci.type.getForallBody
    let result := ty.getUsedConstants
    let mentions := ci.type.getUsedConstants
    let shared := (context.filter mentions.contains).size
    let via := (adjacent.filter result.contains).size
    if shared == 0 && via == 0 then return 0
    let direct := (focus.filter result.contains).size
    let fields := (context.filter result.contains).size
    let same := if ty.getAppFn.constName? == head then 2 else 0
    let nearby := if name.getPrefix == ns then 3 else 0
    let other := (result.filter fun n => keep n && !context.contains n &&
      !focus.contains n && !adjacent.contains n).size
    return 5 * shared + 7 * via + 5 * direct + 4 * fields + same + nearby - min 4 other
  return rankFacts env root (focus ++ context ++ adjacent) score

/-- Give the agent actual signatures and short definitions in the context
    preceding the current command. Never expose the value of a theorem. -/
def goalFacts (g : MVarId) (relevant : Array String) : MetaM (Array (String × String)) :=
  g.withContext do
    let env ← getEnv
    let root := (← getCurrNamespace).getRoot
    let mut facts := #[]
    let mut names := #[]
    let goal ← instantiateMVars (← g.getType)
    for n in goal.getUsedConstants do
      if names.size ≥ 2 then break
      if n.isInternal || (env.isImportedConst n && n.getRoot != root) then continue
      let some ci := env.find? n | continue
      if ci.isDefinition && !ci.isTheorem then names := names.push n
    let indirect ← tryCatchRuntimeEx (Core.withCurrHeartbeats <| bridgeNames goal) fun _ => pure #[]
    let direct := relevant.map String.toName
    for n in (direct.take 3) ++ (indirect.take 6) ++ direct do
      if names.size ≥ 8 then break
      if !names.contains n && env.contains n then names := names.push n
    for n in names do
      let some ci := env.find? n | continue
      let type := (← Meta.ppExpr ci.type).pretty 128
      let mut text := type
      if let .defnInfo d := ci then
        if d.value.approxDepth < 48 && !(← Meta.isProp d.type) then
          let body := (← Meta.ppExpr d.value).pretty 128
          if body.length ≤ 420 then text := text ++ " := " ++ body
      if text.length > 700 then text := (text.take 699).toString ++ "…"
      facts := facts.push ((privateToUserName n).toString, text)
    return facts

/-- Match subexpressions of the goal with occurrences of the same symbol
    in earlier results. Never assign a metavariable of the original goal. -/
partial def patterns (e : Expr) (heads : NameSet) (acc : Array Expr := #[]) : Array Expr := Id.run do
  if acc.size ≥ 24 then return acc
  let e := e.consumeMData
  unless e.isApp do return acc
  let mut out := acc
  if let some name := e.getAppFn.constName? then
    if heads.contains name && !e.hasLooseBVars && !acc.contains e then out := acc.push e
  for arg in e.getAppArgs do
    if arg.isApp || arg.isMData then out := patterns arg heads out
  return out

def fillPremise (goal : MVarId) : MetaM Bool := do
  if ← goal.assumptionCore then return true
  let ty ← instantiateMVars (← goal.getType)
  if ty.isAppOfArity ``Or 2 then
    let left := ty.appFn!.appArg!
    let right := ty.appArg!
    if let some h ← Meta.findLocalDeclWithType? left then
      goal.assign (mkApp3 (mkConst ``Or.inl) left right (mkFVar h))
      return true
    if let some h ← Meta.findLocalDeclWithType? right then
      goal.assign (mkApp3 (mkConst ``Or.inr) left right (mkFVar h))
      return true
  return false

def matchedFact (fn : Expr) (args : Array Expr) (infos : Array BinderInfo)
    (pattern term : Expr) : MetaM (Option String) := Meta.withReducible do
  unless ← Meta.isDefEq pattern term do return none
  for arg in args, bi in infos do
    if ← arg.mvarId!.isAssigned then continue
    let ty ← instantiateMVars (← Meta.inferType arg)
    if bi.isInstImplicit then
      let some inst ← Meta.synthInstance? ty | return none
      unless ← Meta.isDefEq arg inst do return none
    else if ← Meta.isProp ty then
      unless ← fillPremise arg.mvarId! do return none
    else return none
  let proof ← instantiateMVars (mkAppN fn args)
  if proof.hasSorry || proof.hasMVar then return none
  unless ← Meta.isProp (← Meta.inferType proof) do return none
  let term ← Meta.Tactic.TryThis.delabToRefinableSyntax proof
  let text := (← PrettyPrinter.ppTerm term).pretty 256
  if text.contains '✝' || text.length > 180 || text.contains '\n' || text.contains '\r' then return none
  return some text

def arithmeticFacts (g : MVarId) (names : Array Name) : MetaM (Option String × Array String) :=
  Meta.withNewMCtxDepth do
    let target ← instantiateMVars (← g.getType)
    let arith := [``LE.le, ``LT.lt, ``Eq].contains (target.getAppFn.constName?.getD .anonymous)
    let env ← getEnv
    let root := (← getCurrNamespace).getRoot
    let mut heads : NameSet := {}
    for n in target.getUsedConstants do
      if (!root.isAnonymous && n.getRoot == root) || (env.getModuleIdxFor? n).isNone then
        heads := heads.insert n
    let terms := patterns target heads
    let mut facts := #[]
    for n in names do
      if facts.size ≥ 8 then break
      let fn ← Meta.mkConstWithFreshMVarLevels n
      let (args, infos, body) ← Meta.forallMetaTelescope (← Meta.inferType fn)
      let (args, infos, body) ← if target.isFalse && body.isAppOf ``Not then do
          let prop ← Meta.mkFreshExprMVar body.appArg!
          pure (args.push prop, infos.push .default, mkConst ``False)
        else pure (args, infos, body)
      if body.getAppFn.constName? == target.getAppFn.constName? then
        let saved ← Meta.saveState
        let direct ← tryCatchRuntimeEx (matchedFact fn args infos body target) fun _ => pure none
        saved.restore
        if direct.isSome then return (direct, facts)
      unless arith do continue
      unless [``LE.le, ``LT.lt, ``Eq].contains (body.getAppFn.constName?.getD .anonymous) do continue
      for pat in patterns body heads do
        for term in terms do
          if pat.getAppFn.constName? != term.getAppFn.constName? || pat.getAppNumArgs != term.getAppNumArgs then continue
          let saved ← Meta.saveState
          let found ← tryCatchRuntimeEx (matchedFact fn args infos pat term) fun _ => pure none
          saved.restore
          if let some text := found then
            if !facts.contains text then facts := facts.push text
            if facts.size ≥ 8 then return (none, facts)
    return (none, facts)

def exactText (g : MVarId) : MetaM (Option String) := do
  let proof ← instantiateMVars (mkMVar g)
  if proof.hasSorry || proof.hasExprMVar then return none
  let term ← withOptions (pp.proofs.set · true) <|
    Meta.Tactic.TryThis.delabToRefinableSyntax proof.headBeta
  let text := (← PrettyPrinter.ppTerm term).pretty 1024
  if text.length > 900 || text.contains '\n' || text.contains '\r' then return none
  return some ("exact " ++ text)

/-- Derive accessible facts from structures in the actual local context.
    For example, a subtype predicate can reduce to a conjunction containing
    the needed bound. Work on proof terms, then delaborate and test a script. -/
partial def fieldFacts (e : Expr) (root : Name) (depth : Nat)
    (facts : Array Expr) : MetaM (Array Expr) := do
  if depth == 0 || facts.size ≥ 24 then return facts
  let type ← Meta.whnf (← Meta.inferType e)
  let some n := type.getAppFn.constName? | return facts
  let env ← getEnv
  unless isStructure env n do return facts
  unless [``And, ``Iff, ``Subtype, ``Prod, ``Sigma].contains n ||
      n.getRoot == root || (env.getModuleIdxFor? n).isNone do return facts
  let mut acc := facts
  for name in getStructureFields env n do
    if acc.size ≥ 24 then break
    let field ← Meta.mkProjection e name
    let ty ← Meta.inferType field
    if ← Meta.isProp ty then
      acc := acc.push field
      unless ty.isForall do acc ← fieldFacts field root (depth-1) acc
    else if depth ≥ 2 && n != ``Subtype && ty.isApp then
      acc ← fieldFacts field root (depth-1) acc
  return acc

def useFields (g : MVarId) : MetaM (Option String) := do
  let root := (← getCurrNamespace).getRoot
  let mut facts := #[]
  let target ← instantiateMVars (← g.getType)
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isAuxDecl || d.binderInfo.isInstImplicit then continue
    if !target.containsFVar d.fvarId && !(← Meta.isProp d.type) then continue
    facts ← fieldFacts d.toExpr root 3 facts
  if facts.isEmpty then return none
  let (base, ctx) ← Meta.SolveByElim.mkAssumptionSet false false [] [] #[]
  let selected : List (TermElabM Expr) := facts.toList.map fun e => pure e
  let rest ← Meta.SolveByElim.solveByElim
    { maxDepth := 4, exfalso := false, constructor := true, commitIndependentGoals := true }
    (selected ++ base) ctx [g]
  unless rest.isEmpty do return none
  exactText g

def projectProof (g : MVarId) (names : Array Name) : MetaM (Option String) := do
  if names.isEmpty then return none
  let (base, ctx) ← Meta.SolveByElim.mkAssumptionSet false false [] [] #[]
  let selected : List (TermElabM Expr) := names.toList.map fun n => do
    Meta.mkConstWithFreshMVarLevels n
  let rest ← Meta.SolveByElim.solveByElim
    { maxDepth := 4, exfalso := false, constructor := false, commitIndependentGoals := true }
    (base ++ selected) ctx [g]
  unless rest.isEmpty do return none
  exactText g

def tryClosing (g : MVarId) (codes : Array String) (guided : Bool) :
    MetaM (Option String × Nat × String × Array String) :=
  g.withContext do
    let saved ← Meta.saveState
    let mut attempts := 0
    for code in codes do
      let choices ← if guided && code == "simp [*]" then
          let extra ← tryCatchRuntimeEx (Core.withCurrHeartbeats <| localSimp g) fun _ => pure #[]
          pure (#[code] ++ extra)
        else pure #[code]
      for choice in choices do
        let result ← trial g choice false
        let concrete ← if result.status == "solved" && choice == "exact?" then
            tryCatchRuntimeEx (Core.withCurrHeartbeats <| exactText g) fun _ => pure none
          else pure none
        saved.restore
        attempts := attempts + 1
        if result.status == "solved" && choice != "exact?" then return (some choice, attempts, "", #[])
        if let some text := concrete then
          let verified ← trial g text false
          saved.restore
          attempts := attempts + 1
          if verified.status == "solved" then return (some text, attempts, "", #[])
    let mut relevant := #[]
    if guided then
      let field ← tryCatchRuntimeEx (Core.withCurrHeartbeats <| useFields g) fun _ => pure none
      saved.restore
      attempts := attempts + 1
      if let some text := field then
        let result ← trial g text false
        saved.restore
        attempts := attempts + 1
        if result.status == "solved" then return (some text, attempts, "", #[])
      let names ← tryCatchRuntimeEx (Core.withCurrHeartbeats <| premises g) fun _ => pure #[]
      relevant := (names.take 6).map (fun n => (privateToUserName n).toString)
      if !names.isEmpty then
        let (direct, facts) ← tryCatchRuntimeEx (Core.withCurrHeartbeats <| arithmeticFacts g names)
          fun _ => pure (none, #[])
        saved.restore
        if let some fact := direct then
          let text := "exact " ++ fact
          let result ← trial g text false
          saved.restore
          attempts := attempts + 1
          if result.status == "solved" then return (some text, attempts, "", #[])
        if !facts.isEmpty then
          let text := "linarith [" ++ String.intercalate ", " facts.toList ++ "]"
          let result ← trial g text false
          saved.restore
          attempts := attempts + 1
          if result.status == "solved" then return (some text, attempts, "", #[])
          relevant := facts ++ relevant
        let candidate ← tryCatchRuntimeEx (Core.withCurrHeartbeats <| projectProof g (names.take 10)) fun _ => pure none
        saved.restore
        attempts := attempts + 1
        if let some text := candidate then
          let result ← trial g text false
          saved.restore
          attempts := attempts + 1
          if result.status == "solved" then return (some text, attempts, "", #[])
    let goal ← tryCatchRuntimeEx (Core.withCurrHeartbeats <| Meta.ppGoal g) fun _ =>
      pure "Goal display exceeded the trial budget"
    return (none, attempts, toString goal, relevant)

/-- Look one step ahead. Keep a decomposition for the agent even when a
    leaf needs a new mathematical idea. Never publish a partial script. -/
def openGoals (g : MVarId) (code : String) : MetaM (Option (List MVarId × Refinement)) := do
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic code "<split>" | return none
  let (goals, _) ← Elab.runTactic g stx
  if goals.isEmpty || goals.length > 4 || (← Core.getMessageLog).hasErrors then return none
  if let [m] := goals then
    if m == g || (← instantiateMVars (← m.getType)) == (← instantiateMVars (← g.getType)) then
      return none
  let types ← goals.mapM fun m => m.withContext do
    return toString (← Meta.ppExpr (← instantiateMVars (← m.getType)))
  return some (goals, ⟨code, types.toArray⟩)

/-- An equality or an interval often gives the witness directly. Keep the
    expression in Lean's local context and reparse the complete proposed proof. -/
partial def endpoints (body : Expr) : Array Expr := Id.run do
  let b := body.consumeMData
  if b.isAppOfArity ``And 2 then
    return endpoints b.appFn!.appArg! ++ endpoints b.appArg!
  if !(b.isAppOfArity ``Eq 3 || b.isAppOfArity ``LE.le 4 || b.isAppOfArity ``GE.ge 4) then return #[]
  let left := b.appFn!.appArg!.consumeMData
  let right := b.appArg!.consumeMData
  if left == mkBVar 0 && !right.hasLooseBVars then return #[right]
  if right == mkBVar 0 && !left.hasLooseBVars then return #[left]
  return #[]

def witnessSteps (target : Expr) : MetaM (Array String) := do
  unless target.getForallBody.isAppOf ``Exists do return #[]
  let parent ← getLCtx
  Meta.forallTelescope target fun params body => do
    let .lam _ _ predicate _ := body.appArg!.consumeMData | return #[]
    let mut ctx ← getLCtx
    let mut names := #[]
    for x in params do
      let n ← x.fvarId!.getUserName
      let text := n.toString
      let plain := !n.isAnonymous && !n.isInternal && !parent.usesUserName n &&
        !names.contains text && text.toList.all (fun c => c.isAlphanum || c == '_' || c == '\'')
      let name := if plain then n else ctx.getUnusedName `h
      ctx := ctx.setUserName x.fvarId! name
      names := names.push name.toString
    let introCode := if names.isEmpty then "" else "intro " ++ String.intercalate " " names.toList ++ "; "
    Meta.withLCtx' ctx do
      let mut steps := #[]
      for e in endpoints predicate do
        if steps.size == 3 then break
        let term ← Meta.Tactic.TryThis.delabToRefinableSyntax e
        let text := (← PrettyPrinter.ppTerm term).pretty 256
        if text.length > 180 || text.contains '\n' || text.contains '✝' then continue
        let code := "(" ++ introCode ++ "refine ⟨" ++ text ++ ", ?_⟩)"
        if !steps.contains code then steps := steps.push code
      return steps

def refineGoal (g : MVarId) (relevant : Array String) :
    MetaM (Option String × Nat × Option Refinement) := g.withContext do
  let target ← instantiateMVars (← g.getType)
  let mut steps ← witnessSteps target
  if target.isForall then steps := steps.push "intros"
  if target.isAppOf ``And || target.isAppOf ``Iff then steps := steps.push "constructor"
  if target.isAppOf ``Exists then
    for d in ← getLCtx do
      if steps.size == 3 then break
      let n := d.userName.toString
      if !d.isImplementationDetail && n.toList.all (fun c => c.isAlphanum || c == '_' || c == '\'') &&
          d.type == target.appFn!.appArg! then
        steps := steps.push s!"refine ⟨{n}, ?_⟩"
  for name in relevant do
    if steps.size ≥ 4 then break
    if name.toList.all (fun c => c.isAlphanum || c == '.' || c == '_' || c == '\'') then
      steps := steps.push ("apply " ++ name)
  steps := steps ++ (← localSimp g).reverse
  if target.isAppOf ``Eq then steps := steps.push "ext"
  let initial ← Meta.saveState
  let mut proposal := none
  let mut attempts := 0
  let mut explored := 0
  for step in steps do
    initial.restore
    attempts := attempts + 1
    let result ← tryCatchRuntimeEx (Core.withCurrHeartbeats <| openGoals g step) fun _ => pure none
    let some (goals, info) := result | continue
    if proposal.isNone then proposal := some info
    let mut closed := #[]
    for sub in goals do
      let restart ← Meta.saveState
      let mut proved := false
      for code in #["rfl", "assumption", "simp_all", "omega", "ring", "linarith"] do
        let r ← sub.withContext <| trial sub code false
        attempts := attempts + 1
        if r.status == "solved" then
          closed := closed.push code
          proved := true
          break
        restart.restore
      if !proved then break
    if closed.size == goals.length then
      initial.restore
      let script := "(" ++ String.intercalate "; " (step :: closed.toList) ++ ")"
      let r ← trial g script false
      attempts := attempts + 1
      if r.status == "solved" then
        initial.restore
        return (some script, attempts, none)
    explored := explored + 1
    if explored == 2 then break
  initial.restore
  return (none, attempts, proposal)

abbrev SearchResult := Option String × Nat × String × Array String × Option Refinement × Array (String × String)

def runSearch (g : MVarId) (codes : Array String) (q : SolveRequest) : MetaM SearchResult := do
  let (best, n, goal, relevant) ← tryClosing g codes q.guided
  if best.isSome || !q.split || !q.guided then return (best, n, goal, relevant, none, #[])
  let restart ← Meta.saveState
  let (script, more, plan) ← tryCatchRuntimeEx (Core.withCurrHeartbeats <| refineGoal g relevant)
    fun _ => pure (none, 0, none)
  restart.restore
  let facts ← if script.isNone then
      tryCatchRuntimeEx (Core.withCurrHeartbeats <| goalFacts g relevant) fun _ => pure #[]
    else pure #[]
  return (script, n + more, goal, relevant, plan, facts)

def termSearch (lctx : LocalContext) (expected : Expr) (codes : Array String) (q : SolveRequest) :
    MetaM SearchResult := do
  Meta.withLCtx' lctx do
    let type ← instantiateMVars expected
    if type.hasExprMVar || !(← Meta.isProp type) then
      return (none, 0, "Only proposition-valued term holes can be closed", #[], none, #[])
    let g ← Meta.mkFreshExprMVar type .syntheticOpaque
    runSearch g.mvarId! codes q

def solveSite (s : Site) (q : SolveRequest) : IO Attempt := do
  let start ← IO.monoMsNow
  let mut codes := #[]
  for h in q.hints do
    if h.line == s.line && (h.column == 0 || h.column == s.column) then
      codes := codes ++ h.tactics
  codes := (codes ++ q.tactics).toList.eraseDups.toArray
  let info := s.ctx
  let opts := info.options.set `maxHeartbeats q.budget
  let (act, isTerm) := match s.origin with
    | .tactic mctx g => ((runSearch g codes q).run {} { mctx }, false)
    | .term lctx type => ((termSearch lctx type codes q).run {} { mctx := info.mctx }, true)
  let (((selected, n, goal, hints, plan, facts), _), _) ← (withOptions (fun _ => opts) act).toIO
    { currNamespace := info.currNamespace, openDecls := info.openDecls
      fileName := "<trial>", fileMap := default, options := opts }
    { env := info.env, ngen := info.ngen }
  return ⟨s.line, s.column, s.width, selected, n, goal, (← IO.monoMsNow) - start, hints, plan, isTerm, facts⟩

def solveLane (next : Std.Mutex Nat) (sites : Array Site) (q : SolveRequest) :
    IO (Array Attempt) := do
  let mut results := #[]
  repeat
    let i ← next.atomically do
      let i ← get
      set (i + 1)
      pure i
    let some s := sites[i]? | break
    results := results.push (← solveSite s q)
  return results

def solveSites (sites : Array Site) (q : SolveRequest) : IO Json := do
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut repeated : Std.HashSet (Nat × Nat) := {}
  for s in sites do
    let key := (s.line, s.column)
    if seen.contains key then repeated := repeated.insert key
    seen := seen.insert key
  let mut work := #[]
  let mut answers := #[]
  let mut done : Std.HashSet (Nat × Nat) := {}
  for s in sites do
    if done.size ≥ q.limit then break
    let key := (s.line, s.column)
    if done.contains key then continue
    done := done.insert key
    if q.cached.contains key then continue
    if repeated.contains key then
      answers := answers.push (Attempt.mk s.line s.column s.width none 0
        "Several goals at the same token" 0 #[] none false #[])
      continue
    work := work.push s
  let next ← Std.Mutex.new 0
  let mut tasks := #[]
  for _ in [:min q.lanes work.size] do
    tasks := tasks.push (← IO.asTask (solveLane next work q))
  let completed := tasks.map (·.get)
  for item in completed do answers := answers ++ (← IO.ofExcept item)
  return Json.mkObj [("sites", toJson seen.size), ("results", toJson answers)]

/-- A proof edit reuses only a successful snapshot. Its body is parsed again
    at the original command boundary. Never substitute text in a statement. -/
structure BodyEdit where
  index : Nat
  body : String
  deriving FromJson, Inhabited

structure Iteration where
  slot : Nat
  changes : Array BodyEdit
  axioms : Array String
  replay : Bool
  allLater : Bool
  lanes : Nat
  deriving FromJson

partial def proofRange? (stx : Syntax) : Option Syntax.Range := do
  if stx.isOfKind `Lean.Parser.Command.«in» then
    return ← proofRange? stx[2]
  let decl := stx[1]
  -- Mathlib.Tactic.Lemma uses the same declaration payload as theorem.
  guard ((stx.isOfKind `Lean.Parser.Command.declaration &&
    decl.isOfKind `Lean.Parser.Command.theorem) || stx.isOfKind `«lemma»)
  let value := decl[3]
  guard (value.isOfKind `Lean.Parser.Command.declValSimple)
  let r ← value[1].getRange? (canonicalOnly := true)
  let cmd ← stx.getRange? (canonicalOnly := true)
  guard (r.stop == cmd.stop)
  return r

def proofRanges (state : IncrementalState) : Json := Id.run do
  let mut ranges := #[]
  for stx in state.commands, i in 0...* do
    if let some r := proofRange? stx then
      ranges := ranges.push (i, r.start.byteIdx, r.stop.byteIdx)
  return toJson ranges

structure CheckedEdit where
  index : Nat
  oldEnv : Kernel.Environment
  newEnv : Kernel.Environment
  previous : Array Name
  fresh : Array ConstantInfo

structure ProofStart where
  parser : Parser.ModuleParserState
  before : Command.State
  after : Environment

/-- Index the immutable draft once per batch. A proposed proof gets precisely
    the parser, scopes, options, open declarations and environment at its command. -/
def proofStarts (init : Command.State) (base : IncrementalState) : IO (Array ProofStart) := do
  let (_, parser, log) ← Parser.parseHeader base.inputCtx
  if log.hasErrors then throw <| IO.userError "Invalid draft header"
  let mut entries := #[]
  let mut before := init
  let mut cursor := parser
  let mut node := base.initialSnap
  for _ in base.commands do
    let after := node.elabSnap.resultSnap.get.cmdState
    entries := entries.push (⟨cursor, before, after.env⟩ : ProofStart)
    let some next := node.nextCmdSnap? | break
    before := after
    cursor := node.parserState
    node := next.task.get
  return entries

def additions (before next : Kernel.Environment) : Array ConstantInfo :=
  next.constants.foldStage2 (fun fresh name ci =>
    if (before.find? name).isNone then fresh.push ci else fresh) #[]

/-- Keep absolute UTF-8 offsets and diagnostic lines while replacing only
    the suffix of the source map. The original source already has LF endings. -/
def proofInput (map : FileMap) (pos : String.Pos.Raw) (suffixText : String) : Parser.InputContext := Id.run do
  let src := String.Pos.Raw.extract map.source 0 pos ++ suffixText
  let mut positions := map.positions.extract 0 (map.toPosition pos).line
  for p in (FileMap.ofString suffixText).positions[1...*] do
    positions := positions.push ⟨pos.byteIdx + p.byteIdx⟩
  return Parser.InputContext.mk src "<stdin>" (fileMap := { source := src, positions })

def proofBranch (point : ProofStart) (base : IncrementalState) (edit : BodyEdit)
    (budget := 0) :
    IO (Option (IncrementalState × Bool)) := do
  let some cmd := base.commands[edit.index]? | return none
  let some range := proofRange? cmd | return none
  -- A candidate can spend an entire command budget on an obsolete definition.
  -- Scope the screen to this one command. Never change the user's statement or file.
  let some pos := cmd.getPos? | return none
  let option := if budget == 0 then "" else s!"set_option maxHeartbeats {budget} in\n"
  let map := base.inputCtx.fileMap
  let suffixText := option ++ String.Pos.Raw.extract map.source pos range.start ++ edit.body.crlfToLf
  let ctx := proofInput map pos suffixText
  -- Run just this command plus EOF. Module-wide lints still run on the
  -- assembled source during preflight. No branch sees another proposal.
  let branch ← IO.processCommandsIncrementally ctx point.parser point.before none
  -- One changed body, one command, then EOF. Reject extra commands and
  -- changes to termination clauses, where blocks or declaration headers.
  -- Keep parser diagnostics when an incomplete proof changed the command boundary.
  -- The second field must hold before extracting goals or accepting any proof.
  let valid := branch.commands.size == 2 &&
    (proofRange? branch.commands[0]!).any fun r =>
      r.start.byteIdx == range.start.byteIdx + option.utf8ByteSize &&
      r.stop.byteIdx == ctx.inputString.utf8ByteSize
  return some (branch, valid)

structure LocalDraft where
  edit : BodyEdit
  delta : Int
  deriving FromJson, Inhabited

def localSites (entries : Array ProofStart) (base : IncrementalState) (q : SolveRequest)
    (draft : LocalDraft) : IO (Array Site) := do
  let some point := entries[draft.edit.index]? | throw <| IO.userError "Unknown command"
  let some (state, true) ← proofBranch point base draft.edit
    | if q.outline then return #[] else throw <| IO.userError "Expected an isolated theorem body"
  -- Each branch has its own coordinates in the successful reference source.
  -- Translate the goals back to the current draft before matching agent hints.
  let stop := (state.inputCtx.fileMap.toPosition state.inputCtx.fileMap.source.rawEndPos).line
  let sites := collectSites point.before.env state { q with firstLine := 1, lastLine := stop }
  return sites.map fun s => { s with line := (s.line + draft.delta).toNat }

def solveLocal (init : Command.State) (base : IncrementalState) (q : SolveRequest)
    (drafts : Array LocalDraft) : IO Json := do
  let entries ← proofStarts init base
  let mut sites := #[]
  let mut start := 0
  while start < drafts.size do
    let mut tasks := #[]
    let stop := min drafts.size (start + max 1 q.lanes)
    for i in [start:stop] do
      tasks := tasks.push (← IO.asTask (localSites entries base q drafts[i]!))
    let completed := tasks.map (·.get)
    for item in completed do sites := sites ++ (← IO.ofExcept item)
    start := stop
  solveSites sites q

/-- A private splitter is a definition generated lazily by Lean's matcher.
    Check its actual registration, not just the suffix of its name. -/
def generatedSplitter (before : Kernel.Environment) (env : Environment) (ci : ConstantInfo) :
    Bool := Id.run do
  let .defnInfo _ := ci | return false
  let .str parent "splitter" := ci.name | return false
  unless isPrivateName ci.name do return false
  let db := Meta.Match.matchEqnsExt.getState (asyncMode := .async .asyncEnv)
    (asyncDecl := ci.name) env
  for matcher in [privateToUserName parent, parent] do
    if (before.find? matcher).isSome &&
        (db.map.find? matcher).any (·.splitterName == ci.name) then return true
  return false

/-- Read the editor's actual text edits. Lean positions are UTF-16 in LSP,
    while the broker uses UTF-8 byte offsets in the proposed proof alone. -/
def proofHints (init : Environment) (branch : IncrementalState) (i : Nat)
    (log : MessageLog) : IO (Array Json) := do
  let map := branch.inputCtx.fileMap
  let some proof := proofRange? branch.commands[i]! | return #[]
  let mut fixes : Array Json := #[]
  let mut warnings := #[]
  for msg in log.toList do
    let p := map.ofPosition msg.pos
    if p < proof.start || p ≥ proof.stop then continue
    if msg.severity == .error && (← msg.data.toString) == "No goals to be solved" then
      fixes := fixes.push (.arr #[.str "closed", toJson (p.byteIdx - proof.start.byteIdx),
        toJson (proof.stop.byteIdx - proof.start.byteIdx), .str ""])
    if msg.severity == .information then continue
    let stop := map.ofPosition (msg.endPos.getD msg.pos)
    if p < stop && stop ≤ proof.stop then
      let token := String.Pos.Raw.extract map.source p stop
      let atRange := fun (kind text : String) => Json.arr #[.str kind,
        toJson (p.byteIdx - proof.start.byteIdx), toJson (stop.byteIdx - proof.start.byteIdx),
        .str text]
      -- Some lints provide only a message. Keep the exact range and never take
      -- replacement code from prose. The broker builds a bounded candidate.
      if msg.kind == `Lean.Linter.deprecatedAttr then
        let detail ← msg.data.toString
        if detail.length ≤ 512 then
          fixes := fixes.push (atRange "deprecatedName" detail)
      if token == "<;>" then
        let detail ← msg.data.toString
        if (msg.kind == `linter.unusedTactic &&
              detail.startsWith "Unused tactic linter: `<;>` can be replaced with `;`.") ||
            (msg.kind == `linter.unnecessarySeqFocus &&
              detail.startsWith "Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice") then
          fixes := fixes.push (atRange "sequence" ";")
      if msg.severity == .error && msg.kind.isAnonymous then
        let detail ← msg.data.toString
        if token.startsWith "simpa " && detail.startsWith "Type mismatch: After simplification, term" then
          fixes := fixes.push (atRange "simpaMismatch" "")
        if token.length ≤ 160 && detail.startsWith "Application type mismatch:" then
          fixes := fixes.push (atRange "argumentMismatch" (detail.take 1500).toString)
    if [`linter.unusedVariables, `linter.unusedSimpArgs, `linter.unnecessarySimpa,
        `linter.style.haveILetI, `Lean.Linter.deprecatedAttr].contains msg.kind then
      warnings := warnings.push (p, msg.kind.toString)
  if warnings.isEmpty then return fixes
  for (_, tree) in commandTrees init branch.initialSnap (skip := i) do
    fixes := tree.foldInfo (init := fixes) fun _ info acc => Id.run do
      let .ofCustomInfo { value, .. } := info | return acc
      let some act := value.get? Meta.Tactic.TryThis.TryThisInfo | return acc
      let r := map.lspRangeToUtf8Range act.edit.range
      unless proof.start ≤ r.start && r.start < r.stop && r.stop ≤ proof.stop do return acc
      let some (_, kind) := warnings.find? (fun (p, _) => r.start ≤ p && p < r.stop)
        | return acc
      return acc.push (.arr #[.str kind, toJson (r.start.byteIdx - proof.start.byteIdx),
        toJson (r.stop.byteIdx - proof.start.byteIdx), .str act.edit.newText])
  return fixes

/-- The same declaration checks apply to an isolated edit and a full set of
    replacements. Always compare against the original draft's own environment. -/
def validateProof (point : ProofStart) (start result : Environment) (index : Nat)
    (draft : Bool) : Option CheckedEdit := do
  let before := start.toKernelEnv
  let after := point.after.toKernelEnv
  let newEnv := result.toKernelEnv
  let old := additions point.before.env.toKernelEnv after
  let fresh := additions before newEnv
  -- Even a proof-only edit can affect elaboration of implicit parameters.
  -- Require the original named theorem, with its exact universe list and type.
  let mut matched := false
  for ci in old do
    if (privateToUserName ci.name).isInternal then continue
    if !ci.isTheorem then failure
    let some next := newEnv.find? ci.name | failure
    unless next.isTheorem && next.levelParams == ci.levelParams &&
        Expr.equal next.type ci.type do failure
    matched := true
  unless matched do failure
  for ci in fresh do
    if ci.isUnsafe || ci.isPartial || ci.isAxiom then failure
    if (ci.value? (allowOpaque := true)).any (·.hasSorry) then failure
    -- Tactics may generate an equation lemma for a definition the draft
    -- did not use. A merge checks the entire result again before returning it.
    let auxiliary := isPrivateName ci.name && old.any (fun main =>
      main.isTheorem && privateToUserName ci.name.getPrefix == privateToUserName main.name) &&
      Meta.isMatcherCore result ci.name
    if !(privateToUserName ci.name).isInternal && !(old.any (·.name == ci.name)) &&
        !(draft && (ci.isTheorem || auxiliary || generatedSplitter before result ci)) then
      failure
  return ⟨index, after, newEnv, old.map (·.name), fresh⟩

/-- Check the correspondence between a clean preflight and its draft. The
    parser must report each new proof at exactly the byte interval supplied by
    the broker. Every intervening byte and the suffix must be unchanged. -/
def validateBatch (init : Command.State) (base checked : IncrementalState)
    (edits : Array (Nat × Nat)) : IO Bool := do
  if edits.isEmpty || base.commands.size != checked.commands.size then return false
  let (ok, _) ← messages checked.commandState.messages
  unless ok do return false
  let left ← proofStarts init base
  let right ← proofStarts init checked
  let old := base.inputCtx.fileMap.source
  let now := checked.inputCtx.fileMap.source
  let mut a := (0 : String.Pos.Raw)
  let mut b := (0 : String.Pos.Raw)
  for (i, len) in edits do
    let some r := base.commands[i]?.bind proofRange? | return false
    let some s := checked.commands[i]?.bind proofRange? | return false
    if r.start < a || s.start < b || s.stop.byteIdx != s.start.byteIdx + len then return false
    unless String.Pos.Raw.extract old a r.start == String.Pos.Raw.extract now b s.start do
      return false
    let some source := left[i]? | return false
    let some target := right[i]? | return false
    if (validateProof source target.before.env target.after i true).isNone then return false
    a := r.stop
    b := s.stop
  return String.Pos.Raw.extract old a old.rawEndPos == String.Pos.Raw.extract now b now.rawEndPos

def checkEdit (entries : Array ProofStart) (base : IncrementalState) (edit : BodyEdit)
    (draft := false) (budget := 0) (advise := false) :
    IO (Except (String × Array Json) (Option CheckedEdit)) := do
  let some point := entries[edit.index]? | return .ok none
  let some (branch, valid) ← proofBranch point base edit budget | return .ok none
  let mut log := branch.commandState.messages
  if draft then
    -- Other proof bodies in the common draft may have outstanding goals.
    -- Judge this declaration alone, then require one normal check of the merge.
    let some pos := base.commands[edit.index]!.getPos? | return .ok none
    let line := (branch.inputCtx.fileMap.toPosition pos).line
    log := { log with unreported := log.unreported.filter (·.pos.line ≥ line) }
  if !valid then
    if draft then
      let errors := log.toList.filter (·.severity == .error)
      if let some msg := errors.head? then return .error (← msg.toString, #[])
    return .ok none
  let (ok, detail) ← messages log
  if !ok then
    let hints ← if advise then proofHints point.before.env branch 0 log else pure #[]
    return .error (detail, hints)
  return .ok (validateProof point point.before.env branch.commandState.env edit.index draft)

structure Proposals where
  index : Nat
  bodies : Array String
  budgets : Array Nat := #[]
  advise : Bool := false
  deriving FromJson, Inhabited

structure MergeRequest where
  slot : Nat
  merge : Array Proposals
  lanes : Nat
  deriving FromJson

def chooseBody (entries : Array ProofStart) (base : IncrementalState) (p : Proposals) : IO Json := do
  let mut errors := #[]
  let mut hints := #[]
  for body in p.bodies, i in 0...* do
    let budget := p.budgets[i]?.getD 0
    let edit : BodyEdit := ⟨p.index, body⟩
    let advise := p.advise && i == 0
    if budget != 0 then
      match ← checkEdit entries base edit true budget advise with
      | .error (e, actions) =>
        if advise then hints := actions
        errors := errors.push (e.take 700).toString
        continue
      | .ok _ => pure ()
    -- Every selected body must also pass with the original command options.
    match ← checkEdit entries base edit true 0 advise with
    | .ok (some _) => return Json.mkObj [("index", toJson p.index), ("choice", toJson i)]
    | .ok none => errors := errors.push "Expected one proof for the same named theorem"
    | .error (e, actions) =>
      if advise then hints := actions
      errors := errors.push (e.take 700).toString
  return Json.mkObj [("index", toJson p.index), ("errors", toJson errors), ("hints", toJson hints)]

def chooseLane (entries : Array ProofStart) (base : IncrementalState) (q : MergeRequest)
    (next : Std.Mutex Nat) : IO (Array (Nat × Json)) := do
  let mut results := #[]
  repeat
    let i ← next.atomically do
      let i ← get
      set (i + 1)
      pure i
    let some item := q.merge[i]? | break
    results := results.push (i, ← chooseBody entries base item)
  return results

def chooseBodies (init : Command.State) (base : IncrementalState) (q : MergeRequest) : IO Json := do
  let entries ← proofStarts init base
  let next ← Std.Mutex.new 0
  let mut tasks := #[]
  for _ in [:min (max 1 q.lanes) q.merge.size] do
    tasks := tasks.push (← IO.asTask (chooseLane entries base q next))
  let mut answers := Array.replicate q.merge.size Json.null
  let completed := tasks.map (·.get)
  for item in completed do
    for (i, response) in ← IO.ofExcept item do
      answers := answers.set! i response
  return toJson answers

/-- Compute the transitive closure before replay. Include all members and
    constructors of a mutual inductive. Unchanged terms are never inserted
    into the kernel without going through the regular replay checker. -/
def proofDependencies (prior : Kernel.Environment) (later : Std.HashMap Name ConstantInfo)
    (roots : Array Name) : Option (Std.HashMap Name ConstantInfo) := do
  let mut todo := roots
  let mut needed : Std.HashMap Name ConstantInfo := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if needed.contains name || (prior.find? name).isSome then continue
    let info ← later[name]?
    needed := needed.insert name info
    for d in info.getUsedConstantsAsSet do todo := todo.push d
    match info with
    | .inductInfo i => todo := todo ++ i.all.toArray
    | .ctorInfo c => todo := todo.push c.induct
    | _ => pure ()
  return needed

def replayEdits (base : IncrementalState) (checked : Array CheckedEdit) (q : Iteration) :
    IO (Option Json) := do
  let some first := checked[0]? | return none
  let mut replaced : NameSet := {}
  for e in checked do
    for n in e.previous do replaced := replaced.insert n
  let mut later : Std.HashMap Name ConstantInfo := {}
  for (name, ci) in base.commandState.env.toKernelEnv.constants.map₂.toList do
    if (first.oldEnv.find? name).isSome || replaced.contains name then continue
    later := later.insert name ci
  let mut roots := q.axioms.map String.toName
  for e in checked do
    if e.index == first.index then continue
    for ci in e.fresh do
      if later.contains ci.name || (first.newEnv.find? ci.name).isSome then return none
      later := later.insert ci.name ci
      roots := roots.push ci.name
  for (name, _) in later.toList do
    if (first.newEnv.find? name).isSome then return none
  let size := later.size
  if !q.allLater then
    if q.axioms.isEmpty then return none
    let some needed := proofDependencies first.newEnv later roots | return none
    later := needed
  for (_, ci) in later.toList do
    if ci.isUnsafe || ci.isPartial || ci.isAxiom then return none
  -- Lean's kernel replay checks candidate values from the new file and
  -- cached terms from the unchanged suffix in dependency order.
  let restored ← first.newEnv.replay later
  let env := Environment.ofKernelEnv restored
  let mut deps := #[]
  for a in q.axioms do
    let n := a.toName
    unless (restored.find? n).isSome do return none
    let (names, _) ← (collectAxioms n : CoreM (Array Name)).toIO
      { fileName := "<replay>", fileMap := default } { env }
    deps := deps.push (a, names.map Name.toString)
  return some <| Json.mkObj [("checked", toJson checked.size), ("replayed", toJson later.size),
    ("suffix", toJson size), ("axioms", toJson deps)]

def iterateProofs (init : Command.State) (base : IncrementalState) (q : Iteration) : IO Json := do
  let unsupported := Json.mkObj [("full", toJson true)]
  if q.changes.isEmpty || q.lanes == 0 then return unsupported
  let entries ← proofStarts init base
  let mut checked := #[]
  let mut i := 0
  while i < q.changes.size do
    let mut tasks := #[]
    for j in [i:min q.changes.size (i + q.lanes)] do
      let edit := q.changes[j]!
      tasks := tasks.push (← IO.asTask (checkEdit entries base edit))
    -- Join the entire group before leaving the build barrier, even on a miss.
    let completed := tasks.map (·.get)
    for item in completed do
      let result ← IO.ofExcept item
      match result with
      | .ok (some e) => checked := checked.push e
      | .ok none => return unsupported
      | .error (message, _) => return Json.mkObj [("failure", toJson (q.changes[i]!.index, message))]
      i := i + 1
  if !q.replay then return Json.mkObj [("checked", toJson checked.size)]
  try
    return (← replayEdits base checked q).getD unsupported
  catch e => return Json.mkObj [("full", toJson true), ("reason", toJson (e.toString.take 450).toString)]

structure StageRequest where
  text : String
  options : Array (String × String)
  out : String
  deriving FromJson

def stageOption (opts : Options) (kv : String × String) : IO Options := do
  let key := kv.1.toName
  if let some decl := (← getOptionDecls).find? key then
    Language.Lean.setOption opts decl key kv.2
  else
    -- Options introduced by the header are checked after imports.
    return opts.set key kv.2

/-- Publish only to the temporary declaration graph. Retain the original parser
    and elaborator snapshots for proof search in exactly this module. -/
def stageModule (ctx : Parser.InputContext) (parser : Parser.ModuleParserState)
    (state : Command.State) (path : String) : IO (IncrementalState × Array Nat) := do
  let snap ← IO.processCommandsIncrementally ctx parser state none
  let mut holes := #[]
  for msg in snap.commandState.messages.toList do
    if msg.severity == .information then continue
    unless msg.severity == .warning && msg.kind == `hasSorry do
      throw <| IO.userError (← msg.toString)
    holes := holes.push msg.pos.line
  let finalOpts := snap.commandState.scopes[0]!.opts
  unless path.isEmpty do
    writeModule (writeIR := !Compiler.compiler.postponeCompile.get finalOpts) snap.commandState.env path
  return (snap, holes)

/-- Index names only. Loading every proof or type would defeat lazy imports. -/
def importedNames (env : Environment) : String := Id.run do
  let mut names := ""
  for md in env.header.moduleData do
    for n in md.constNames do
      if isPrivateName n || n.isInternal then continue
      names := names ++ n.toString (escape := false) ++ "\n"
  return names

def importedSignature? (env : Environment) (n : Name) : MetaM (Option (List (String × Json))) := do
  if isPrivateName n || n.isInternal then return none
  let some ci := env.find? n | return none
  let some idx := env.getModuleIdxFor? n | return none
  let some imp := env.header.modules[idx.toNat]? | return none
  let sig ← Core.withCurrHeartbeats <| Meta.ppExpr ci.type
  return some [("name", toJson (n.toString (escape := false))),
    ("module", toJson imp.module.toString), ("type", toJson (sig.pretty 128))]

/-- Resolve each candidate and any declared replacement against the actual header. -/
def importedSignatures (env : Environment) (queries : Array String) : IO Json := do
  let act : MetaM (Array Json) := do
    let mut rows := #[]
    for q in queries do
      let n := q.toName
      let some fields ← importedSignature? env n | continue
      let mut fields := fields
      if let some entry := Linter.deprecatedAttr.getParam? env n then
        fields := ("deprecated", toJson true) :: fields
        if let some newName := entry.newName? then
          if let some info ← importedSignature? env newName then
            fields := ("replacement", Json.mkObj info) :: fields
      rows := rows.push <| Json.mkObj fields
    return rows
  let ((rows, _), _) ← (act.run {} {}).toIO
    { fileName := "<find>", fileMap := default } { env := env }
  return .arr rows

/-- Describe one input of an elaborated declaration. Paths use Lean's projections.
    Preserve quantifiers. A negation, disjunction or implication is a single
    condition, never evidence for any individual atom under that connective. -/
private partial def inputFacts (project : Name → Bool) (owner : String) (arg : LocalDecl)
    (value? : Option Expr) (ty : Expr) (path : String) (bound : Array Expr)
    (parents : List Name) : MetaM (Array Json × Bool) := do
  let ty := ty.consumeMData
  let describe := fun (n k role : String) => do
    let closed ← Meta.mkForallFVars bound ty
    let text ← Meta.ppExpr closed
    return Json.mkObj [
      ("declaration", toJson owner), ("binder", toJson arg.userName.eraseMacroScopes.toString),
      ("implicit", toJson (!arg.binderInfo.isExplicit)), ("name", toJson n),
      ("kind", toJson k), ("role", toJson role), ("path", toJson path),
      ("type", toJson (text.pretty 140))]
  let prop ← Meta.isProp ty
  if let .forallE name dom body bi := ty then
    -- A premise of a premise is conditional. In particular a proof of P → Q
    -- neither supplies P nor requires an independent proof of Q.
    if !(← Meta.isProp dom) then
      return ← Meta.withLocalDecl name bi dom fun x =>
        inputFacts project owner arg (value?.map (mkApp · x)) (body.instantiate1 x)
          path (bound.push x) parents
  if ty.isAppOfArity ``And 2 then
    let (ls, lp) ← inputFacts project owner arg none ty.appFn!.appArg! (path ++ ".left") bound parents
    let (rs, rp) ← inputFacts project owner arg none ty.appArg! (path ++ ".right") bound parents
    return (ls ++ rs, lp || rp)
  let env ← getEnv
  -- Unfold reducible type aliases only for identifying data structures.
  -- Keep the predicate name and the user's displayed type intact.
  let reduced ← Meta.withTransparency .reducible (Meta.whnf ty)
  let bundle := reduced.getAppFn.constName?.any (fun n => project n && isStructure env n)
  let view := if bundle then reduced else ty
  if let some head := view.getAppFn.constName? then
    if project head then
      if isStructure env head && !parents.contains head then
        if let some value := value? then
          let mut fields := #[]
          let mut hasProof := false
          for field in getStructureFields env head do
            let f ← Meta.mkProjection value field
            let (facts, proofField) ← inputFacts project owner arg (some f) (← Meta.inferType f)
              (path ++ "." ++ field.toString) bound (head :: parents)
            fields := fields ++ facts
            hasProof := hasProof || proofField
          let role := if hasProof || prop then "certificate" else "data"
          let kind := if prop then "proposition" else "structure"
          return (#[← describe head.toString kind role] ++ fields, hasProof || prop)
      if prop then
        return (#[← describe head.toString "proposition" "premise"], true)
  if prop then
    -- Keep the entire formula under the binder's own path. Even a field
    -- expressed only with library symbols may encode a substantive assumption.
    return (#[← describe (owner ++ "." ++ path) "condition" "premise"], true)
  return (#[], false)

/-- Inspect domains only. An occurrence in a result never counts as a requirement. -/
def projectInputs (env : Environment) (modules queries : Array String) : IO Json := do
  let project := Std.HashSet.ofList modules.toList
  let localDecl := fun n => match env.getModuleIdxFor? n with
    | none => true
    | some idx => project.contains env.header.moduleNames[idx]!.toString
  let act : MetaM (Array Json) := do
    let mut rows := #[]
    for q in queries do
      let n := q.toName
      let some ci := env.find? n | throwError "Unknown declaration {q}"
      unless localDecl n do throwError "Expected a project declaration, got {q}"
      let facts ← Core.withCurrHeartbeats <| Meta.forallTelescope ci.type fun xs _ => do
        let mut facts := #[]
        for x in xs do
          let d ← x.fvarId!.getDecl
          let (inputs, _) ← inputFacts localDecl q d (some x) d.type d.userName.eraseMacroScopes.toString #[] []
          facts := facts ++ inputs
        return facts
      rows := rows ++ facts
    return rows
  let ((rows, _), _) ← (act.run {} {}).toIO
    {fileName := "<inputs>", fileMap := default} {env := env}
  return .arr rows

unsafe def main (args : List String) : IO Unit := do
  let [action, dir, marker] := args | throw (IO.userError "Launch via engine.py")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let stdin ← IO.getStdin
  let first ← stdin.getLine
  let request ← IO.ofExcept <| Json.parse first
  let stage? ← if action == "stage" then
    some <$> IO.ofExcept (fromJson? (α := StageRequest) request) else pure none
  let input ← match stage? with
    | some q => pure q.text
    | none => IO.ofExcept (fromJson? (α := String) request)
  let ctx := Parser.mkInputContext input "<stdin>"
  let (head, parser, msgs) ← Parser.parseHeader ctx
  let opts ← match stage? with
    | some q => do
      let opts ← q.options.foldlM stageOption (Elab.async.set {} true)
      pure <| (opts.setBool `warningAsError false).setBool `warn.sorry true
    -- Preserve diagnostic severity. 'messages' still requires zero warnings for success.
    | none => pure <| (Elab.async.set {} true).setBool `warningAsError false
  let mainModule := if stage?.isSome then dir.toName else `LeanSprintSession
  -- A worker owns exactly one header until process exit.
  let started ← IO.monoMsNow
  -- The portable worker runs under lean --run without Windows image support.
  let cutoff ← if action == "import" || stage?.isSome then pure 0 else beforeImport
  let loaded ← if action == "load" && !msgs.hasErrors then
      restoreImports dir (head.raw.reprint.getD "") opts
    else pure none
  let (env, log) ← match loaded with
    | some image => pure (image.env, msgs)
    | none => processHeader head opts msgs ctx (mainModule := mainModule) (leakEnv := true)
  let elapsed := (← IO.monoMsNow) - started
  let (ready, detail) ← messages log
  let opts ← if stage?.isSome then Language.Lean.reparseOptions opts else pure opts
  let state := Command.mkState env log opts
  let mut slots : Std.HashMap Nat IncrementalState := {}
  let mut holes := #[]
  if ready then
    if let some q := stage? then
      try
        let (snap, lines) ← stageModule ctx parser state q.out
        slots := slots.insert 0 snap
        holes := lines
      catch e =>
        respond marker <| Json.mkObj [("ready", toJson false), ("output", toJson e.toString)]
        return
  let mut stored := loaded.bind (·.snapshot?)
  if ready && action == "capture" then
    let (_, parser, _) ← Parser.parseHeader ctx
    let checked ← IO.processCommandsIncrementally ctx parser state none
    let (valid, errors) ← messages checked.commandState.messages
    unless valid do
      respond marker <| Json.mkObj [("ready", toJson false), ("output", toJson errors)]
      return
    stored := some (← compactSnapshot checked)
  if ready && (action == "save" || action == "capture") then
    prepareImports cutoff dir env (head.raw.reprint.getD "") stored
  respond marker <| Json.mkObj [
    ("ready", toJson ready), ("output", toJson detail), ("import_ms", toJson elapsed),
    ("restored", toJson loaded.isSome), ("resuming", toJson stored.isSome), ("holes", toJson holes),
    ("canCapture", toJson (cutoff != 0 && (loaded.isNone || stored.isSome))),
    ("modules", toJson env.header.moduleData.size), ("regions", toJson env.header.regions.size)]
  unless ready do return
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let msg ← IO.ofExcept (Json.parse line)
    if let .obj _ := msg then
      try
        if (msg.getObjVal? "importedNames").isOk then
          respond marker (toJson (importedNames env))
        else if let .ok qs := msg.getObjValAs? (Array String) "signatures" then
          respond marker (← importedSignatures env qs)
        else if let .ok idx := msg.getObjValAs? Nat "inputsSlot" then
          let some s := slots[idx]? | throw <| IO.userError "Missing snapshot"
          let mods ← IO.ofExcept <| msg.getObjValAs? (Array String) "modules"
          let qs ← IO.ofExcept <| msg.getObjValAs? (Array String) "queries"
          respond marker (← projectInputs s.commandState.env mods qs)
        else if let .ok idx := msg.getObjValAs? Nat "persistSlot" then
          if cutoff == 0 || (loaded.isSome && stored.isNone) then
            throw <| IO.userError "No original dependency regions"
          let path ← IO.ofExcept <| msg.getObjValAs? String "directory"
          let reserved ← IO.ofExcept <| msg.getObjValAs? Nat "reserved"
          let some s := slots[idx]? | throw <| IO.userError "Missing live proof state"
          let (valid, errors) ← messages s.commandState.messages
          unless valid do throw <| IO.userError errors
          let snap ← compactSnapshot s
          prepareImports cutoff path env (head.raw.reprint.getD "") (some snap)
          stored := some snap
          slots := slots.insert reserved snap
          respond marker (toJson true)
        else if let .ok idx := msg.getObjValAs? Nat "checkpointSlot" then
          let some s := stored | throw <| IO.userError "Missing proof checkpoint"
          slots := slots.insert idx s
          respond marker (toJson s.inputCtx.fileMap.source)
        else if let .ok idx := msg.getObjValAs? Nat "indexSlot" then
          let some s := slots[idx]? | throw <| IO.userError "Missing snapshot"
          respond marker (proofRanges s)
        else if let .ok idx := msg.getObjValAs? Nat "verifyAgainst" then
          let i ← IO.ofExcept <| msg.getObjValAs? Nat "slot"
          let edits ← IO.ofExcept <| msg.getObjValAs? (Array (Nat × Nat)) "proofBytes"
          let some base := slots[idx]? | throw <| IO.userError "Missing reference"
          let some checked := slots[i]? | throw <| IO.userError "Missing preflight"
          respond marker (toJson (← validateBatch state base checked edits))
        else if (msg.getObjVal? "merge").isOk then
          let q ← IO.ofExcept (fromJson? (α := MergeRequest) msg)
          let some s := slots[q.slot]? | throw <| IO.userError "Missing snapshot"
          respond marker (← chooseBodies state s q)
        else if (msg.getObjVal? "changes").isOk then
          let q ← IO.ofExcept (fromJson? (α := Iteration) msg)
          let some s := slots[q.slot]? | throw <| IO.userError "Missing snapshot"
          respond marker (← iterateProofs state s q)
        else if (msg.getObjVal? "firstLine").isOk then
          let q ← IO.ofExcept (fromJson? (α := SolveRequest) msg)
          let some s := slots[q.slot]? | throw <| IO.userError "Missing snapshot"
          if (msg.getObjVal? "isolate").isOk then
            let drafts ← IO.ofExcept <| msg.getObjValAs? (Array LocalDraft) "isolate"
            respond marker (← solveLocal state s q drafts)
          else
            respond marker (← solveSites (collectSites env s q) q)
        else
          let q ← IO.ofExcept (fromJson? (α := Probe) msg)
          let some s := slots[q.slot]? | throw <| IO.userError "Missing snapshot"
          respond marker (← probe state s q)
      catch e =>
        respond marker (Json.mkObj [("error", toJson e.toString)])
      continue
    let reqs ← IO.ofExcept (fromJson? (α := Array Request) msg)
    let mut pending := #[]
    for r in reqs do
      let old := slots[r.parent]? <|> stored
      let task ← IO.asTask (handle r (head.raw.reprint.getD "") state old)
      pending := pending.push task
    let mut results := #[]
    for task in pending do
      let (result, next) ← IO.ofExcept task.get
      results := results.push result
      if let some s := next then
        slots := slots.insert result.slot s
      else
        slots := slots.erase result.slot
    respond marker <| toJson results
