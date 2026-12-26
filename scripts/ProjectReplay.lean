import Lean.Replay
import Lean.Data.Json

/- Read local declarations as data. The base environment imports external
   packages only. Every safe local definition, theorem, constructor and
   recursor goes through the unmodified Lean.Kernel.Environment.replay. -/
open Lean

namespace ProjectReplay

abbrev Library := Std.HashMap Name ModuleData

def readModule (file : System.FilePath) : IO ModuleData := do
  let mut files := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let path := level.adjustFileName file
    if ← path.pathExists then files := files.push path
  let parts ← readModuleDataParts files
  let some (md, _) := parts.back? | throw <| IO.userError s!"Empty module {file}"
  if md.constNames.size != md.constants.size then
    throw <| IO.userError s!"Incomplete declaration table in {file}"
  -- Compact regions stay live until this short-lived process exits.
  Runtime.forget parts
  return md

structure Dependencies where
  visiting : NameSet := {}
  done : NameSet := {}
  packages : NameSet := {}
  order : Array Name := #[]

partial def visit (lib : Library) (mod : Name) : StateT Dependencies IO Unit := do
  if (← get).done.contains mod then return
  if (← get).visiting.contains mod then throw <| IO.userError s!"Import cycle at {mod}"
  let some md := lib[mod]? | throw <| IO.userError s!"Missing local module {mod}"
  modify fun s => { s with visiting := s.visiting.insert mod }
  for imp in md.imports do
    if lib.contains imp.module then
      visit lib imp.module
    else
      modify fun s => { s with packages := s.packages.insert imp.module }
  modify fun s => { s with
    visiting := s.visiting.erase mod
    done := s.done.insert mod
    order := s.order.push mod }

abbrev Infos := Std.HashMap Name ConstantInfo

def replayChecked (base : Kernel.Environment) (batch : Infos) : IO Kernel.Environment := do
  let checked ← base.replay batch
  for (n, _) in batch do
    if (checked.find? n).isNone then throw <| IO.userError s!"Missing replayed declaration {n}"
  return checked

def verifyBranch (base : Kernel.Environment) (batch : Infos) : IO Nat := do
  let _ ← replayChecked base batch
  return batch.size

/- Exact dependency links decide legality. Compact sets of declaration indices
   estimate which terminal proofs have most of their prerequisites in common. -/
structure Masks where
  ones : Nat
  twos : Nat
  fours : Nat
  bytes : Nat

def Masks.make (size : Nat) : Masks :=
  let wide := (1 <<< ((size+15)/16*16)) - 1
  ⟨wide/3, wide/5, wide/17, wide/257⟩

def Masks.count (m : Masks) (bits : Nat) : Nat :=
  -- Each 16-bit lane sums its own bits. Modulo 2^16 - 1 then adds
  -- the lanes, with at most 32768 set bits across all lanes.
  let a := bits - ((bits >>> 1) &&& m.ones)
  let b := (a &&& m.twos) + ((a >>> 2) &&& m.twos)
  let c := (b + (b >>> 4)) &&& m.fours
  let d := (c + (c >>> 8)) &&& m.bytes
  d % 65535

def clusters (pieces : Array (Array Name)) (links : Std.HashMap Name (Array Name))
    (users : Std.HashSet Name) (shared : Array (Name × Nat)) : Array (Name × Nat) := Id.run do
  let mut fixed : Std.HashSet Name := {}
  let mut stack := shared.map (·.1)
  while let some n := stack.back? do
    stack := stack.pop
    if fixed.contains n then continue
    fixed := fixed.insert n
    stack := stack ++ links[n]!
  let step := max 1 ((links.size + 32767) / 32768)
  let mask := Masks.make ((links.size + step - 1) / step)
  let mut reach : Std.HashMap Name Nat := {}
  let mut terminals : Array (Name × Nat × Nat) := #[]
  for piece in pieces do
    for n in piece do
      let bit := if fixed.contains n then 0 else 1 <<< (reach.size / step)
      reach := reach.insert n bit
    -- Dependencies from previous modules are closed. Iterate only inside
    -- this module, including references between mutually defined constants.
    let mut changed := true
    while changed do
      changed := false
      for n in piece do
        let bits := reach[n]!
        if bits == 0 then continue
        let mut next := bits
        for d in links[n]! do next := next ||| reach[d]!
        if next != bits then
          reach := reach.insert n next
          changed := true
    for n in piece do
      if !users.contains n && !fixed.contains n then
        let bits := reach[n]!
        terminals := terminals.push (n, bits, mask.count bits)
  -- Start up to four groups using the largest uncovered dependency sets.
  -- Assign the remaining proofs to the group with the greatest overlap.
  let mut groups := #[]
  let mut selected : Std.HashSet Name := {}
  let mut covered := 0
  let mut result := shared
  for _ in [:4] do
    let mut best := 0
    let mut chosen := (Name.anonymous, 0, 0)
    for row in terminals do
      let score := row.2.2 - mask.count (row.2.1 &&& covered)
      if score > best then
        chosen := row
        best := score
    if best == 0 then break
    let (n, bits, weight) := chosen
    groups := groups.push (bits, weight)
    covered := covered ||| bits
    selected := selected.insert n
    result := result.push (n, groups.size)
  for (n, bits, _) in terminals.qsort (fun a b => a.2.2 > b.2.2) do
    if selected.contains n then continue
    let mut best := 0
    let mut score := 0
    for i in [:groups.size] do
      let v := mask.count (groups[i]!.1 &&& bits)
      if v > score || (v == score && groups[i]!.2 < groups[best]!.2) then
        best := i
        score := v
    let more := bits ||| groups[best]!.1
    groups := groups.set! best (more, mask.count more)
    result := result.push (n, best + 1)
  return result

def externalAxioms (env : Kernel.Environment) (external : Std.HashSet Name) (localAxioms : NameSet) :
    IO (NameSet × Nat) := do
  let mut axioms := localAxioms
  let mut seen : Std.HashSet Name := {}
  let mut roots := external.toArray
  while let some n := roots.back? do
    roots := roots.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| IO.userError s!"Unknown dependency {n}"
    if ci.isAxiom then axioms := axioms.insert n
    for d in ci.getUsedConstantsAsSet do
      if !seen.contains d then roots := roots.push d
  return (axioms, seen.size)

def check (lib : Library) (targets : Array String) (start : Nat) : IO Unit := do
  let (_, deps) ← (targets.forM fun t => visit lib t.toName).run {}
  if deps.order.size != lib.size then
    throw <| IO.userError "Local modules outside the requested import closure"
  let imports := deps.packages.toList.toArray.map fun mod => { module := mod : Import }
  let before ← IO.monoMsNow
  IO.eprintln s!"Replay graph: {lib.size} modules, {imports.size} external imports"
  let base ← importModules imports {} (leakEnv := true) (loadExts := false)
  for m in base.header.modules do
    if lib.contains m.module then throw <| IO.userError s!"Local import in the base environment: {m.module}"
  let ready ← IO.monoMsNow
  let env := base.toKernelEnv
  -- Identify duplicate generated theorems before partitioning. Recheck each
  -- under a fresh name, keeping all type information and the original proof.
  let mut fresh : Infos := {}
  let mut theorems := 0
  let mut duplicate := 0
  let mut skipped : Array String := #[]
  let mut pieces : Array (Array Name) := #[]
  let mut owner : Std.HashMap Name Nat := {}
  for mod in deps.order, i in 0...* do
    let some md := lib[mod]? | throw <| IO.userError s!"Missing data for {mod}"
    let mut own := #[]
    let mut localNames : NameSet := {}
    for n in md.constNames, ci in md.constants do
      if n != ci.name || localNames.contains n then throw <| IO.userError s!"Declaration table mismatch: {n}"
      localNames := localNames.insert n
      if ci.isUnsafe || ci.isPartial then
        if ci.isAxiom || ci.isTheorem then throw <| IO.userError s!"Unsupported logical declaration: {n}"
        skipped := skipped.push n.toString
        continue
      if ci.isTheorem then theorems := theorems + 1
      let mut item := ci
      if let some old := fresh[n]? <|> env.find? n then
        let .thmInfo t := ci | throw <| IO.userError s!"Conflicting declaration: {mod} {n}"
        if !old.isTheorem || old.type != t.type || old.levelParams != t.levelParams ||
            t.value.getUsedConstantsAsSet.contains n then
          throw <| IO.userError s!"Conflicting theorem: {mod} {n}"
        let alias := Name.num (Name.str .anonymous "_leansprint_replay") duplicate
        if (env.find? alias).isSome || fresh.contains alias then
          throw <| IO.userError "Replay name collision"
        item := .thmInfo { t with name := alias, all := [alias] }
        duplicate := duplicate + 1
      let key := item.name
      owner := owner.insert key i
      fresh := fresh.insert key item
      own := own.push key
    pieces := pieces.push own
  -- Each local declaration is itself an audit root. Traverse its dependencies
  -- once for scheduling and for the subsequent walk of the external library.
  let mut links : Std.HashMap Name (Array Name) := {}
  let mut users : Std.HashSet Name := {}
  let mut todo : Array (Name × Nat) := #[]
  let mut external : Std.HashSet Name := {}
  let mut axioms : NameSet := {}
  for (n, ci) in fresh do
    if ci.isAxiom then axioms := axioms.insert n
    match ci with
    | .thmInfo _ | .defnInfo _ | .opaqueInfo _ => pure ()
    | _ => todo := todo.push (n, 0)
    let mut parents := #[]
    for d in ci.getUsedConstantsAsSet do
      if let some j := owner[d]? then
        if j > owner[n]! then throw <| IO.userError s!"Later reference in {n} to {d}"
        parents := parents.push d
        users := users.insert d
      else
        external := external.insert d
    links := links.insert n parents
  let audit ← IO.asTask (externalAxioms env external axioms)
  todo := clusters pieces links users todo
  -- Color terminal declarations, then work backwards. Shared dependencies,
  -- inductive blocks and their prerequisites go into the common environment.
  -- A second pass accounts for any remaining components with no sink.
  let mut assignment : Std.HashMap Name Nat := {}
  for round in [:2] do
    if round == 1 then
      for (n, _) in fresh do
        if !assignment.contains n then todo := todo.push (n, 0)
    while let some (n, g) := todo.back? do
      todo := todo.pop
      let mut chosen := g
      if let some other := assignment[n]? then
        if other == g || other == 0 then continue
        chosen := 0
      assignment := assignment.insert n chosen
      for parent in links[n]! do
        todo := todo.push (parent, chosen)
  let mut batches := #[]
  let mut buckets : Std.HashMap Nat Infos := {}
  let mut starts : Std.HashMap Nat Nat := {}
  for piece in pieces do
    let mut batch : Infos := {}
    for n in piece do
      let g := assignment[n]!
      if g == 0 then
        batch := batch.insert n fresh[n]!
      else
        let more := buckets.getD g {}
        buckets := buckets.insert g (more.insert n fresh[n]!)
        let mut before := starts.getD g 0
        for d in links[n]! do
          if assignment[d]! == 0 then before := max before (owner[d]!+1)
          else if assignment[d]! != g then throw <| IO.userError s!"Invalid partition at {n}"
        starts := starts.insert g before
    batches := batches.push batch
  -- Only fork from an immutable upstream-checked prefix that already contains
  -- every shared prerequisite. No worker imports any other worker's results.
  let mut schedule : Std.HashMap Nat (Array Infos) := {}
  for (g, batch) in buckets do
    let atIdx := starts[g]!
    schedule := schedule.insert atIdx ((schedule.getD atIdx #[]).push batch)
  let sliced ← IO.monoMsNow
  let mut kernel := env
  let mut tasks := #[]
  let mut common := 0
  for i in [:batches.size+1] do
    for branch in schedule.getD i #[] do
      tasks := tasks.push (← IO.asTask (verifyBranch kernel branch))
    if let some batch := batches[i]? then
      if !batch.isEmpty then
        kernel ← replayChecked kernel batch
        common := common + batch.size
  let joined ← IO.monoMsNow
  let mut checked := common
  for answer in tasks.map (·.get) do checked := checked + (← IO.ofExcept answer)
  if checked != fresh.size then throw <| IO.userError "Incomplete partition"
  let replayed ← IO.monoMsNow
  let (foundAxioms, other) ← IO.ofExcept audit.get
  let finish ← IO.monoMsNow
  IO.println <| (Json.mkObj [
    ("modules", toJson deps.order.size), ("checked", toJson checked),
    ("theorems", toJson theorems), ("duplicates", toJson duplicate),
    ("skipped", toJson skipped), ("dependencies", toJson (other+fresh.size)),
    ("axioms", toJson (foundAxioms.toList.map (·.toString))),
    ("read_ms", toJson (before-start)), ("import_ms", toJson (ready-before)),
    ("replay_ms", toJson (replayed-ready)), ("common", toJson common),
    ("branches", toJson tasks.size), ("plan_ms", toJson (sliced-ready)),
    ("shared_pass_ms", toJson (joined-sliced)), ("join_ms", toJson (replayed-joined)),
    ("audit_ms", toJson (finish-replayed))
  ]).compress

end ProjectReplay

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let line ← (← IO.getStdin).getLine
  let (files, targets) ← IO.ofExcept <|
    (Json.parse line).bind (fromJson? (α := Array (String × String) × Array String))
  if targets.isEmpty then throw <| IO.userError "Expected at least one root"
  let start ← IO.monoMsNow
  let mut lib : ProjectReplay.Library := {}
  for (m, file) in files do
    if lib.contains m.toName then throw <| IO.userError s!"Repeated module {m}"
    lib := lib.insert m.toName (← ProjectReplay.readModule file)
  ProjectReplay.check lib targets start
