-- Included in the pinned Lean.Environment module, after finalizeImport.
-- The ordinary import path keeps the original declaration and symbol names.
-- The build coordinator gives this compiler group a private, short-lived directory.
-- Only an exact prefix of the mapped package files is eligible. Every project
-- declaration still passes through Lean's normal duplicate and subsumption checks.

private structure ImportTables where
  indices : Std.HashMap Name ModuleIdx
  internal : Std.HashMap Name ConstantInfo
  external : Std.HashMap Name ConstantInfo

-- A nonzero offset identifies one original file inside this build's read-only pack.
@[extern "leansprint_region_offset"]
private opaque regionOffset (r : @& CompactedRegion) : UInt64

private def putOffset (key : ByteArray) (offset : UInt64) : ByteArray := Id.run do
  let mut out := key
  for i in [:8] do out := out.push (offset >>> (i.toUInt64 * 8)).toUInt8
  return out

private def importTables (modules : Array ImportedModule) (isModule loadIRSig : Bool)
    (privateN extraN publicN : Nat) (empty : ImportTables)
    (build : ImportTables → Nat → Nat → IO ImportTables) : IO ImportTables := do
  let some folder ← IO.getEnv "LEANSPRINT_TABLES" | return ← build empty 0 modules.size
  -- Preserve the capacity and hence the iteration order of all three hash maps.
  -- This is numBucketsForCapacity from the pinned Std.DHashMap implementation.
  let buckets := fun (n : Nat) => (n * 4 / 3).nextPowerOfTwo
  let mut key := s!"{isModule}/{loadIRSig}/{buckets (privateN+extraN)}/{buckets privateN}/{buckets publicN}/".toUTF8
  let mut deps := #[]
  let mut count := 0
  for m in modules do
    let parts := m.parts.map (·.2) ++ m.irParts.map (·.2)
    let offsets := parts.map regionOffset
    if offsets.isEmpty || offsets.any (fun x => x == 0) then break
    for flag in [m.isExported, m.hasData, m.importAll] do key := key.push (if flag then 1 else 0)
    key := key.push m.parts.size.toUInt8 |>.push m.irParts.size.toUInt8
    for offset in offsets do key := putOffset key offset
    for r in parts do deps := deps.push r
    count := count + 1
  if count < 1024 then return ← build empty 0 modules.size
  let path := System.FilePath.mk folder / toString (hash key)
  let ready := path / "ready"
  if ← ready.pathExists then
    -- Compare the complete sequence before deserializing any dependent pointers.
    unless (← IO.FS.readBinFile (ready / "key")) == key do return ← build empty 0 modules.size
    let (tables, _) ← unsafe CompactedRegion.read (α := ImportTables) (ready / "index") deps
    return ← build tables count modules.size
  -- Avoid paying to save a collection used by a single compile. One winner
  -- builds the prefix. Other processes can continue while the winner publishes.
  for stage in [path, path / "building"] do
    try
      IO.FS.createDir stage
      if stage == path then return ← build empty 0 modules.size
    catch e =>
      unless e matches .alreadyExists .. do throw e
      if stage != path then return ← build empty 0 modules.size
  let tables ← build empty 0 count
  let tmp := path / "building"
  let _ ← unsafe CompactedRegion.save (tmp / "index") `_leansprintTables tables deps none
  IO.FS.writeBinFile (tmp / "key") key
  IO.FS.rename tmp ready
  build tables count modules.size
