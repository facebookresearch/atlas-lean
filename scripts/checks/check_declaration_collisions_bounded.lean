/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Lean

/-!
The declaration-collision check in bounded memory, for pull requests and merge groups.

    lake env lean --run scripts/checks/check_declaration_collisions_bounded.lean names LIST
    lake env lean --run scripts/checks/check_declaration_collisions_bounded.lean chunk PART DIR
    lake env lean --run scripts/checks/check_declaration_collisions_bounded.lean final LIST DIR

`LIST` names the modules one per line, `PART` names a part of them, and `DIR` holds the
records the parts write. `scripts/checks/check_declaration_collisions.sh` runs these three steps
on pull requests and merge groups. On every other run (pushes to main, the RE gate, local runs)
it runs `scripts/checks/check_declaration_collisions.lean`, which imports every listed module
into one environment. That import maps every compiled file of every module at once: 27.5 GB at
its peak in December 2026, more than a 16 GB runner holds.

This check reaches that import's verdict on the two failures it exists to find:
* a name that two modules declare and that Lean does not accept as one declaration
  (`subsumesInfo` in `finalizeImport`);
* initializers that fail when they run together, such as two that register one option.

`names` refuses the module paths that are not Lean identifiers, as the one-environment check
does. `chunk` imports one part of the list (the script splits it into parts of
`ATLAS_COLLISIONS_CHUNK` modules, 1,024 by default, the compiled audit's group size) as the
one-environment check imports everything: private declarations loaded and initializers run. The
part must load. `chunk` then records, for every compiled module the part loads, the hash of each
name the module itself declares (its own compiled data, as loaded) and whether it has
initializers, unless an earlier part recorded at least as many of its names. A part that
imports a module directly loads its private part as well; a part that only reaches it through
other modules may load less. Recording a module again whenever a part loads more of it makes
the records hold, for every module, the names at the most any import loads of it, which is
what the one-environment import loads, however the list is split. `final` reads those records.
A name hash that two modules declare makes both modules candidates; one import of the
candidates and of every module with initializers, in the order the one-environment check loads
them, lets Lean decide each shared name and run every initializer together. Two names that
only share a hash make their modules candidates too, and that import clears them. A name that
two modules declare as the same theorem (one type, universe parameters and mutual block, as
the hashes the records carry say), as auxiliary theorems often are, makes no candidates: Lean
accepts it twice (`subsumesInfo`).

Not covered on these runs: a conflict that only the import functions of environment extensions
report, between modules in different parts that share no name and have no initializers; and two
theorems of one name whose types differ but hash alike. The one-environment check finds them
on pushes to main and in the RE gate.
-/

open Lean

/-- The advice the one-environment check gives when two modules declare one name. -/
def collisionAdvice : String :=
  "If two modules declare one name, keep one declaration: import its module \
  where the other is used, and delete the copy (or rename one). A declaration that \
  only its own test file uses, such as an `exactSource` restatement, can be `private` \
  instead. The compiled audit imports its inventory in groups, where such a collision \
  can make it split a group; the wiki's dependency dump imports every v2 module."

/-- The modules `listFile` names, one per line, or `none` when it names none. -/
def readModules (listFile : String) : IO (Option (Array String)) := do
  let lines := (← IO.FS.lines listFile).filter (· ≠ "")
  if lines.isEmpty then
    IO.eprintln s!"FAIL [declaration collisions]: {listFile} names no module"
    return none
  return some lines

/-- Refuse module paths that are not Lean identifiers, as the one-environment check does. -/
def checkNames (listFile : String) : IO UInt32 := do
  let some lines ← readModules listFile | return 2
  -- Lake names a module after its file path, one component per directory and file.
  -- Lean tools, the dependency dump among them, read a module name as an identifier;
  -- a path component that is not an identifier (`A-B`, `«A»`) is read as another
  -- module, or as none.
  let fromPath (module : String) : Name := (module.splitOn ".").foldl Name.mkStr .anonymous
  let misnamed := lines.filter fun module => module.toName != fromPath module
  -- A module's file is in its library's folder (lakefile.toml's srcDir): library/<library>,
  -- or library/tests/<library> for a test library.
  let sourcePath (module : String) : String :=
    let root := (module.splitOn ".").headD ""
    let folder := if root == "Publications" then "publications/"
      else if root == "VerifiedSoftware" then "verified-software/"
      else if root.endsWith "Test" then "library/tests/" else "library/"
    s!"{folder}{module.replace "." "/"}.lean"
  for module in misnamed do
    IO.eprintln s!"FAIL [declaration collisions]: {sourcePath module}: \
      every directory and file name of a module must be a Lean identifier; rename it."
  return if misnamed.isEmpty then 0 else 1

/-- Import `names` into one environment, in this order, as the one-environment check does
(private declarations loaded; the caller enables initializers), or report why they do not
load together. -/
def importTogether (names : Array Name) : IO (Option Environment) := do
  try
    let env ← importModules (names.map fun module => { module, importAll := true }) {}
      (trustLevel := 1024) (loadExts := true)
    return some env
  catch error =>
    let message := toString error
    IO.eprintln s!"FAIL [declaration collisions]: could not import the modules together: \
      {message}"
    -- Lean reports the first name it refuses as
    -- "import A failed, environment already contains 'X' from B".
    if (message.splitOn "environment already contains '").length > 1 then
      IO.eprintln collisionAdvice
    return none

/-- The most names a record of each module holds, over the `.mods` files earlier parts wrote. -/
def recordedCounts (dir : System.FilePath) : IO (Std.HashMap String Nat) := do
  let mut counts : Std.HashMap String Nat := {}
  for entry in (← dir.readDir) do
    if entry.path.extension == some "mods" then
      for line in (← IO.FS.lines entry.path) do
        match line.splitOn "\t" with
        | [module, _, count] =>
          let some count := count.toNat?
            | throw <| IO.userError s!"{entry.path}: malformed line: {line}"
          if count > counts.getD module 0 || !counts.contains module then
            counts := counts.insert module count
        | _ => throw <| IO.userError s!"{entry.path}: malformed line: {line}"
  return counts

/-- Import one part of the list, then record each compiled module it loads (`PART.mods`: module,
tab, 1 or 0 for initializers, tab, the number of its names; `PART.idx`: the module's line in
`PART.mods`, tab, the hash of one of its names), unless an earlier part recorded at least as
many of its names. A module's names are the declarations of its own compiled data, as this part
loads it, so they do not depend on the other modules the part loads. -/
def recordPart (partFile indexDir : String) : IO UInt32 := do
  let some lines ← readModules partFile | return 2
  let dir : System.FilePath := indexDir
  let counts ← recordedCounts dir
  initSearchPath (← findSysroot)
  -- Run the modules' initializers and environment extensions, as `lean` does on import.
  unsafe enableInitializersExecution
  let some env ← importTogether (lines.map String.toName) | return 1
  let stem := (System.FilePath.mk partFile).fileName.getD "part"
  let hashes ← IO.FS.Handle.mk (dir / s!"{stem}.idx") .write
  let records ← IO.FS.Handle.mk (dir / s!"{stem}.mods") .write
  let mut recorded := 0
  let mut names := 0
  for i in [0:env.header.moduleNames.size] do
    let module := toString env.header.moduleNames[i]!
    let some data := env.header.moduleData[i]?
      | throw <| IO.userError s!"no compiled data for {module}"
    let own := data.constNames
    if let some count := counts.get? module then
      if own.size ≤ count then continue
    let mut initializers := false
    for j in [0:own.size] do
      let name := own[j]!
      -- Lean accepts a theorem that two modules declare with one type, universe parameters
      -- and mutual block (`subsumesInfo`), as auxiliary theorems are; the record carries a hash
      -- of those so that `final` can leave such pairs out. Any other declaration gets 0.
      let key : UInt64 := match data.constants[j]? with
        | some (.thmInfo t) =>
          let key := mixHash (mixHash t.type.hash (hash t.levelParams)) (hash t.all)
          if key == 0 then 1 else key
        | _ => 0
      hashes.putStrLn s!"{recorded}\t{name.hash}\t{key}"
      -- Importing runs only `initialize` (`[init]`) declarations; `builtin_initialize` ones run
      -- when the `lean` binary that holds them starts.
      if !initializers &&
          (isIOUnitRegularInitFn env name || (getRegularInitFnNameFor? env name).isSome) then
        initializers := true
    records.putStrLn s!"{module}\t{if initializers then "1" else "0"}\t{own.size}"
    recorded := recorded + 1
    names := names + own.size
  hashes.flush
  records.flush
  IO.println s!"part {stem}: {lines.size} modules load together; {recorded} compiled modules \
    recorded, {names} names"
  return 0

/-- Read every part's records; import the modules that share a name hash and those with
initializers together, in the order the one-environment check loads them. With `summary`, also
write, for every compiled module, the number of distinct name hashes recorded for it and two
digests of them (their sum and their exclusive or), one module per line in name order. -/
def checkRecords (listFile indexDir : String) (summary : Option String) : IO UInt32 := do
  let some lines ← readModules listFile | return 2
  let dir : System.FilePath := indexDir
  -- `split` numbers the parts with fixed-width suffixes, so name order is list order.
  let parts := (((← dir.readDir).filter (·.path.extension == some "mods")).map (·.path)).qsort
    (fun a b => a.toString < b.toString)
  -- Compiled modules in the order the parts first load them, which is the order the
  -- one-environment check loads them in.
  let mut modules : Array String := #[]
  let mut index : Std.HashMap String Nat := {}
  let mut withInit : Array Bool := #[]
  let mut owner : Std.HashMap UInt64 (Nat × UInt64) := {}
  let mut candidates : Std.HashSet Nat := {}
  let mut identical := 0
  let mut pairs : Std.HashSet (Nat × UInt64) := {}
  for part in parts do
    -- A record line's module, as an index into `modules`.
    let mut recordModule : Array Nat := #[]
    for line in (← IO.FS.lines part) do
      match line.splitOn "\t" with
      | [module, flag, _] =>
        match index.get? module with
        | some i =>
          recordModule := recordModule.push i
          if flag == "1" then
            withInit := withInit.set! i true
        | none =>
          index := index.insert module modules.size
          recordModule := recordModule.push modules.size
          modules := modules.push module
          withInit := withInit.push (flag == "1")
      | _ => throw <| IO.userError s!"{part}: malformed line: {line}"
    let hashes ← IO.FS.Handle.mk (part.withExtension "idx") .read
    repeat
      let line ← hashes.getLine
      if line.isEmpty then break
      match (line.dropEndWhile (· == '\n')).toString.splitOn "\t" with
      | [pos, hash, info] =>
        let some pos := pos.toNat? | throw <| IO.userError s!"{part}: malformed line: {line}"
        let some hash := hash.toNat? | throw <| IO.userError s!"{part}: malformed line: {line}"
        let some info := info.toNat? | throw <| IO.userError s!"{part}: malformed line: {line}"
        let some module := recordModule[pos]?
          | throw <| IO.userError s!"{part}: malformed line: {line}"
        let key := hash.toUInt64
        let info := info.toUInt64
        if summary.isSome then
          pairs := pairs.insert (module, key)
        match owner.get? key with
        | some (first, firstInfo) =>
          if first != module then
            if info != 0 && info == firstInfo then
              -- One theorem, as Lean accepts it twice.
              identical := identical + 1
            else
              candidates := (candidates.insert first).insert module
        | none => owner := owner.insert key (module, info)
      | _ => throw <| IO.userError s!"{part}: malformed line: {line}"
  if let some summary := summary then
    let mut count : Array Nat := modules.map fun _ => 0
    let mut sum : Array UInt64 := modules.map fun _ => 0
    let mut xor : Array UInt64 := modules.map fun _ => 0
    for (module, key) in pairs do
      count := count.set! module (count[module]! + 1)
      sum := sum.set! module (sum[module]! + key)
      xor := xor.set! module (xor[module]! ^^^ key)
    let order := (Array.range modules.size).qsort (fun a b => modules[a]! < modules[b]!)
    let out ← IO.FS.Handle.mk summary .write
    for i in order do
      out.putStrLn s!"{modules[i]!}\t{count[i]!}\t{sum[i]!}\t{xor[i]!}"
    out.flush
  -- Every listed module must have been recorded by the part that imported it.
  let missing := lines.filter fun module => !index.contains module
  for module in missing do
    IO.eprintln s!"FAIL [declaration collisions]: {module} is listed but no part recorded it"
  unless missing.isEmpty do
    return 1
  let chosen := (Array.range modules.size).filter fun i => withInit[i]! || candidates.contains i
  let initialized := (withInit.filter id).size
  if chosen.isEmpty then
    IO.println s!"ok [declaration collisions]: {lines.size} listed modules, in parts: of the \
      {modules.size} compiled modules they load ({owner.size} names), no two declare one name \
      but {identical} times one theorem, and none has initializers."
    return 0
  initSearchPath (← findSysroot)
  -- Run the modules' initializers and environment extensions, as `lean` does on import.
  unsafe enableInitializersExecution
  let some _ ← importTogether (chosen.map fun i => modules[i]!.toName) | return 1
  IO.println s!"ok [declaration collisions]: {lines.size} listed modules, in parts: of the \
    {modules.size} compiled modules they load ({owner.size} names; {identical} times one theorem \
    declared again), the {candidates.size} that share another name hash and the {initialized} \
    with initializers import together."
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["names", listFile] => checkNames listFile
  | ["chunk", partFile, indexDir] => recordPart partFile indexDir
  | ["final", listFile, indexDir] => checkRecords listFile indexDir none
  | ["final", listFile, indexDir, summary] => checkRecords listFile indexDir (some summary)
  | _ =>
    IO.eprintln "usage: lean --run check_declaration_collisions_bounded.lean \
      (names LIST | chunk PART DIR | final LIST DIR [SUMMARY])"
    return 2
