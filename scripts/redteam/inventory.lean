/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import Lean

open Lean

/-- Read source-ranged declarations from the module that Lake just verified. -/
unsafe def main (args : List String) : IO Unit := do
  let [mod, artifact, output] := args
    | throw <| IO.userError "usage: inventory.lean <module> <olean> <output>"
  let mod := mod.toName
  let actual ← IO.FS.realPath (← findOLean mod)
  if actual != (← IO.FS.realPath artifact) then
    throw <| IO.userError s!"Lean resolved {mod} to {actual}, not the verified Lake artifact"
  let env ← importModules #[{ module := mod }] {} (level := .private)
  let some idx := env.getModuleIdx? mod
    | throw <| IO.userError s!"Lean did not load {mod}"
  let ranges := declRangeExt.getModuleEntries (level := .private) env idx
  let rows := ranges.map fun (name, ranges) =>
    Json.str s!"{privateToUserName name}@L{ranges.selectionRange.pos.line}"
  IO.FS.writeFile output (Json.arr rows).compress
