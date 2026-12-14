/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import Lean

open Lean

/-- List the declarations with source ranges reported by Lean for the exact input file. -/
unsafe def main (args : List String) : IO Unit := do
  let [source, mod, output] := args
    | throw <| IO.userError "usage: inventory.lean <source> <module> <output>"
  enableInitializersExecution
  let input ← IO.FS.readFile source
  let ctx := Parser.mkInputContext input source
  let (header, parser, messages) ← Parser.parseHeader ctx
  let opts := Elab.async.set {} false
  let (env, messages) ← Elab.processHeader ⟨header⟩ opts messages ctx (mainModule := mod.toName)
  let state ← Elab.IO.processCommands ctx parser (Elab.Command.mkState env messages opts)
  if state.commandState.messages.hasErrors then
    for message in state.commandState.messages.toList do
      IO.eprintln (← message.toString)
    throw <| IO.userError "Lean could not verify the declaration inventory"
  let env := state.commandState.env
  let ranges := declRangeExt.toPersistentEnvExtension.getState (asyncMode := .local) env
  let rows := ranges.toArray.filterMap fun (name, ranges) =>
    if env.contains name then
      some <| Json.str s!"{privateToUserName name}@L{ranges.selectionRange.pos.line}"
    else none
  IO.FS.writeFile output (Json.arr rows).compress
