/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Tracks

open MetaMathlibExt.Complexity.NPComplete.Tatamibari
open MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

private def single (b : Bool) : Contacts := [some b]

private theorem wire : (bus 1 (fun _ => true) (fun _ => true)).Drives
    (fun _ : Bool => True) single single where
  realizes := by
    refine (bus_realizes (by decide) (by decide)).congr ?_
    intro u v
    simp [single, ports]
  fixed := by intros; rfl
  unique := by simp [single]

example : ((bus 1 (fun _ => true) (fun _ => true)).stack
    (bus 1 (fun _ => true) (fun _ => true))).Drives (fun _ => True) single single :=
  wire.stack wire rfl id (fun _ h => h) (fun _ _ => rfl)

example : ((bus 1 (fun _ => true) (fun _ => true)).beside
    (bus 1 (fun _ => true) (fun _ => true))).Drives
    (fun _ : Bool × Bool => True ∧ True) (fun a => [some a.1, some a.2])
      (fun a => [some a.1, some a.2]) :=
  wire.beside wire rfl
