/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Parallel.PRAMOnline

/-! Tests of the comparison stream and workspace accounting. -/

open Cslib.Parallel.PRAM Routing Routing.Index

private def key (i : Fin 5) : ℕ ×ₗ Fin 5 := toLex (8, i)

example : (stateAt key (Equiv.refl _) 0 3).count = 0 := by decide
example : (stateAt key (Equiv.refl _) 2 3).count = 1 := by decide
example : (stateAt key (Equiv.refl _) 3 3).count = 0 := by decide

example {t : ℕ} (sort : KeySorter 5 t) (s : PramProg Bool 5) :
    Fintype.card (Storage 5 sort.workspace) = sort.workspace + 20 := by
  obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := priority_step_online sort s (fun _ => none)
  exact h
