/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Sweep

/-! # Restoring the assignment and connecting absent slots -/

open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
open Lanes

example : (sweep 0 [none, some false, none]).Rel .logic
    [false, true, false, true] [true, true, false, true] :=
  (sweep_logic (by decide)).mpr ⟨rfl, 1, false, rfl, rfl⟩

example : ¬ (sweep 0 []).Rel .logic [false] [true] := by
  rw [sweep_logic rfl]
  simp [Cslib.Complexity.DenseSAT.clauseSat_nil]

example (y : List Bool) : ¬ (sweep 0 [none, none]).Rel .link [true, true, false] y := by
  intro h
  obtain ⟨b, hb⟩ := sweep_link h
  simp at hb

example : ¬ (sweep 0 [some true]).Rel .logic [false, true] [true, false] := by
  rw [sweep_logic rfl]
  simp
