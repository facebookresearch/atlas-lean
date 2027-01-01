/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Rails

open MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree Board
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction

-- One variable cannot satisfy two opposite unit clauses, even with extra empty columns.
example : ¬∃ s, Runs ⟨2, 3, paddedBits 3 [[some true], [some false]]⟩ s := by
  change ¬∃ s, Runs ⟨([[some true], [some false]] : Cslib.Complexity.DenseSAT.CNF).length,
    3, paddedBits 3 [[some true], [some false]]⟩ s
  rw [runs_iff_cnfSat (n := 3) (φ := [[some true], [some false]]) (by decide) (by simp)]
  simp [Cslib.Complexity.DenseSAT.cnfSat, Cslib.Complexity.DenseSAT.clauseSat,
    List.getElem?_cons]
  grind

-- A true slot may also be witnessed after skipping a column.
example : ∃ s, Runs ⟨1, 2, paddedBits 2 [[none, some true]]⟩ s := by
  apply (runs_iff_cnfSat (n := 2) (φ := [[none, some true]]) (by decide) (by simp)).mpr
  refine ⟨[false, true], ?_⟩
  intro c hc
  simp only [List.mem_singleton] at hc
  subst c
  exact ⟨1, true, rfl, rfl⟩
