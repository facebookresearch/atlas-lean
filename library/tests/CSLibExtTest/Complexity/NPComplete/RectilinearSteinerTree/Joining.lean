/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Joining

open MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree Board
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction

-- A negative literal is feasible. An empty clause at the same width is infeasible.
example : RectilinearSteinerTreeFeasible (instanceOf ⟨1, 1, paddedBits 1 [[some false]]⟩) := by
  apply (feasible_padded (n := 1) (φ := [[some false]]) (by decide) (by decide) (by simp)).mpr
  refine ⟨[false], ?_⟩
  intro c hc
  simp only [List.mem_singleton] at hc
  subst c
  exact ⟨0, false, rfl, rfl⟩

example : ¬RectilinearSteinerTreeFeasible (instanceOf ⟨1, 1, paddedBits 1 [[]]⟩) := by
  intro h
  obtain ⟨_, ha⟩ := (feasible_padded (n := 1) (φ := [[]]) (by decide) (by decide)
    (by simp)).mp h
  obtain ⟨i, b, hi, _⟩ := ha [] (by simp)
  simp at hi
