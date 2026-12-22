/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Distribution.VariableOrderNeighbourhoods

/-!
# Tests for variable-order neighbourhoods

The real balls refine arbitrary neighbourhoods. On the whole line, the constant radius one
gives an open neighbourhood of each complex test function.
-/

namespace MathlibExtTest.Analysis.Distribution.VariableOrderNeighbourhoods

open scoped Topology
open MathlibExt.Analysis.VariableOrderNeighbourhoodsWanted
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

private abbrev Line := EuclideanSpace ℝ (Fin 1)

example (f : Line → ℝ) (hf : IsTestFunctionOn (⊤ : TopologicalSpace.Opens Line) f)
    (U : Set (TestFunction (⊤ : TopologicalSpace.Opens Line) ℝ ⊤))
    (hU : U ∈ 𝓝 (ofIsTestFunctionOn ⊤ f hf)) :
    ∃ ε, IsAdmissibleRadius ⊤ ε ∧ variableOrderBall ⊤ (ofIsTestFunctionOn ⊤ f hf) ε ⊆ U := by
  have hb := (variableOrder_open_neighbourhood_basis 1 le_rfl ⊤ ⟨0, by trivial⟩).1 f hf
  exact hb.1.mem_iff.mp hU

example (f : TestFunction (⊤ : TopologicalSpace.Opens Line) ℂ ⊤) :
    IsOpen (variableOrderBall ⊤ f (fun _ => 1)) ∧
      variableOrderBall ⊤ f (fun _ => 1) ∈ 𝓝 f := by
  have hε : IsAdmissibleRadius (⊤ : TopologicalSpace.Opens Line) (fun _ => 1) :=
    ⟨continuous_const, fun _ _ => one_pos, by simp⟩
  obtain ⟨hb, ho⟩ := (variableOrder_open_neighbourhood_basis 1 le_rfl ⊤ ⟨0, by trivial⟩).2 f
  exact ⟨ho _ hε, hb.mem_iff.mpr ⟨_, hε, Set.Subset.rfl⟩⟩

end MathlibExtTest.Analysis.Distribution.VariableOrderNeighbourhoods
