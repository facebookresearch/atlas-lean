/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance

/-! # Tests for the breakpoint double distance -/

namespace Cslib.Bioinformatics.SigmaKDoubleDistance

open MetaMathlibExt.Complexity.NPComplete.DCJMedian (IsGenome)
open Cslib.Complexity.Karp (edgeGraph)

-- A switch reverses the order of one of the two projections, but both count.
private def switched : InstanceData := ([true], [(0, 1)], [(0, 3), (1, 2)])

example : (resolved (singular switched) (fun _ => true)).Adj (1 : Fin 4) (2 : Fin 4) := by
  change (singular switched).Adj (forgetCopy (n := 1) 1) (forgetCopy (n := 1) 2) ∧
    (copyLabel (n := 1) 1 != copyLabel (n := 1) 2) = true
  exact ⟨⟨by change (1 : Fin 2) ≠ 0; decide, Or.inr (by decide)⟩, rfl⟩

example : IsOptimum (.finite 0) switched 0 := by
  have hi : WellFormed .unrestricted switched := by
    unfold WellFormed IsAdjacencyList HasLayout IsGenome singular duplicated edgeGraph
    simp [SimpleGraph.fromRel_adj, switched, familyCount]
    decide
  have ht : IsEmpty {v // IsTelomere (singular switched) (forgetCopy v) ∧
      IsTelomere (duplicated switched) v} := by
    refine ⟨fun v => v.property.1 ?_⟩
    have h : ∀ u, ∃ w, (singular switched).Adj u w := by
      simp only [singular, edgeGraph, SimpleGraph.fromRel_adj, switched, familyCount,
        List.length_cons, List.length_nil]
      decide
    exact h _
  have hf : twiceBreakpointFormula switched = 0 := by
    unfold twiceBreakpointFormula
    dsimp only
    rw [Nat.card_of_isEmpty]
    decide
  exact hf ▸ breakpoint_formula switched hi

-- With no adjacencies, all four labelled extremities are common telomeres.
example : IsOptimum (.finite 0) ([true], [], []) 0 := by
  let i : InstanceData := ([true], [], [])
  have hi : WellFormed .unrestricted i := by
    simp [WellFormed, IsAdjacencyList, IsGenome, HasLayout, singular, duplicated, edgeGraph, i]
  have hf : twiceBreakpointFormula i = 0 := by
    simp [twiceBreakpointFormula, IsTelomere, singular, duplicated, edgeGraph, i, familyCount]
  exact hf ▸ breakpoint_formula i hi

-- A single duplicated adjacency consumes two of the four common telomeres.
example : IsOptimum (.finite 0) ([true], [], [(0, 1)]) 2 := by
  let i : InstanceData := ([true], [], [(0, 1)])
  have hi : WellFormed .unrestricted i := by
    simp [WellFormed, IsAdjacencyList, IsGenome, HasLayout, singular, duplicated, edgeGraph, i,
      familyCount]
    decide
  have hf : twiceBreakpointFormula i = 2 := by
    simp [twiceBreakpointFormula, IsTelomere, singular, duplicated, edgeGraph, i, familyCount]
    rw [Fintype.card_subtype]
    decide
  exact hf ▸ breakpoint_formula i hi

end Cslib.Bioinformatics.SigmaKDoubleDistance
