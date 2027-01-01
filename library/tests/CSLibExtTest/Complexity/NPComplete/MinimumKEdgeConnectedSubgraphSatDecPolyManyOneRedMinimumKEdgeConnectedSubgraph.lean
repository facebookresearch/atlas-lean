/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraphSatDecPolyManyOneRedMinimumKEdgeConnectedSubgraph
import CSLibExt.Computability.Complexity.DenseToBinary
import MathlibExt.Computability.TuringMachine.Composition

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraph

open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

/-- The reduction sends the satisfiable formula `¬x₅ ∧ (x₂ ∨ x₅)` to a graph with a
2-edge-connected spanning subgraph within the edge budget. -/
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    minimumKEdgeConnectedSubgraphDec (f (Cslib.CookLevin.encodeCNF [[(5, false)], [(2, true), (5, true)]])) =
      true := by
  obtain ⟨f, hf, hc⟩ := satDec_polyManyOneRed_minimumKEdgeConnectedSubgraph
  refine ⟨f, hf, ?_⟩
  rw [← hc]
  apply (satDec_encodeCNF _).mpr
  refine ⟨fun i => i == 2, ?_⟩
  intro C hC
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · exact ⟨5, false, by simp, rfl⟩
  · exact ⟨2, true, by simp, rfl⟩

/-- The reduction sends the unsatisfiable formula `¬x₂ ∧ x₂` to a no-instance. -/
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    minimumKEdgeConnectedSubgraphDec (f (Cslib.CookLevin.encodeCNF [[(2, false)], [(2, true)]])) = false := by
  obtain ⟨f, hf, hc⟩ := satDec_polyManyOneRed_minimumKEdgeConnectedSubgraph
  refine ⟨f, hf, ?_⟩
  rw [← hc, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  rintro ⟨v, hv⟩
  obtain ⟨a, b, h₁, h₂⟩ := hv [(2, false)] (by simp)
  obtain ⟨c, d, h₃, h₄⟩ := hv [(2, true)] (by simp)
  simp_all

/-- A bit string that encodes no formula is sent to a no-instance. -/
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    minimumKEdgeConnectedSubgraphDec (f [true]) = false := by
  obtain ⟨f, hf, hc⟩ := satDec_polyManyOneRed_minimumKEdgeConnectedSubgraph
  exact ⟨f, hf, (hc [true]).symm.trans (satDec_of_decodeCNF_eq_none rfl)⟩

/-- If MINIMUM K-EDGE-CONNECTED SUBGRAPH were decidable in polynomial time, so would SAT be. -/
example (h : minimumKEdgeConnectedSubgraphDec ∈ ComplexityTheory.P) :
    Cslib.CookLevin.satDec ∈ ComplexityTheory.P := by
  obtain ⟨f, hf, hc⟩ := satDec_polyManyOneRed_minimumKEdgeConnectedSubgraph
  rw [show Cslib.CookLevin.satDec = minimumKEdgeConnectedSubgraphDec ∘ f from funext hc]
  exact ComplexityTheory.comp_mem_P h hf

end MetaMathlibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraph
