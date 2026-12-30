/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConnectedEdgeSubgraphMaxDegreeThreeSatDecPolyManyOneRedConnectedEdgeSubgraphMaxDegreeThree
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# NP-hardness of connected edge-subgraph on graphs of maximum degree three

The SAT reduction composes with the Cook–Levin reduction for every language in NP.
The same reduction distinguishes two consistent unit clauses from a contradiction
and rejects a truncated input.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace ConnectedEdgeSubgraphMaxDegreeThreeSatDecPolyManyOneRedConnectedEdgeSubgraphMaxDegreeThree

open Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete.ConnectedEdgeSubgraphMaxDegreeThree

example : NPHard connectedEdgeSubgraphMaxDegreeThreeDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_connectedEdgeSubgraphMaxDegreeThree

open Cslib.CookLevin DenseSAT.ToBinary

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    connectedEdgeSubgraphMaxDegreeThreeDec
      (f (encodeCNF [[(2, false)], [(3, true)]])) = true ∧
    connectedEdgeSubgraphMaxDegreeThreeDec
      (f (encodeCNF [[(2, false)], [(2, true)]])) = false ∧
    connectedEdgeSubgraphMaxDegreeThreeDec (f [true, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_connectedEdgeSubgraphMaxDegreeThree
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun i => decide (i = 3), by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h₁ := hv [(2, false)] (by simp)
    have h₂ := hv [(2, true)] (by simp)
    simp at h₁ h₂
    exact Bool.false_ne_true (h₁.symm.trans h₂)
  · have bad : [true, true] ∉ SATLang := by
      rintro ⟨φ, he, _⟩
      have hnone : decodeCNF [true, true] = none := by decide
      rw [← he, decodeCNF_encodeCNF] at hnone
      contradiction
    rw [← h]
    simp [satDec, bad]

end ConnectedEdgeSubgraphMaxDegreeThreeSatDecPolyManyOneRedConnectedEdgeSubgraphMaxDegreeThree
end CSLibExtTest.Complexity.NPComplete
