/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphInferenceDegreeThreeTreesMemNP

/-!
# Testing the verifier supplied by graph inference in NP

A single edge can be traversed twice in opposite directions, even with a one-edge budget.
The same verifier must reject an encoding with zero budget for every short certificate.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphInferenceDegreeThreeTreesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphInferenceDegreeThreeTrees

private def backtrack (k : ℕ) := bitEncode (([8, 8], k) : GraphInferenceInstance)

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (backtrack 1).length ∧ V (backtrack 1, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (backtrack 0).length → V (backtrack 0, w) = false) := by
  classical
  obtain ⟨p, V, hV, spec⟩ := graphInferenceDegreeThreeTrees_mem_NP
  refine ⟨p, V, hV, (spec _).mp ?_, ?_⟩
  · simp only [backtrack, graphInferenceDegreeThreeTreesDec, bitDecode_bitEncode, decide_eq_true_eq]
    let G := SimpleGraph.pathGraph 2
    have ht : G.IsTree := SimpleGraph.isTree_pathGraph_add_one 1
    have he : G.Adj 0 1 := SimpleGraph.pathGraph_adj.mpr (by decide)
    have hk : G.edgeSet.ncard ≤ 1 := by
      have h := ht.ncard_edgeSet_add_one
      rw [Nat.card_fin] at h
      omega
    refine ⟨by simp [WellFormed], 2, G, fun _ => 8, ht, ?_, hk, 0, 0, .cons he (.cons he.symm .nil),
      ?_, rfl⟩
    · intro v
      have h := G.degree_lt_card_verts v
      rw [Fintype.card_fin] at h
      convert h.le.trans (show 2 ≤ 3 by decide)
    · intro e h
      exact List.mem_cons.mpr (Or.inl ((Set.ncard_le_one (Set.toFinite _)).mp hk e h _
        (G.mem_edgeSet.mpr he)))
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro hv
    have h := (spec _).mpr ⟨w, hw, hv⟩
    simp [backtrack, graphInferenceDegreeThreeTreesDec, WellFormed] at h

end CSLibExtTest.Complexity.NPComplete.GraphInferenceDegreeThreeTreesMemNP
