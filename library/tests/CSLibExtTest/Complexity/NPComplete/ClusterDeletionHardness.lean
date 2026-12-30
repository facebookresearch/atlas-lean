/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.ClusterDeletionHardness
import CSLibExt.Complexity.NPComplete.ClusterDeletionMemNP
import CSLibExt.Computability.Complexity.CookLevin.SATComplete

/-! # SAT to CLUSTER DELETION: NP-completeness, preserved answers and a small instance -/

namespace CSLibExtTest.Complexity.NPComplete.ClusterDeletionHardness

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.ClusterDeletion

-- The reduction and the membership proof concern the same decision problem.
example : NPComplete clusterDeletionDec :=
  NPComplete.mk clusterDeletion_mem_NP
    (NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_clusterDeletion)

-- One map accepts the empty formula and rejects an empty clause, two contradictory unit clauses
-- and the empty word, which codes no formula.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    clusterDeletionDec (f (encodeCNF [])) = true ∧
    clusterDeletionDec (f (encodeCNF [[]])) = false ∧
    clusterDeletionDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    clusterDeletionDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_clusterDeletion
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h₁ := hv [(0, true)] (by simp)
    have h₂ := hv [(0, false)] (by simp)
    simp_all
  · rw [← h]
    exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl

-- For a path on three vertices and clique size two, two new vertices are adjacent to every other
-- vertex, and the budget is the two path edges and one edge at each new vertex.
example : withClique 3 5 2 [(0, 1), (1, 2)] =
    (5, [(0, 1), (1, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)], 4) := by
  decide

end CSLibExtTest.Complexity.NPComplete.ClusterDeletionHardness
