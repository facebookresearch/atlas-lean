/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphs
import CSLibExt.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to partition into induced isomorphic subgraphs
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphs

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphs
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- Distinguish an empty formula, a formula with an empty clause and a missing encoding.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    partitionIntoInducedIsomorphicSubgraphsDec (f (encodeCNF [])) = true ∧
    partitionIntoInducedIsomorphicSubgraphsDec (f (encodeCNF [[]])) = false ∧
    partitionIntoInducedIsomorphicSubgraphsDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_partitionIntoInducedIsomorphicSubgraphs
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

example : Cslib.Complexity.NPComplete partitionIntoInducedIsomorphicSubgraphsDec :=
  Cslib.Complexity.NPComplete.mk partitionIntoInducedIsomorphicSubgraphs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_partitionIntoInducedIsomorphicSubgraphs)

end CSLibExtTest.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphs
