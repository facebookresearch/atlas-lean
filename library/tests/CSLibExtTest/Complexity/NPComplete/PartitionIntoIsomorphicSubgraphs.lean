/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphs
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to partition into isomorphic subgraphs
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphs

-- One polynomial-time map separates a satisfiable formula from contradictory units
-- and rejects an incomplete length prefix.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    partitionIntoIsomorphicSubgraphsDec (f
      (encodeCNF [[(2, true)], [(1, true), (2, false)], [(3, true)]])) = true ∧
    partitionIntoIsomorphicSubgraphsDec (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    partitionIntoIsomorphicSubgraphsDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_partitionIntoIsomorphicSubgraphs
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have hp := hv [(2, true)] (by simp)
    have hn := hv [(2, false)] (by simp)
    simp at hp hn
    simp [hp] at hn
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by rfl)
