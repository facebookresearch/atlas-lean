/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CoveringByCompleteBipartiteSubgraphsHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Testing the SAT reduction to covering by complete bipartite subgraphs

One polynomial-time map must send the empty conjunction to a yes-instance, and both a
formula with an empty clause and an undecodable bit string to no-instances.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.CoveringByCompleteBipartiteSubgraphs

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    coveringByCompleteBipartiteSubgraphsDec (f (encodeCNF [])) = true ∧
    coveringByCompleteBipartiteSubgraphsDec (f (encodeCNF [[]])) = false ∧
    coveringByCompleteBipartiteSubgraphsDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_coveringByCompleteBipartiteSubgraphs
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl
