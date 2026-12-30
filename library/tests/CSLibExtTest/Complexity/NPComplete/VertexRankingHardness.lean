/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.VertexRankingHardness
import CSLibExt.Complexity.NPComplete.VertexRankingMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests of SAT hardness on the canonical vertex ranking language -/

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.VertexRanking

example : NPComplete vertexRankingDec :=
  NPComplete.mk vertexRanking_mem_NP
    (NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_vertexRanking)

-- The same reduction must handle zero vertices with target zero, a positive target on
-- zero vertices, two compatible occurrences, and all decoding failures.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    vertexRankingDec (f (encodeCNF [])) = true ∧
    vertexRankingDec (f (encodeCNF [[]])) = false ∧
    (∀ i, vertexRankingDec (f (encodeCNF [[(i, true)], [(i, true)]])) = true) ∧
    ∀ s, decodeCNF s = none → vertexRankingDec (f s) = false := by
  obtain ⟨f, hf, spec⟩ := satDec_polyManyOneRed_vertexRanking
  refine ⟨f, hf, ?_, ?_, fun i => ?_, fun s hs => ?_⟩
  · rw [← spec, DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← spec, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    simp [CNFSat]
  · rw [← spec, DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · exact (spec s).symm.trans (DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none hs)
