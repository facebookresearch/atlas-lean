/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumEdgeBicliqueHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Tests for the SAT reduction to MAXIMUM EDGE BICLIQUE -/

open Cslib.CookLevin Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete.MaximumEdgeBiclique

example : NPHard maximumEdgeBicliqueDec :=
  NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_maximumEdgeBiclique

-- The same polynomial-time map handles the empty conjunction, an empty clause, a pair of
-- complementary unit clauses, and a string which does not even encode a formula.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    maximumEdgeBicliqueDec (f (encodeCNF [])) = true ∧
    maximumEdgeBicliqueDec (f (encodeCNF [[]])) = false ∧
    maximumEdgeBicliqueDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    maximumEdgeBicliqueDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_maximumEdgeBiclique
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl
