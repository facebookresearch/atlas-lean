/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CographEdgeDeletionHardness
import CSLibExt.Complexity.NPComplete.CographEdgeDeletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to COGRAPH EDGE DELETION -/

namespace MetaMathlibExt.Complexity.NPComplete.CographEdgeDeletion

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- Together with membership in NP, the reduction gives NP-completeness.
example : Cslib.Complexity.NPComplete cographEdgeDeletionDec :=
  .mk cographEdgeDeletion_mem_NP (.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_cographEdgeDeletion)

-- One map accepts a satisfiable formula and rejects a contradictory one, the empty clause and a
-- bit string that encodes no formula.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    cographEdgeDeletionDec (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    cographEdgeDeletionDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    cographEdgeDeletionDec (f (encodeCNF [[]])) = false ∧
    cographEdgeDeletionDec (f [true]) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_cographEdgeDeletion
  refine ⟨f, hp, ?_, ?_, ?_, ?_⟩ <;> rw [← hf]
  · exact (satDec_encodeCNF _).mpr ⟨fun i => decide (i = 1), by simp⟩
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.CographEdgeDeletion
