/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTimeHardness
import CSLibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTimeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the SAT reduction to two-processor tree-precedence scheduling -/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTimeHardness

open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTime

-- Together with membership in NP, the reduction gives NP-completeness.
example : NPComplete twoProcessorTreePrecedenceCompletionTimeDec :=
  NPComplete.mk twoProcessorTreePrecedenceCompletionTime_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_twoProcessorTreePrecedenceCompletionTime)

-- One map accepts the empty formula and a satisfiable one. It rejects an empty clause, two
-- opposite unit clauses and a bit string that encodes no formula.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    twoProcessorTreePrecedenceCompletionTimeDec (f (encodeCNF [])) = true ∧
    twoProcessorTreePrecedenceCompletionTimeDec
      (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    twoProcessorTreePrecedenceCompletionTimeDec (f (encodeCNF [[]])) = false ∧
    twoProcessorTreePrecedenceCompletionTimeDec
      (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    twoProcessorTreePrecedenceCompletionTimeDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_twoProcessorTreePrecedenceCompletionTime
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => false, by simp⟩
  · exact (satDec_encodeCNF _).mpr ⟨fun v => v == 1, by simp⟩
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTimeHardness
