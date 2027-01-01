/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationHardness
import CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the SAT reduction to consecutive ones matrix augmentation -/

namespace CSLibExtTest.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationHardness

open MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentation
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- Hardness and membership use exactly the same decision problem.
private theorem complete : Cslib.Complexity.NPComplete consecutiveOnesMatrixAugmentationDec :=
  Cslib.Complexity.NPComplete.mk consecutiveOnesMatrixAugmentation_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_consecutiveOnesMatrixAugmentation)

-- One polynomial map must distinguish the empty conjunction from an empty clause, and reject
-- every input on which the SAT decoder fails.
private theorem boundary_cases : ∃ f : List Bool → List Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    consecutiveOnesMatrixAugmentationDec (f (encodeCNF [])) = true ∧
    consecutiveOnesMatrixAugmentationDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none → consecutiveOnesMatrixAugmentationDec (f x) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_consecutiveOnesMatrixAugmentation
  refine ⟨f, hf, ?_, ?_, fun x hx => (he x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← he, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← he, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]

end CSLibExtTest.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationHardness
