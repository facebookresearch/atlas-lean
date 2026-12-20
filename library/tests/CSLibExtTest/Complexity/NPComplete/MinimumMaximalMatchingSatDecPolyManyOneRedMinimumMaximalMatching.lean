/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingSatDecPolyManyOneRedMinimumMaximalMatching
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Boundary cases for SAT to minimum maximal matching -/

open MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatching
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- One polynomial-time map must accept the empty conjunction but reject both a formula
-- containing an empty clause and a truncated encoding of the clause count.
private theorem reduction_boundary_cases :
    ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
      minimumMaximalMatchingDec (f (encodeCNF [])) = true ∧
      minimumMaximalMatchingDec (f (encodeCNF [[]])) = false ∧
      minimumMaximalMatchingDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_minimumMaximalMatching
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl
