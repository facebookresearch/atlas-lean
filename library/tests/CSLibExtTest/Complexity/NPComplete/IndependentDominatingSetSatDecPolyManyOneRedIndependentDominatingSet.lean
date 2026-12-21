/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IndependentDominatingSetSatDecPolyManyOneRedIndependentDominatingSet
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Boundary cases of the SAT reduction to independent dominating set -/

open MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSet
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- The same polynomial-time map must accept the empty conjunction, reject the empty clause
-- and contradictory unit clauses, and reject a string with no clause count at all.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    independentDominatingSetDec (f (encodeCNF [])) = true ∧
    independentDominatingSetDec (f (encodeCNF [[]])) = false ∧
    independentDominatingSetDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    independentDominatingSetDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_independentDominatingSet
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl
