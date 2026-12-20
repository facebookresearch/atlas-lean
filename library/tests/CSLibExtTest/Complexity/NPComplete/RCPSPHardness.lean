/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RCPSPHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Boundary cases for the reduction from SAT to project scheduling -/

namespace MetaMathlibExt.Complexity.NPComplete.RCPSP

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- One polynomial-time map distinguishes the empty conjunction, an empty clause and a
-- missing clause-count prefix. In particular, the empty string is not the empty conjunction.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    rcpspDec (f (encodeCNF [])) = true ∧ rcpspDec (f (encodeCNF [[]])) = false ∧
    rcpspDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_rcpsp
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by rfl)

end MetaMathlibExt.Complexity.NPComplete.RCPSP
