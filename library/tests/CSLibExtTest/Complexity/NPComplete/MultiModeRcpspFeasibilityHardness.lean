/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiModeRcpspFeasibilityHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace CSLibExtTest.Complexity.NPComplete.MultiModeRcpspFeasibility

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.MultiModeRcpspFeasibility

-- Use the same polynomial-time witness for a satisfiable formula, an unsatisfiable
-- formula, and all malformed inputs.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    multiModeRcpspFeasibilityDec (f (encodeCNF [])) = true ∧
    multiModeRcpspFeasibilityDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none → multiModeRcpspFeasibilityDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multiModeRcpspFeasibility
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · intro x hx
    rw [← h]
    exact satDec_of_decodeCNF_eq_none hx

end CSLibExtTest.Complexity.NPComplete.MultiModeRcpspFeasibility
