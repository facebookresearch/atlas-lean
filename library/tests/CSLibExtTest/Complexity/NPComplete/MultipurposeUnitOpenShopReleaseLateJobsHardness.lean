/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobsHardness

/-!
# Tests of the reduction from SAT to `OMPM|p_ij=1;r_i|ΣU_i`

The reduction on a satisfiable formula, on unsatisfiable ones and on a malformed string.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobsHardness

open MetaMathlibExt.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobs
open Cslib.Complexity Cslib.CookLevin

-- The empty formula is accepted; a contradiction, an empty clause and a malformed string are not.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    multipurposeUnitOpenShopReleaseLateJobsDec (f (encodeCNF [])) = true ∧
    multipurposeUnitOpenShopReleaseLateJobsDec (f (encodeCNF [[(0, true)], [(0, false)]])) =
      false ∧
    multipurposeUnitOpenShopReleaseLateJobsDec (f (encodeCNF [[]])) = false ∧
    multipurposeUnitOpenShopReleaseLateJobsDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multipurposeUnitOpenShopReleaseLateJobs
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩ <;> rw [← h, satDec]
  · exact ite_eq_left ⟨[], rfl, fun _ => true, by simp⟩
  · refine ite_eq_right fun ⟨φ, hφ, v, hv⟩ => ?_
    rw [encodeCNF_injective hφ] at hv
    cases hv0 : v 0 <;> simp [hv0] at hv
  · refine ite_eq_right fun ⟨φ, hφ, v, hv⟩ => ?_
    rw [encodeCNF_injective hφ] at hv
    simp at hv
  · refine ite_eq_right fun ⟨φ, hφ, _⟩ => ?_
    have hd : decodeCNF [true] = none := by decide
    rw [← hφ, decodeCNF_encodeCNF] at hd
    contradiction

end CSLibExtTest.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobsHardness
