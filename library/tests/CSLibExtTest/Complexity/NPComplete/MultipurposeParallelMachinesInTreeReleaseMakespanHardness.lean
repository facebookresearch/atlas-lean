/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespanHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespan

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

/-- One map sends the empty conjunction and a two-literal clause to yes-instances, and a
single empty clause and an input missing its header to no-instances. -/
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    multipurposeParallelMachinesInTreeReleaseMakespanDec (f (encodeCNF [])) = true ∧
    multipurposeParallelMachinesInTreeReleaseMakespanDec
      (f (encodeCNF [[(0, false), (1, true)]])) = true ∧
    multipurposeParallelMachinesInTreeReleaseMakespanDec (f (encodeCNF [[]])) = false ∧
    multipurposeParallelMachinesInTreeReleaseMakespanDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multipurposeParallelMachinesInTreeReleaseMakespan
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespan
