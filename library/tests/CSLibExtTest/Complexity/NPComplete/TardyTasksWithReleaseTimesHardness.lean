/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TardyTasksWithReleaseTimesHardness
import CSLibExt.Complexity.NPComplete.TardyTasksWithReleaseTimesTardyTasksWithReleaseTimesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.SatVerifierTM

namespace MetaMathlibExt.Complexity.NPComplete.TardyTasksWithReleaseTimes

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : Cslib.Complexity.NPComplete tardyTasksWithReleaseTimesDec :=
  Cslib.Complexity.NPComplete.mk tardyTasksWithReleaseTimes_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_tardyTasksWithReleaseTimes)

-- Distinguish an empty conjunction, one empty clause and a missing encoding.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    tardyTasksWithReleaseTimesDec (f (encodeCNF [])) = true ∧
    tardyTasksWithReleaseTimesDec (f (encodeCNF [[]])) = false ∧
    tardyTasksWithReleaseTimesDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_tardyTasksWithReleaseTimes
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.TardyTasksWithReleaseTimes
