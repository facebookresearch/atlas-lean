/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTimeHardness
import CSLibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTimeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to three processors, one resource and total completion time

The reduction transfers NP-hardness from SAT to the scheduling problem, and with membership in NP
it gives NP-completeness. It keeps the answer on the empty formula, on a formula with an empty
clause and on an undecodable input.
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTimeHardness

open Cslib.CookLevin (encodeCNF)
open Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTime

-- Every language in NP reduces to the scheduling problem through SAT.
example : NPHard threeProcessorOneResourceTotalCompletionTimeDec :=
  .of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_threeProcessorOneResourceTotalCompletionTime

-- Membership in NP and hardness.
example : NPComplete threeProcessorOneResourceTotalCompletionTimeDec :=
  .mk threeProcessorOneResourceTotalCompletionTime_mem_NP
    (.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_threeProcessorOneResourceTotalCompletionTime)

-- The empty formula is satisfiable, an empty clause is not, and `[true]` encodes no formula.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    threeProcessorOneResourceTotalCompletionTimeDec (f (encodeCNF [])) = true ∧
    threeProcessorOneResourceTotalCompletionTimeDec (f (encodeCNF [[]])) = false ∧
    threeProcessorOneResourceTotalCompletionTimeDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_threeProcessorOneResourceTotalCompletionTime
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTimeHardness
