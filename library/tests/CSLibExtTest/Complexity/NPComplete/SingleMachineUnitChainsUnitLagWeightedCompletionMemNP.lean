/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SingleMachineUnitChainsUnitLagWeightedCompletionMemNP

namespace MetaMathlibExt.Complexity.NPComplete.SingleMachineUnitChainsUnitLagWeightedCompletion

open MetaMathlibExt.BitstringEncoding

example : singleMachineUnitChainsUnitLagWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  singleMachineUnitChainsUnitLagWeightedCompletion_mem_NP

-- The first job has zero weight but still forces a gap before the second one.
example : verify (bitEncode (([0, 5], [[0, 1]], 1, 15) : Inst),
    bitEncode (([0, 1, 2], [0, 2], [0, 0, 15]) : List ℕ × List ℕ × List ℕ)) = true := by
  rw [verify_iff (bitDecode_bitEncode _)]
  change check [0, 5] [0, 1] [[0, 1]] 1 15 (values (bitEncode [0, 1, 2]))
    (values (bitEncode [0, 2])) (values (bitEncode [0, 0, 15]))
  simp only [values_eq (bitDecode_bitEncode _)]
  simp [check, distinct, visit]

-- Recomputing the sum does not make consecutive starts legal.
example : ¬ check [0, 5] [0, 1] [[0, 1]] 1 15 [0, 1, 2] [0, 1] [0, 0, 10] := by
  simp [check, distinct, visit]

-- Neither dropping the expensive job's index nor understating the last subtotal works.
example : ¬ check [0, 5] [] [] 1 0 [0, 2] [0, 2] [0, 0, 0] := by
  simp [check, distinct, visit]

example : ¬ check [0, 5] [] [] 1 14 [0, 1, 2] [0, 2] [0, 0, 14] := by
  simp [check, distinct, visit]

example : check [] [] [[]] 1 0 [0] [] [0] := by
  simp [check, distinct, visit]

end MetaMathlibExt.Complexity.NPComplete.SingleMachineUnitChainsUnitLagWeightedCompletion
