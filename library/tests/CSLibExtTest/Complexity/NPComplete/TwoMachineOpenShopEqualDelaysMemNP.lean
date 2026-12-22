/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelaysMemNP

/-!
# Tests for the two-machine open shop with equal delays verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoMachineOpenShopEqualDelaysMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelays
open MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValues
  (TwoMachineFlowShopTwoDelayValuesInstance)

example : twoMachineOpenShopEqualDelaysDec ∈ Cslib.Complexity.NP :=
  twoMachineOpenShopEqualDelays_mem_NP

private abbrev jobs : TwoMachineFlowShopTwoDelayValuesInstance :=
  (1, 1, [(1, 1, 1), (1, 1, 1)], 3)

private abbrev forward : Entry := ((0, 1), (2, 3), 2)
private abbrev backward : Entry := ((2, 3), (0, 1), 2)

-- Identical jobs can run in opposite directions with exactly the required wait.
example : verify (bitEncode jobs, bitEncode [forward, backward]) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold Valid
  decide

-- Identical entries at distinct positions must still be compared.
example : verify (bitEncode jobs, bitEncode [forward, forward]) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold Valid
  decide

-- A conflict between nonadjacent positions cannot escape the suffix check.
example : conflictFree (bitEncode [forward, backward, forward]) = false := by
  rw [← Bool.not_eq_true, conflictFree_iff (bitDecode_bitEncode _)]
  decide

-- One entry short, and an incorrect end of the waiting interval.
example : verify (bitEncode jobs, bitEncode [forward]) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold Valid
  decide

example : jobOK 1 3 (1, 1, 1) ((0, 1), (2, 3), 1) = false := by decide

-- Duplicate zero-duration intervals, unlike positive ones, meet the non-overlap condition.
example : conflictFree (bitEncode ([((0, 0), (0, 0), 0), ((0, 0), (0, 0), 0)] : List Entry)) =
    true := by
  rw [conflictFree_iff (bitDecode_bitEncode _)]
  decide

-- Empty jobs and empty certificate are valid, but a truncated frame is not.
example : verify (bitEncode ((0, 0, [], 0) : TwoMachineFlowShopTwoDelayValuesInstance), []) =
    true := by decide

example : verify ([true], []) = false := by decide

example : verify (bitEncode jobs, [true]) = false := by
  have h : bitDecode (α := List Entry) [true] = none := rfl
  simp [verify, h]

end CSLibExtTest.Complexity.NPComplete.TwoMachineOpenShopEqualDelaysMemNP
