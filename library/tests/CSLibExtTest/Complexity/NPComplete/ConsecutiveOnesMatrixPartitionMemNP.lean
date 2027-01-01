/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixPartitionMemNP

/-!
# Tests for CONSECUTIVE ONES MATRIX PARTITION
-/

namespace CSLibExtTest.Complexity.NPComplete.ConsecutiveOnesMatrixPartitionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixPartition

example : consecutiveOnesMatrixPartitionDec ∈ Cslib.Complexity.NP :=
  consecutiveOnesMatrixPartition_mem_NP

-- With no rows, every width gives a yes-instance: both groups are empty.
example : consecutiveOnesMatrixPartitionDec
    (bitEncode ((1024, []) : ConsecutiveOnesMatrixPartitionInstance)) = true := by
  simp only [consecutiveOnesMatrixPartitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨fun _ h => by simp at h, fun _ => true, ⟨Equiv.refl _, fun r => r.elim0⟩,
    ⟨Equiv.refl _, fun r => r.elim0⟩⟩

-- A row of the wrong length makes a no-instance.
example : consecutiveOnesMatrixPartitionDec
    (bitEncode ((2, [[true]]) : ConsecutiveOnesMatrixPartitionInstance)) = false := by
  simp [consecutiveOnesMatrixPartitionDec, bitDecode_bitEncode, WellFormed]

private abbrev triangle : ConsecutiveOnesMatrixPartitionInstance :=
  (3, [[true, true, false], [false, true, true], [true, false, true]])

-- The rows `110` and `011` keep the order `0, 1, 2`; the row `101` alone takes `0, 2, 1`.
example : ConsecutiveOnesMatrixPartitionFeasible triangle :=
  ⟨fun r : Fin 3 => decide (r ≠ 2), ⟨Equiv.refl _, by decide⟩,
    ⟨Equiv.swap (1 : Fin 3) 2, by decide⟩⟩

end CSLibExtTest.Complexity.NPComplete.ConsecutiveOnesMatrixPartitionMemNP
