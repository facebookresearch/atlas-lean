/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorUnitResourceSchedulingMemNP

/-!
# RESOURCE CONSTRAINED SCHEDULING with three processors and unit resources belongs to NP: tests

The test of the two added conditions, run on the encodings of three instances that differ only in
the number of processors or in one bound: it passes on three processors with bounds `1, 1` and fails
on two processors and on the bounds `1, 2`. On the first instance the problem therefore agrees with
RESOURCE CONSTRAINED SCHEDULING, and it rejects the other two.
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreeProcessorUnitResourceSchedulingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitResourceScheduling
open MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling

-- Four tasks on `m` processors, with the deadline `2`, two resources of bounds `1` and `b`, and the
-- requirements `(1, 0)`, `(0, 1)`, `(1, 1)` and `(0, 0)`.
private def fourTasks (m b : ℕ) : ResourceConstrainedSchedulingInstance :=
  (m, 2, [1, b], [[1, 0], [0, 1], [1, 1], [0, 0]], 2)

-- The test, read on the bits of the three encodings.
example : restrictionCheck (bitEncode (fourTasks 3 1)) = true ∧
    restrictionCheck (bitEncode (fourTasks 2 1)) = false ∧
    restrictionCheck (bitEncode (fourTasks 3 2)) = false := by
  decide

-- With three processors and unit bounds the two problems agree; otherwise the problem rejects.
example : threeProcessorUnitResourceSchedulingDec (bitEncode (fourTasks 3 1)) =
      resourceConstrainedSchedulingDec (bitEncode (fourTasks 3 1)) ∧
    threeProcessorUnitResourceSchedulingDec (bitEncode (fourTasks 2 1)) = false ∧
    threeProcessorUnitResourceSchedulingDec (bitEncode (fourTasks 3 2)) = false := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [dec_eq, restrictionCheck_eq (bitDecode_bitEncode _)] <;>
    simp [fourTasks]

end CSLibExtTest.Complexity.NPComplete.ThreeProcessorUnitResourceSchedulingMemNP
