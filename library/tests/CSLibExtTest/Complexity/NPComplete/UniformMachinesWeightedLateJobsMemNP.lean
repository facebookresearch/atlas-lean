/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UniformMachinesWeightedLateJobsMemNP

/-! # Tests of the uniform-machine late-weight verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedLateJobs

open BitstringEncoding

example : uniformMachinesWeightedLateJobsDec 2 ∈ Cslib.Complexity.NP :=
  uniformMachinesWeightedLateJobs_mem_NP 2 (by decide +kernel)

-- Speed 3/2: three units finish exactly at the first deadline. The second job is
-- late and uses the whole budget. Reversing the order makes the heavier job late.
private def jobs : UniformMachinesWeightedLateJobsInstance :=
  ((([3, 3], [(3, 2)], 2), [2, 2]), [5, 2])

private def witness (r : List ℕ) := delimit (bitEncode [0, 0]) ++ bitEncode r

example : verify 1 (bitEncode jobs, witness [1, 2]) = true := by decide +kernel
example : verify 1 (bitEncode jobs, witness [2, 1]) = false := by decide +kernel
example : verify 1 (bitEncode jobs, witness [1, 1]) = false := by decide +kernel
example : verify 2 (bitEncode jobs, witness [1, 2]) = false := by decide +kernel

-- Tied priorities on different machines must not add to one another's load.
example : verify 2 (bitEncode ((([3, 4], [(3, 2), (2, 1)], 1), [2, 2]), [5, 2]),
    delimit (bitEncode [0, 1]) ++ bitEncode [1, 1]) = true := by decide +kernel

example : verify 1 ([], []) = false := by decide +kernel
example : verify 1 (bitEncode ((([1], [(1, 0)], 1), [1]), [1]), []) = false := by decide +kernel
example : verify 1 (bitEncode (((([], [(1, 1)], 1), []), []) : Inst), []) = true := by
  decide +kernel

end MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedLateJobs
