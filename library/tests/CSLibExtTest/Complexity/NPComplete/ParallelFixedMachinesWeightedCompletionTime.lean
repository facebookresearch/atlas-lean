/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTime
meta import CSLibExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTime
meta import MathlibExt.Computability.BinaryNatEncoding

/-! # Tests of the start-time verifier for weighted completion time -/

namespace MetaMathlibExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTime

open MetaMathlibExt.BitstringEncoding (bitEncode delimit)
open SchedulingToMinimizeWeightedCompletionTime (SchedulingToMinimizeWeightedCompletionTimeInstance)

example (m : ℕ) (hm : 2 ≤ m) :
    parallelFixedMachinesWeightedCompletionTimeDec m ∈ Cslib.Complexity.NP :=
  parallelFixedMachinesWeightedCompletionTime_mem_NP m hm

private def threeJobs (k : ℕ) : List Bool :=
  bitEncode ((2, [(2, 3), (5, 1), (1, 4)], k) : SchedulingToMinimizeWeightedCompletionTimeInstance)

-- The third job starts exactly when the first ends. The total is 2·3 + 5·1 + 3·4 = 23.
#guard verify 2 (threeJobs 23, bitEncode [0, 0, 2])
#guard !verify 2 (threeJobs 22, bitEncode [0, 0, 2])
-- Moving it earlier gives a smaller total, but all three jobs run at time 1.
#guard !verify 2 (threeJobs 23, bitEncode [0, 0, 1])
#guard !verify 3 (threeJobs 23, bitEncode [0, 0, 2])
#guard !verify 2 (threeJobs 23, bitEncode [0, 0])
#guard !verify 2 (threeJobs 23, bitEncode [0, 0, 2, 0])
#guard !verify 2 (threeJobs 23, [true])
#guard !verify 2 ([true], [])

-- The noncanonical payload [false] also decodes to 2, as a start or processor count.
#guard verify 2 (threeJobs 23, delimit [] ++ delimit [] ++ delimit [false])
#guard verify 2 (delimit [false] ++ (delimit [] ++ [true]), [])
#guard !verify 2 (delimit [false] ++ delimit [], [])
#guard !verify 2 (bitEncode ((2, [(0, 1)], 1) : SchedulingToMinimizeWeightedCompletionTimeInstance),
  bitEncode [0])
#guard !verify 2 (bitEncode ((2, [(1, 0)], 1) : SchedulingToMinimizeWeightedCompletionTimeInstance),
  bitEncode [0])

#print axioms parallelFixedMachinesWeightedCompletionTime_mem_NP

end MetaMathlibExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTime
