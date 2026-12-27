/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorWeightedCompletionTime
import CSLibExt.Computability.Complexity.Karp.EqualCardinalityPartition

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorWeightedCompletionTime

open BitstringEncoding (bitEncode delimit)
open EqualCardinalityPartition (frames)

example : twoProcessorWeightedCompletionTimeDec ∈ Cslib.Complexity.NP :=
  twoProcessorWeightedCompletionTime_mem_NP

-- The empty schedule needs no rows, but even then the processor count must be two.
example : check (bitEncode ((2, [], 1) : Input)) [] = true := by decide
example : check (bitEncode ((3, [], 1) : Input)) [] = false := by decide
example : check [true] [] = false := by decide

-- The noncanonical payload [false] also decodes to two processors.
example : check (delimit [false] ++ delimit [] ++ [true]) [] = true := by decide

-- Two rows cannot reuse a single slice of the budget.
example : check (bitEncode ((2, [(1, 1), (1, 1)], 1) : Input))
    (frames [bitEncode [0, 1, 0, 1, 1], bitEncode [0, 1, 0, 1, 1]]) = false := by decide

-- At time 2 a weight of 3 costs 6. The intermediate pair for the halved weight
-- must be (1, 2), even if a cheaper claim would fit in the budget.
example : check (bitEncode ((2, [(2, 3)], 6) : Input))
    (frames [bitEncode [0, 6, 0, 2, 6] ++ bitEncode [(1, 2)]]) = true := by decide
example : check (bitEncode ((2, [(2, 3)], 4) : Input))
    (frames [bitEncode [0, 4, 0, 2, 4] ++ bitEncode [(1, 1)]]) = false := by decide

-- Disjoint budget slices do not excuse a triple overlap. Starting the third task
-- at the common finish of the first two is allowed.
example : check (bitEncode ((2, [(1, 1), (1, 1), (1, 1)], 4) : Input))
    (frames [bitEncode [0, 1, 0, 1, 1], bitEncode [1, 2, 0, 1, 1],
      bitEncode [2, 3, 0, 1, 1]]) = false := by decide
example : check (bitEncode ((2, [(1, 1), (1, 1), (1, 1)], 4) : Input))
    (frames [bitEncode [0, 1, 0, 1, 1], bitEncode [1, 2, 0, 1, 1],
      bitEncode [2, 4, 1, 2, 2]]) = true := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorWeightedCompletionTime
