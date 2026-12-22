/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTimeMemNP

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTime

open MetaMathlibExt.BitstringEncoding

example : threeProcessorOneResourceTotalCompletionTimeDec ∈ Cslib.Complexity.NP :=
  threeProcessorOneResourceTotalCompletionTime_mem_NP

-- Empty schedule: all capacity checks are vacuous, but the objective still needs its tally.
example : verify (bitEncode ((3, 1, [1], [], 1) : Inst), bitEncode (certificate [])) = true := by
  decide

-- Consecutive slots meet the objective exactly. Sharing a slot exceeds the resource bound.
private def input := bitEncode ((3, 1, [1], [[1], [1]], 3) : Inst)

example : verify (input, bitEncode (certificate [(1, 1), (2, 1)])) = true := by decide +kernel
example : verify (input, bitEncode (certificate [(1, 1), (1, 1)])) = false := by decide +kernel

-- A gap raises the total to four; a zero completion time cannot compensate for it.
example : verify (input, bitEncode (certificate [(1, 1), (3, 1)])) = false := by decide +kernel
example : verify (input, bitEncode (certificate [(0, 1), (3, 1)])) = false := by decide +kernel

-- A false summand cannot hide the late completion, even if the supplied total is consistent.
example : verify (input, bitEncode (([(1, 1), (3, 1)], (3, [1, 2]),
    (certificate [(1, 1), (3, 1)]).2.2) : Cert)) = false := by decide +kernel

-- Four simultaneous zero-demand jobs violate only the processor limit.
example : verify (bitEncode ((3, 1, [1], [[0], [0], [0], [0]], 4) : Inst),
    bitEncode (certificate [(1, 0), (1, 0), (1, 0), (1, 0)])) = false := by decide +kernel

-- An implicit high bit in a noncanonical payload counts in the sum.
example : sumOK (delimit [false] ++ delimit [true] ++ delimit [true]) = true := by decide +kernel

example : verify ([true], bitEncode (certificate [])) = false := by decide +kernel
example : verify (input, [true]) = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTime
