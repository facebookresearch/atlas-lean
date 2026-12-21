/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespanMemNP

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespan

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance)
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)

example : multipurposeParallelMachinesMakespanDec ∈ Cslib.Complexity.NP :=
  multipurposeParallelMachinesMakespan_mem_NP

private def jobs : MPMJobShopInstance := (3, [[(2, [3])], [(2, [3])]], 4)

-- Half-open intervals may meet. The two identical jobs must still be distinguished.
example :
    verify (bitEncode jobs, bitEncode ([(1, 3, 0, 2), (2, 3, 2, 4)] : List Entry)) = true := by
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : check jobs [(1, 3, 0, 2), (2, 3, 1, 3)] = false := by decide
example : check jobs [(1, 3, 0, 2), (1, 3, 0, 2)] = false := by decide
example : check jobs [(1, 3, 0, 2)] = false := by decide
example : check jobs [(1, 3, 0, 2), (2, 2, 0, 2)] = false := by decide
example : check jobs [(1, 3, 0, 2), (2, 3, 2, 3)] = false := by decide

-- A zero-length operation occupies no time, even inside another interval.
example : check (1, [[(2, [1])], [(0, [1])]], 2) [(1, 1, 0, 2), (2, 1, 1, 1)] = true := by
  decide

example : check (1, [], 0) [] = true := by decide
example : check (0, [], 0) [] = false := by decide
example : check (1, [[(0, [1, 2])]], 0) [(1, 1, 0, 0)] = false := by decide
example : verify ([true], []) = false := by decide
example : verify (bitEncode ((1, [], 0) : MPMJobShopInstance), [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespan
