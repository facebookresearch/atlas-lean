/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMemNP

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobs

open MetaMathlibExt.Complexity.NPComplete.JobShopScheduling
open MetaMathlibExt.BitstringEncoding (bitEncode)

example : threeProcessorJobShopThreeJobsDec ∈ Cslib.Complexity.NP :=
  threeProcessorJobShopThreeJobs_mem_NP

private def input := bitEncode ((3, [[(0, 1), (1, 2)], [(1, 1)], [(1, 3)]], 2) :
  JobShopSchedulingInstance)

private abbrev Fields := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

-- The first task takes no time. Its successor may start immediately on another processor.
private def witness (s : ℕ) := bitEncode ([(0, 0, 1, 0, 0, 1), (0, 1, 2, 0, 1, 2),
  (1, 0, 1, s, s + 1, 1), (2, 0, 1, 0, 1, 3)] : List Fields)

example : verify (input, witness 1) = true := by decide +kernel

-- The zero-duration task still reserves its start time on processor 1.
example : verify (input, witness 0) = false := by decide +kernel

-- All three first tasks are present but job 0 is missing its successor.
example : verify (input, bitEncode ([(0, 0, 1, 0, 0, 1), (1, 0, 1, 1, 2, 1),
    (2, 0, 1, 0, 1, 3)] : List Fields)) = false := by decide +kernel

example : verify ([true], witness 1) = false := by decide +kernel
example : verify (input, [true]) = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobs
