/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsMemNP

/-!
# Three-job multiprocessor-task verifier tests

Job zero needs both machines 1 and 2, then machine 3. Job one needs machine 2 and job two
has a zero-length operation on machine 1. The bound is tight.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobs

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance)
open MetaMathlibExt.BitstringEncoding (bitEncode)

private def instanceBits := bitEncode ((3, [[(2, [1, 2]), (1, [3])], [(1, [2])], [(0, [1])]], 3) :
  MPMJobShopInstance)

private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

private def accepts (rows : List Row) := verify (instanceBits, bitEncode rows)

-- A zero-length operation strictly inside another task's interval consumes no machine time.
example : accepts [(0, 0, 1, 0, 2), (0, 1, 2, 2, 3), (1, 0, 1, 2, 3), (2, 0, 1, 1, 1)] = true := by
  decide +kernel

-- Dropping the last operation breaks successor coverage.
example : accepts [(0, 0, 1, 0, 2), (1, 0, 1, 2, 3), (2, 0, 1, 1, 1)] = false := by
  decide +kernel

-- Job one cannot start at time 1: job zero still occupies machine 2.
example : accepts [(0, 0, 1, 0, 2), (0, 1, 2, 2, 3), (1, 0, 1, 1, 2), (2, 0, 1, 1, 1)] = false := by
  decide +kernel

-- Disjoint machines do not remove the precedence constraint within job zero.
example : accepts [(0, 0, 1, 0, 2), (0, 1, 2, 1, 2), (1, 0, 1, 2, 3), (2, 0, 1, 1, 1)] = false := by
  decide +kernel

example : verify ([true], []) = false := by decide

example : multiprocessorTaskJobShopThreeJobsDec ∈ Cslib.Complexity.NP :=
  multiprocessorTaskJobShopThreeJobs_mem_NP

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobs
