/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobsMemNP

/-!
# Tests of the job-shop late-weight verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobs

open BitstringEncoding

example : jobShopFixedJobsWeightedLateJobsDec 3 ∈ Cslib.Complexity.NP :=
  jobShopFixedJobsWeightedLateJobs_mem_NP 3 (by decide)

-- One job changes machine after a zero-length operation. Finishing at time 3
-- incurs weight 2 only if the due date is earlier.
private def sample (d K : ℕ) : Input := ((2, [[(0, 1), (2, 2)]], K), [(1, d, 2)], [])

private def times (L : List ℕ) :=
  bitEncode ((L, [[(1, 1), (1, 3)]]) : List ℕ × List (List (ℕ × ℕ)))

-- Reducing the nested frame loops traverses the fully delimited sample.
set_option maxRecDepth 8192

example : verify 1 (bitEncode (sample 3 0), times [0, 1]) = true := by decide
example : verify 1 (bitEncode (sample 2 1), times [0, 1]) = false := by decide
example : verify 1 (bitEncode (sample 2 2), times [1, 0]) = true := by decide

-- The certificate cannot hide the late operation by skipping its index.
example : verify 1 (bitEncode (sample 2 0), times [0]) = false := by decide

-- Two zero-duration operations on a common machine still need distinct starts.
private def shared (s : ℕ) : Bits :=
  let i : Input := ((1, [[(0, 1)], [(0, 1)]], 0), [(0, 1, 1), (0, 1, 1)], [])
  delimit (bitEncode i) ++ bitEncode ([0], [[(0, 0)], [(s, s)]])

example : pairTest 0 1 (shared 0) 0 0 = false := by decide
example : pairTest 0 1 (shared 1) 0 0 = true := by decide

-- Truncated instance and index-list frames are rejected.
example : verify 3 ([true], times [0, 1]) = false := by decide
example : verify 1 (bitEncode (sample 3 0), delimit [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobs
