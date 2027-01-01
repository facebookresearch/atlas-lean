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
open JobShopFixedJobsWeightedTardiness (WellFormed)

example : jobShopFixedJobsWeightedLateJobsDec 3 ∈ Cslib.Complexity.NP :=
  jobShopFixedJobsWeightedLateJobs_mem_NP 3

-- Run the decoded test on the same framed input as `mem_NP_of_polyRaw`.
private def verifyBits (k : ℕ) (x w : List Bool) : Bool :=
  (bitDecode (α := Input × Table) (delimit x ++ w)).elim false (inspect k)

-- One job changes machine after a zero-length operation. Finishing at time 3
-- incurs weight 2 only if the due date is earlier.
private def sample (d K : ℕ) : Input := ((2, [[(0, 1), (2, 2)]], K), [(1, d, 2)], [])

private def times : Table := [[(1, 1), (1, 3)]]

example : verifyBits 1 (bitEncode (sample 3 0)) (bitEncode times) = true := by decide +kernel
example : verifyBits 1 (bitEncode (sample 2 0)) (bitEncode times) = false := by decide +kernel
example : verifyBits 1 (bitEncode (sample 2 1)) (bitEncode times) = false := by decide +kernel
example : verifyBits 1 (bitEncode (sample 2 2)) (bitEncode times) = true := by decide +kernel

-- The accepted table gives a well-formed feasible instance.
example : WellFormed 1 (sample 3 0) ∧ JobShopFixedJobsWeightedLateJobsFeasible (sample 3 0) :=
  sound (sample 3 0) times (by decide +kernel)

-- The listed finish times are not used: the verifier computes the late finish at time 3 itself.
example : inspect 1 (sample 2 0, [[(1, 1), (1, 2)]]) = false := by decide +kernel
example : inspect 1 (sample 3 0, [[(1, 7), (1, 0)]]) = true := by decide +kernel

-- A table that omits the second operation proposes time 0 for it, before the first one ends.
example : inspect 1 (sample 3 0, [[(1, 1)]]) = false := by decide +kernel

-- Two zero-duration operations on a common machine still need distinct starts.
private def shared (s : ℕ) (pairs : List (ℕ × ℕ)) : Input × Table :=
  (((1, [[(0, 1)], [(0, 1)]], 0), [(0, 1, 1), (0, 1, 1)], pairs), [[(0, 0)], [(s, s)]])

example : scheduleTest (shared 0 []) = false := by decide +kernel
example : scheduleTest (shared 1 []) = true := by decide +kernel
example : inspect 2 (shared 1 []) = true := by decide +kernel

-- The second job may wait for the first one, but not the other way round.
example : inspect 2 (shared 1 [(0, 1)]) = true := by decide +kernel
example : inspect 2 (shared 1 [(1, 0)]) = false := by decide +kernel

-- Reflexive pairs, pairs that are not transitive and consecutive operations on one machine are
-- malformed.
example : shopTest 1 ((1, [[(0, 1)]], 0), [(0, 0, 0)], [(0, 0)]) = false := by decide +kernel
example : shopTest 3 ((1, [[(0, 1)], [(0, 1)], [(0, 1)]], 0),
    [(0, 0, 0), (0, 0, 0), (0, 0, 0)], [(0, 1), (1, 2)]) = false := by decide +kernel
example : shopTest 1 ((1, [[(0, 1), (0, 1)]], 0), [(0, 0, 0)], []) = false := by decide +kernel

-- Undecodable instances and undecodable tables are rejected.
example : verifyBits 3 [true] (bitEncode times) = false := by decide +kernel
example : verifyBits 1 (bitEncode (sample 3 0)) [true] = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobs
