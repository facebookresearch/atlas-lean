/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobsMemNP

/-!
# Tests for the unit flow shop verifier with a late-job budget

Check the decision problem's NP statement, the deadline and precedence boundaries, invalid
chain data, and a collision between two binary representations of the same machine slot.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitFlowShopChainsLateJobsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobs

example : unitFlowShopChainsLateJobsDec ∈ Cslib.Complexity.NP := unitFlowShopChainsLateJobs_mem_NP

private def accepts (i : Input) (c : Certificate) := verify (bitEncode i, bitEncode c)

private theorem accepts_iff (i : Input) (u v late : List ℕ) :
    accepts i (u, v, late) = true ↔ Valid i u v late :=
  verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)

-- An empty shop needs no exceptions.
example : accepts ([], [], 0) ([], [], []) = true := by simp [accepts_iff, Valid]

-- Both operations of the first job precede the second job. Only the latter finishes late.
example : accepts ([2, 3], [(0, 1)], 1) ([0, 2], [1, 3], [3]) = true := by
  simp [accepts_iff, Valid, Timed]

example : accepts ([2, 3], [(0, 1)], 0) ([0, 2], [1, 3], [3]) = false := by
  rw [← Bool.not_eq_true, accepts_iff]
  simp [Valid]

example : accepts ([2, 3], [(0, 1)], 1) ([0, 2], [1, 3], [1]) = false := by
  rw [← Bool.not_eq_true, accepts_iff]
  simp [Valid]

-- Overlap between machines is allowed unless a chain forbids it.
example : accepts ([2, 3], [], 0) ([0, 1], [1, 2], []) = true := by
  simp [accepts_iff, Valid]

example : accepts ([2, 3], [(0, 1)], 0) ([0, 1], [1, 2], []) = false := by
  rw [← Bool.not_eq_true, accepts_iff]
  simp [Valid, Timed]

-- A missing endpoint and a fork are invalid even when the listed jobs all finish on time.
example : accepts ([2], [(0, 1)], 0) ([0], [1], []) = false := by
  rw [← Bool.not_eq_true, accepts_iff]
  simp [Valid, Timed]

example : accepts ([2, 4, 5], [(0, 1), (0, 2)], 0) ([0, 2, 3], [1, 3, 4], []) = false := by
  rw [← Bool.not_eq_true, accepts_iff]
  simp [Valid]

-- The noncanonical code [false] and the canonical code [false, true] both denote time 2.
example : distinctTimes (delimit [false] ++ delimit [false, true]) = false := by
  rw [← Bool.not_eq_true, distinctTimes_iff (ts := [2, 2]) (by decide)]
  decide

example (w : List Bool) : verify ([true], w) = false := by
  have h : bitDecode (α := Input) [true] = none := rfl
  simp [verify, h]

end CSLibExtTest.Complexity.NPComplete.UnitFlowShopChainsLateJobsMemNP
