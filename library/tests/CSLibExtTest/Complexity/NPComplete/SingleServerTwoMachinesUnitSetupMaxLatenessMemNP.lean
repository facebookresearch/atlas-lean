/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMaxLatenessMemNP

/-!
# Tests for the NP membership of `P2;S1|s_i=1|Lmax`

Two jobs with processing time `1` and due date `3`, and the bound `K = 0`: the first job is set
up on machine `0` during `[0, 1)` and completes at `2`, and the second is set up on machine `1`
during `[1, 2)` and completes at `3`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMaxLateness

open MetaMathlibExt.BitstringEncoding

example : singleServerTwoMachinesUnitSetupMaxLatenessDec ∈ Cslib.Complexity.NP :=
  singleServerTwoMachinesUnitSetupMaxLateness_mem_NP

-- Two jobs `(p, d) = (1, 3)` and the bound `K = 0`, encoded as `(K⁺, K⁻) = (0, 0)`.
private def twoJobs : SingleServerTwoMachinesUnitSetupMaxLatenessInstance :=
  ([(1, 3), (1, 3)], (0, 0))

-- The rows `((k, m), (t, c))` of the schedule above.
private def rowsOk : List ((ℕ × ℕ) × (ℕ × ℕ)) := [((0, 0), (0, 2)), ((1, 1), (1, 3))]

-- The verifier accepts the encoded schedule.
example : verify (bitEncode twoJobs, bitEncode rowsOk) = true := by
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Both setups at time `0` need the single server at once, even on different machines.
example : check twoJobs [((0, 0), (0, 2)), ((1, 1), (0, 2))] = false := by decide

-- On the same machine, the occupation intervals `[0, 2)` and `[1, 3)` overlap.
example : check twoJobs [((0, 0), (0, 2)), ((1, 0), (1, 3))] = false := by decide

-- Repeating an index cannot excuse a collision: the second row must record `1`.
example : check twoJobs [((0, 0), (0, 2)), ((0, 0), (0, 2))] = false := by decide

-- With `K = -1`, encoded as `(0, 1)`, the lateness `3 - 3 = 0` of the second job exceeds the bound
-- by one.
example : check ([(1, 3), (1, 3)], (0, 1)) rowsOk = false := by decide

-- A completion time other than `t + 1 + p`, and a machine other than `0` and `1`, are rejected.
example : check twoJobs [((0, 0), (0, 3)), ((1, 1), (1, 3))] = false := by decide
example : check twoJobs [((0, 2), (0, 2)), ((1, 1), (1, 3))] = false := by decide

-- An instance without jobs is malformed, and a missing row is rejected.
example : check ([], (0, 0)) [] = false := by decide
example : check twoJobs [((0, 0), (0, 2))] = false := by decide

-- Bit strings that do not decode are rejected.
example : verify ([true], []) = false := by decide
example : verify (bitEncode twoJobs, [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMaxLateness
