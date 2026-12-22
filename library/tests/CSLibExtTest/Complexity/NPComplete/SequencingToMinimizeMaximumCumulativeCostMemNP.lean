/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostMemNP

/-!
# Tests of the cumulative-cost verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCost

example : sequencingToMinimizeMaximumCumulativeCostDec ∈ Cslib.Complexity.NP :=
  sequencingToMinimizeMaximumCumulativeCost_mem_NP

private def accepts (i : SequencingToMinimizeMaximumCumulativeCostInstance) (g l : List ℕ) :=
  verify (bitEncode i, certificate i g l)

-- A negative bound does not constrain the empty prefix.
example : accepts ([], [], (0, 1)) [] [] = true := by decide
example : accepts ([(0, 3), (2, 0)], [(0, 1)], (0, 1)) [0, 1] [0, 1] = true := by decide

-- The final cost is zero in either order; the first prefix distinguishes them.
private def cancel : SequencingToMinimizeMaximumCumulativeCostInstance :=
  ([(2, 0), (0, 2)], [], (0, 0))

example : accepts cancel [0, 1] [0, 1] = false := by decide
example : accepts cancel [1, 0] [1, 0] = true := by decide

-- A repeated profitable task cannot replace an expensive task.
example : accepts cancel [1, 0] [1, 1] = false := by decide

-- Even a cost-feasible order must respect every edge and reject invalid endpoints.
example : accepts (cancel.1, [(0, 1)], (0, 0)) [1, 0] [1, 0] = false := by decide
example : accepts (cancel.1, [(2, 0)], (0, 0)) [1, 0] [1, 0] = false := by decide

-- Increasing ranks alone do not certify transitivity of the listed relation.
example : accepts ([(0, 0), (0, 0), (0, 0)], [(0, 1), (1, 2)], (0, 0))
    [0, 1, 2] [0, 1, 2] = false := by decide

-- A forged zero total, a boundary marker in the trace and an undecodable input all fail.
private def debit : SequencingToMinimizeMaximumCumulativeCostInstance := ([(1, 0)], [], (0, 0))

example : verify (bitEncode debit,
    delimit [] ++ delimit (bitEncode ((0, 0, 0) : ℕ × ℕ × ℕ))) = false := by decide
example : verify (bitEncode cancel, delimit [] ++ delimit [] ++ delimit []) = false := by decide
example : verify ([true], []) = false := by decide

end CSLibExtTest.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostMemNP
