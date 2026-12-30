/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletionMemNP

/-! # Tests for the weighted completion schedule certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion

open MetaMathlibExt.BitstringEncoding (bitEncode)

example : mpmParallelTwoMachinesUnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  mpmParallelTwoMachinesUnitChainsWeightedCompletion_mem_NP

private def check (i : Input) (s : List Row) := checkRows (bitEncode i) (bitEncode s)

-- There is no initial row in the empty schedule.
example : check (((2, [], 0), []), []) [] = true := by decide

-- Kernel reduction traverses the nested delimiters of the two-job inputs.
set_option maxRecDepth 4096

private def chain (K : ℕ) : Input := (((2, [[(1, [1])], [(1, [2])]], K), [(0, 1)]), [3, 5])

-- The weighted sum is 3 + 2 * 5. Understating the second subtotal must not buy slack.
example : check (chain 13) [((0, 0), (1, 0)), ((1, 3), (2, 1))] = true := by decide
example : check (chain 12) [((0, 0), (1, 0)), ((1, 3), (2, 1))] = false := by decide
example : check (chain 12) [((0, 0), (1, 0)), ((1, 2), (2, 1))] = false := by decide

-- An index cannot skip a charge, and simultaneous jobs must still respect arcs.
example : check (chain 13) [((1, 0), (1, 0)), ((1, 0), (2, 1))] = false := by decide
example : check (chain 13) [((0, 0), (1, 0)), ((1, 3), (2, 0))] = false := by decide

-- A zero weight allows completion after the numerical bound, but not a machine collision.
private def freeJobs : Input := (((2, [[(1, [1])], [(1, [1])]], 0), []), [0, 0])

example : check freeJobs [((0, 0), (1, 0)), ((1, 0), (1, 1))] = true := by decide
example : check freeJobs [((0, 0), (1, 0)), ((1, 0), (1, 0))] = false := by decide
example : check freeJobs [((0, 0), (1, 0)), ((1, 0), (2, 0))] = false := by decide

end MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion
