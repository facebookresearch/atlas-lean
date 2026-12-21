/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardinessMemNP

/-! # Certificate checks for MPT open-shop total tardiness -/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness

example : multiprocessorTaskOpenShopChainsTardinessDec ∈ Cslib.Complexity.NP :=
  multiprocessorTaskOpenShopChainsTardiness_mem_NP

-- Two chained jobs with one shared machine. The second finishes one unit late.
private def twoJobs : Input := (2, [[0]], [([1], 1), ([1], 1)], [(0, 1)], 1)

example : check twoJobs ([0, 1, 2], [[0], [1]], [0, 1]) := by
  simp [check, Covers, Below, stages, arcs, ordered, separated, start, budget, twoJobs, List.getD]

-- A missing index cannot hide an operation from the pairwise checks.
example : ¬ check twoJobs ([0], [[0], [0]], [0, 0]) := by
  intro h
  have := h.2.1.2 0 (by simp) (by decide)
  simp at this

-- Reversing the two starts respects the capacity constraint but violates precedence.
example : ¬ ordered twoJobs ([0, 1, 2], [[1], [0]], [1, 0]) := by
  simp [ordered, Below, twoJobs, start, List.getD]

-- A short row does not hide a machine conflict: absent entries also start at zero.
example : ¬ separated twoJobs ([0, 1, 2], [[0], []], [0, 0]) := by
  simp [separated, Below, twoJobs, start, List.getD]

-- An understated allowance fails even though its sum is within the bound.
example : ¬ budget twoJobs ([0, 1, 2], [[0], [1]], [0, 0]) := by
  simp [budget, Below, twoJobs, start, List.getD]

-- With no jobs or arcs, even the empty machine set is allowed as a stage.
example : check (2, [[]], [], [], 0) ([0, 1], [], []) := by
  simp [check, Covers, Below, stages, arcs, ordered, separated, budget, List.getD]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness
