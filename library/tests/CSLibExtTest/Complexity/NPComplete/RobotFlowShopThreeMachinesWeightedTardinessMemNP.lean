/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardinessMemNP

/-! # Certificate checks for weighted tardiness on the three-machine robot flow shop -/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardiness

example : robotFlowShopThreeMachinesWeightedTardinessDec ∈ Cslib.Complexity.NP :=
  robotFlowShopThreeMachinesWeightedTardiness_mem_NP

-- No jobs, no cost, but the two endpoint records still have to agree.
example : Accept ([], 0) (issue []) := by
  simp [Accept, issue, stamp, Walk, Link, cost, dummy]

-- Both transports take zero time. Completion at 3 with due date 1 gives a tardiness of 2.
-- The weight 3 has two set bits, so the multiplication trace visits (1, 2).
private def sample (z : ℕ) : Record := ((0, 1, 1, 2, 2), (0, 0), 2, z, [(1, 2)])

example : Accept ([(0, 0, 1, 3)], 6) (issue [sample 6]) := by
  simp [Accept, issue, sample, stamp, Walk, Link, cost, dummy, Fits, Digit]

-- A forged product fails even when it passes the budget comparison.
example : ¬ Fits (0, 0, 1, 3) (sample 5) := by
  simp [Fits, sample, Walk, cost, Digit]

-- Identical rows get different suffix counts, so repeating a schedule is not allowed.
example : ¬ Accept ([(0, 0, 1, 3), (0, 0, 1, 3)], 12) (issue [sample 6, sample 6]) := by
  intro h
  have bad := h.2.2.2 _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact bad.elim (by decide) (fun hs => hs.1 rfl)

example : Apart 2 0 1 4 := .inl rfl

example : ¬ Apart 2 1 1 4 := by unfold Apart; decide

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardiness
