/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesTotalTardinessMemNP

/-! # Tests for the three-machine total tardiness verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesTotalTardiness

open MetaMathlibExt.BitstringEncoding

example : robotFlowShopThreeMachinesTotalTardinessDec ∈ Cslib.Complexity.NP :=
  robotFlowShopThreeMachinesTotalTardiness_mem_NP

-- No jobs and a truncated input have different answers even with the same empty witness.
example : checkSchedule (bitEncode (([], 0) : Input), []) = true := by decide
example : checkSchedule ([true], []) = false := by decide

-- A zero-duration trip occupies no time, even inside another trip. Touching endpoints are legal.
example : apart 3 0 2 4 = true := by decide
example : apart 2 2 4 1 = true := by decide
example : apart 2 3 4 1 = false := by decide

-- Completion at 5 with due date 3 consumes two units beyond the previous budget.
example : fits (1, 1, 3, 1) 6 4 ⟨0, 1, 2, 3, 4, 6⟩ = true := by decide
example : fits (1, 1, 3, 1) 6 4 ⟨0, 1, 2, 3, 4, 5⟩ = false := by decide
example : fits (1, 1, 3, 2) 6 4 ⟨0, 1, 2, 3, 4, 6⟩ = false := by decide

-- Identical on-time jobs can share a budget, but not an operation start.
private def duplicateJobs : Input := ([(0, 0, 5, 1), (0, 0, 5, 1)], 0)

example : checkSchedule (bitEncode duplicateJobs, certificate (n := 2)
    (fun j => ⟨j, j.val + 1, j.val + 1, j.val + 2, j.val + 2, 0⟩)) = true := by decide +kernel

example : checkSchedule (bitEncode duplicateJobs, certificate (n := 2)
    (fun _ => ⟨0, 1, 1, 2, 2, 0⟩)) = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesTotalTardiness
