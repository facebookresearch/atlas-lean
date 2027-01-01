/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Labor.MarginalOutput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Marginal output when every worker applies twice

At an equal split of two units of firms, each location has unit mass. The high queue is one,
and the low queue consists of the workers who receive no high offer.
-/

open MathlibExt.Economics.TwoLocationPlanningWanted Domains.Economics.Labor.TwoLocationPlanning

namespace DomainsTest.Economics.Labor.TwoLocationPlanning

-- Check both closed population bounds and recover the derivative before division by `v`.
example :
    let d := planningData 2 0 1
    DifferentiableAt ℝ d.planOutput (1 / 2) ∧
      deriv d.planOutput (1 / 2) = 2 * (-marginalMatch (Real.exp (-1)) +
        marginalMatch 1 * (1 - Real.exp (-Real.exp (-1)))) := by
  let d := planningData 2 0 1
  have high : d.queueHigh (1 / 2) = 1 := by norm_num [d, planningData]
  have low : d.queueLow (1 / 2) = Real.exp (-1) := by
    norm_num [d, planningData, offerProbHigh]
  have h := marginalOutput 2 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (1 / 2) (by constructor <;> norm_num)
  refine ⟨h.1, ?_⟩
  have hd : (1 / 2) * deriv d.planOutput (1 / 2) = -marginalMatch (d.queueLow (1 / 2)) +
      marginalMatch (d.queueHigh (1 / 2)) * (1 - Real.exp (-d.queueLow (1 / 2))) := h.2
  rw [high, low] at hd
  linarith only [hd]

end DomainsTest.Economics.Labor.TwoLocationPlanning
