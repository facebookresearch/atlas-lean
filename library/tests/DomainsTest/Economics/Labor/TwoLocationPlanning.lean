/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Labor.TwoLocationPlanning
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Tests for the two-location planning problem

The helpers vanish at queue length `0`; in particular `offerProbHigh 0 = 0`, the totalised value
where the source sets the probability to `1`.

For `v > 0`, `g₁ ≥ 0`, `g₂ > 0` and `g₁ + g₂ ≤ 1`, through the specification:

* with half of the firms at location 2, the high queue is `2 g₂ / v`;
* for every split `0 < r < 1`, the planner's output is at most the measure `v` of firms.

For the general data `planningData`, outside those parameter ranges:

* with `g₂ = 0`, the high location adds nothing, and the output is that of a single location
  with queue `g₁ / (v (1 - r))`;
* with no firms, `v = 0`, the output is `0`.
-/

open MathlibExt.Economics.TwoLocationPlanningWanted Domains.Economics.Labor.TwoLocationPlanning

namespace DomainsTest.Economics.Labor.TwoLocationPlanning

-- The helpers vanish at queue length `0`.
example : hireProb 0 = 0 ∧ offerProbHigh 0 = 0 ∧ marginalMatch 0 = 0 := by
  simp [hireProb, offerProbHigh, marginalMatch]

variable (v g₁ g₂ : ℝ) (hv : 0 < v) (hg₁ : 0 ≤ g₁) (hg₂ : 0 < g₂) (hpop : g₁ + g₂ ≤ 1)

-- With half of the firms at location 2, the high queue is `2 g₂ / v`.
example : (twoLocationPlanning v g₁ g₂ hv hg₁ hg₂ hpop).1.queueHigh (1 / 2) = 2 * g₂ / v := by
  rw [(twoLocationPlanning v g₁ g₂ hv hg₁ hg₂ hpop).2.1 (1 / 2) ⟨by norm_num, by norm_num⟩]
  field_simp

-- For every split, the planner's output is at most the measure of firms.
example (r : ℝ) (hr : r ∈ Set.Ioo 0 1) :
    (twoLocationPlanning v g₁ g₂ hv hg₁ hg₂ hpop).1.planOutput r ≤ v := by
  rw [(twoLocationPlanning v g₁ g₂ hv hg₁ hg₂ hpop).2.2.2 r hr]
  have h₁ := Real.exp_pos (-(twoLocationPlanning v g₁ g₂ hv hg₁ hg₂ hpop).1.queueLow r)
  have h₂ := Real.exp_pos (-(twoLocationPlanning v g₁ g₂ hv hg₁ hg₂ hpop).1.queueHigh r)
  have hr₁ : 0 < 1 - r := by linarith [hr.2]
  nlinarith [mul_pos (mul_pos hr₁ hv) h₁, mul_pos (mul_pos hr.1 hv) h₂]

-- With `g₂ = 0`, the high location adds nothing to the output of the general data.
example (r : ℝ) :
    (planningData v g₁ 0).planOutput r = (1 - r) * v * (1 - Real.exp (-(g₁ / (v * (1 - r))))) := by
  simp [planningData, offerProbHigh]

-- With no firms, the output of the general data is `0`.
example (r : ℝ) : (planningData 0 g₁ g₂).planOutput r = 0 := by
  simp [planningData]

end DomainsTest.Economics.Labor.TwoLocationPlanning
