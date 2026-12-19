/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.InstitutionalIncentiveCostBounds
import Mathlib.Tactic.NormNum

/-! # Boundary and limiting cases for institutional incentive costs -/

namespace DomainsTest.Biology.Dynamics.InstitutionalIncentiveCostBounds

open Filter Topology
open Domains.Biology.Dynamics.InstitutionalIncentiveCost
open WantedExt.Biology.InstitutionalIncentiveCostWanted

-- At N = 2 the two initial states coincide. The upper and lower cost bounds agree.
example (reward : Bool) (β θ : ℝ) (hβ : 0 ≤ β) (hθ : 0 ≤ θ) :
    expectedCost reward 2 β (-1) θ = 4 * θ := by
  obtain ⟨hl, hu⟩ := (expectedCost_smooth_bounds_limits reward).2.1
    2 (by decide) β (-1) θ hβ (by norm_num) hθ
  norm_num [harmonic] at hl hu
  linarith

-- The two-sided weak-selection limit at N = 3 uses H₂ = 3/2 for either incentive.
example (reward : Bool) : Tendsto (fun β => expectedCost reward 3 β (-2) 2) (𝓝 0) (𝓝 27) := by
  convert (expectedCost_smooth_bounds_limits reward).2.2.2 3 (by decide) (-2) 2
    (by norm_num) (by norm_num) using 2
  norm_num [harmonic_succ]

-- At the donation-game threshold the limiting multiplier is 2 even under positive selection.
example : Tendsto (fun N : ℕ => expectedCost true N 3 (donationPayoffDifference N 2 1) 1 /
    ((N : ℝ) ^ 2 / 2 * (Real.log N + Real.eulerMascheroniConstant))) atTop (𝓝 2) := by
  simpa [one_add_one_eq_two] using (expectedCost_smooth_bounds_limits true).2.2.1.1
    2 1 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- Above the public-goods threshold the exponent remains negative, not positive.
example : Tendsto (fun N : ℕ => expectedCost false N 1 (publicGoodsPayoffDifference N 4 2 2) 2 /
    ((N : ℝ) ^ 2 * 2 / 2 * (Real.log N + Real.eulerMascheroniConstant)))
    atTop (𝓝 (1 + Real.exp (-1))) := by
  convert (expectedCost_smooth_bounds_limits false).2.2.1.2
    4 (by decide) 2 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    using 2
  norm_num

end DomainsTest.Biology.Dynamics.InstitutionalIncentiveCostBounds
