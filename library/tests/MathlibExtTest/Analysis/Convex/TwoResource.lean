/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.TwoResource
import Mathlib.Tactic

open MathlibExt.Analysis.Convex.TwoResource

namespace MathlibExtTest.TwoResource

-- The resource that is abundant carries zero price at (1,3), and the optimum is pure.
example (x y : ℝ) :
    (0 ≤ x ∧ 0 ≤ y ∧ 4 * x + y ≤ 1 ∧ x + 2 * y ≤ 3) ∧ 2 * x + y = capacityValue 1 3 ↔
    x = 0 ∧ y = 1 := by
  have h := (optimal_mix 1 3 (by norm_num) (by norm_num)).2 x y
  norm_num [Prod.ext_iff] at h ⊢
  exact h

-- At (1,2), v=1/7 is interior to the full dual segment, not one of its two vertices.
example : ∀ B F : ℝ, 0 ≤ B → 0 ≤ F →
    capacityValue B F ≤ capacityValue 1 2 + (B - 1) * (5 / 7) + (F - 2) * (1 / 7) := by
  have h := (transition_prices 1 (5 / 7) (1 / 7) (by norm_num)).1.mpr (by norm_num)
  simpa using h

-- Though a zero endowment gives no output, it does not force the dual prices to be zero.
example : capacityValue 0 0 = 0 ∧ ∀ B F : ℝ, 0 ≤ B → 0 ≤ F →
    capacityValue B F ≤ 10 * B + 10 * F := by
  refine ⟨by norm_num [capacityValue], ?_⟩
  have h := (supporting_iff 0 0 10 10 (by norm_num) (by norm_num)).2 (by norm_num [capacityValue])
  intro B F hB hF
  simpa only [show capacityValue 0 0 = 0 by norm_num [capacityValue], zero_add, sub_zero,
    mul_comm B, mul_comm F] using h B F hB hF

-- At the printed capacities (6,5), half of output should come from each activity. Pricing the
-- first resource with probability 9/14 equalizes both pure activities at load 1/4.
example (t s : ℝ) :
    s * (2 * (1 / 2) / 6 + (1 - 1 / 2) / 6) +
      (1 - s) * ((1 / 2) / (2 * 5) + 2 * (1 - 1 / 2) / 5) = 1 / 4 ∧
    (9 / 14) * (2 * t / 6 + (1 - t) / 6) +
      (1 - 9 / 14) * (t / (2 * 5) + 2 * (1 - t) / 5) = 1 / 4 := by
  constructor <;> ring

end MathlibExtTest.TwoResource
