/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceApproximation

/-!
# A fixed frequency on the major arcs
-/

open MathlibExt.Combinatorics.PrimeWalk Filter

example {X : ℝ} (hx : 1 ≤ X) : Major X 1 := by
  refine ⟨1, norm_one, by simp, ?_, ?_⟩
  · simpa using one_le_pow₀ (n := 512) hx
  · simpa using (Real.exp_pos (-(X ^ 32))).le

example : ∀ᶠ X : ℝ in atTop, ‖twist X (-1)‖ ≤ 2 := by
  filter_upwards [twist_le_two] with _ h
  exact h (by simp)
