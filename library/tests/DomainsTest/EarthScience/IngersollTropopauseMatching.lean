/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.IngersollTropopauseMatching
import Mathlib.Tactic.NormNum

/-!
# Saturated and partially saturated matching

Both numerical examples use the test function `ps t = 5 * t` at `T = 2`.
Halving humidity halves the optical depth and doubles the pressure scale.
-/

open EarthScience

-- At saturation the partial pressure is 10 and the optical depth is 2.
example :
    let p₀ : ℝ := 2 * 5 * 6 / (3 * 1 * 2 * 3)
    p₀ = 10 / 3 ∧ (8 : ℝ) / (2 * 1) = 2 ^ 4 / (1 + 5 * 2 / p₀) := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  apply ingersoll_tropopause_matching (F := 8) (σ := 1) (T := 2) (τ := 2)
    (K := 2) (m := 5) (mv := 3) (g := 6) (μ := 1) (pv := 10) (ps := fun t => 5 * t)
  all_goals norm_num

-- With humidity 1/2, reusing the saturated pressure scale would give the wrong flux.
example :
    let p₀ : ℝ := 2 * 5 * 6 / (3 * (1 / 2) * 2 * 3)
    p₀ = 20 / 3 ∧
      (64 / 5 : ℝ) / (2 * 1) = 2 ^ 4 / (1 + 5 * 2 / p₀) ∧
      (64 / 5 : ℝ) / (2 * 1) ≠ 2 ^ 4 / (1 + 5 * 2 / (10 / 3)) := by
  dsimp only
  refine ⟨by norm_num, ?_, by norm_num⟩
  apply ingersoll_tropopause_matching (F := 64 / 5) (σ := 1) (T := 2) (τ := 1)
    (K := 2) (m := 5) (mv := 3) (g := 6) (μ := 1 / 2) (pv := 5) (ps := fun t => 5 * t)
  all_goals norm_num
