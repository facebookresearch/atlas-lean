/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Robustness.SDPDescent
import Mathlib.Tactic.NormNum

open Cslib.MachineLearning.Robustness
open scoped RealInnerProductSpace

-- At distance 15, the first coordinate direction attains the minimum alignment.
-- Check both endpoints of the allowed interval for the distance estimate.
example :
    let μ : EuclideanSpace ℝ (Fin 4) := !₂[1, 4, 8, 12]
    let g : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
    ∀ s : ℝ, s = 57 / 4 ∨ s = 75 / 4 →
      ‖(s / 20) • g - μ‖ ^ 2 ≤ (1 - 1 / 500) * (15 : ℝ) ^ 2 := by
  intro μ g s hs
  have hμ : ‖μ‖ = 15 := by
    norm_num [μ, EuclideanSpace.norm_eq, Fin.sum_univ_succ, Real.sqrt_eq_iff_mul_self_eq]
  have hg : ‖g‖ = 1 := by simp [g, EuclideanSpace.single]
  have hinner : ⟪g, μ⟫ = 1 := by simp [g, EuclideanSpace.inner_single_left, μ]
  have hinterval : 19 * (15 : ℝ) / 20 ≤ s ∧ s ≤ 5 * 15 / 4 := by
    rcases hs with rfl | rfl <;> norm_num
  simpa only [zero_add, zero_sub, norm_neg, hμ] using
    sdpDescent_step_contraction (by decide) 0 μ g s (by simp [hμ])
      (by simpa [hμ] using hinterval.1) (by simpa [hμ] using hinterval.2)
      hg (by norm_num [hμ, hinner])
