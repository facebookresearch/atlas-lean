/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.OffPatchContourShift
import MathlibExt.Analysis.Complex.WindingNumber
import Mathlib.Tactic.NormNum

/-! # Tests for a contour shift with two complex coordinates -/

open Complex Metric

local notation "z₀" => (fun _ : Fin 1 => (1 : ℂ))

/-- At index zero the constant function gives the same nonzero integral on both paths. -/
example :
    (∫ᶜ w in circlePath 0 1, w⁻¹ • ContinuousLinearMap.id ℂ ℂ) = 2 * Real.pi * I ∧
    (∫ᶜ w in circlePath 0 3, w⁻¹ • ContinuousLinearMap.id ℂ ℂ) = 2 * Real.pi * I := by
  rw [curveIntegral_circlePath, curveIntegral_circlePath]
  have h : (∮ w in C(0, 1), w⁻¹) = ∮ w in C(0, 3), w⁻¹ := by
    simpa using OffPatch.shift (d := 2) le_rfl (z₀, 2) (by simp) {z₀} (by simp)
      1 3 one_pos (by norm_num) (by norm_num) (fun _ => 1) Set.univ isOpen_univ
      (Set.subset_univ _) (differentiableOn_const _) z₀ (by simp) 0
  rw [← h, and_self]
  simpa using circleIntegral.integral_sub_inv_of_mem_ball (c := 0) (mem_ball_self one_pos)

/-- The joint domain can exclude the entire hyperplane where the last coordinate vanishes. -/
example : (∮ w in C(0, 1), (1 + w⁻¹) * w ^ (-3 : ℤ)) =
    ∮ w in C(0, 3), (1 + w⁻¹) * w ^ (-3 : ℤ) := by
  refine OffPatch.shift (d := 2) le_rfl (z₀, 2) (by simp) {z₀} (by simp)
    1 3 one_pos (by norm_num) (by norm_num) (fun q => q.1 0 + q.2⁻¹) {q | q.2 ≠ 0}
    (isOpen_ne_fun continuous_snd continuous_const)
    (fun _ h => norm_pos_iff.mp (one_pos.trans_le h.2.1)) ?_ z₀ (by simp) 2
  exact DifferentiableOn.fun_add (by fun_prop)
    (differentiable_snd.differentiableOn.fun_inv fun _ h => h)
