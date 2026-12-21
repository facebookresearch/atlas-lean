/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.DiscreteBoundaryValueStability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathlibExt.Analysis.Numerical

open Filter Asymptotics
open scoped Topology

private noncomputable def twice : ℝ ≃L[ℝ] ℝ where
  toLinearEquiv :=
    { toFun := fun x ↦ 2 * x
      invFun := fun x ↦ x / 2
      left_inv := by intro x; ring
      right_inv := by intro x; ring
      map_add' := by intro x y; ring
      map_smul' := by intro c x; simp [smul_eq_mul, mul_left_comm] }
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_id.div_const 2

private theorem twice_apply (x : ℝ) : twice x = 2 * x := rfl

private theorem twice_symm_apply (x : ℝ) : twice.symm x = x / 2 := rfl

private theorem twice_inverse_norm : ‖(twice.symm : ℝ →L[ℝ] ℝ)‖ = 1 / 2 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    change ‖twice.symm x‖ ≤ _
    rw [twice_symm_apply, Real.norm_eq_abs, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
      Real.norm_eq_abs, div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm]
  · have h := (twice.symm : ℝ →L[ℝ] ℝ).le_opNorm 1
    change ‖twice.symm (1 : ℝ)‖ ≤ ‖(twice.symm : ℝ →L[ℝ] ℝ)‖ * ‖(1 : ℝ)‖ at h
    simpa [twice_symm_apply, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ) / 2)]
      using h

-- The discrete solution of `2x = 4` is 2. The representative 3 gives residual 2
-- and signed error 1. Using the forward map in place of the inverse gives 4.
example : (3 : ℝ) - twice.symm 4 = 1 := by
  rw [discrete_error_eq_inverse_residual twice 3 4, twice_apply, twice_symm_apply]
  norm_num

-- The inverse norm is 1/2, and the bound is sharp on this nonzero residual.
example : ‖(3 : ℝ) - twice.symm 4‖ ≤ 1 := by
  have h := norm_discrete_error_le twice 3 4
  rw [twice_inverse_norm, twice_apply] at h
  norm_num at h
  exact h

-- For representatives `h/2` and right-hand side 0 the residual tends to zero.
example : Tendsto (fun h : ℝ ↦ ‖h / 2 - twice.symm 0‖) (𝓝 0) (𝓝 0) := by
  have hc : Tendsto (fun h : ℝ ↦ ‖twice (h / 2) - 0‖) (𝓝 0) (𝓝 0) := by
    have he (h : ℝ) : twice (h / 2) - 0 = h := by rw [twice_apply]; ring
    have hid : Tendsto (fun h : ℝ ↦ h) (𝓝 0) (𝓝 0) := tendsto_id
    simpa only [he, norm_zero] using hid.norm
  exact consistency_stability_convergence (X := fun _ : ℝ ↦ ℝ) (Y := fun _ : ℝ ↦ ℝ)
    (fun _ ↦ twice) (fun h ↦ h / 2) (fun _ ↦ 0)
    (Eventually.of_forall fun _ ↦ twice_inverse_norm.le) hc

-- The same concrete family retains a first-order error estimate.
example : (fun h : ℝ ↦ ‖h / 2 - twice.symm 0‖) =O[𝓝 0] (fun h : ℝ ↦ h) := by
  have hc : (fun h : ℝ ↦ ‖twice (h / 2) - 0‖) =O[𝓝 0] (fun h : ℝ ↦ h) := by
    refine isBigO_iff.mpr ⟨1, Eventually.of_forall fun h ↦ ?_⟩
    have he : twice (h / 2) - 0 = h := by rw [twice_apply]; ring
    rw [he, Real.norm_of_nonneg (norm_nonneg _), one_mul]
  exact discrete_error_isBigO_of_consistency (X := fun _ : ℝ ↦ ℝ) (Y := fun _ : ℝ ↦ ℝ)
    (fun _ ↦ twice) (fun h ↦ h / 2) (fun _ ↦ 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (Eventually.of_forall fun _ ↦ twice_inverse_norm.le) hc

end MathlibExt.Analysis.Numerical
