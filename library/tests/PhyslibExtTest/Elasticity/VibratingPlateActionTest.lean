/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Elasticity.VibratingPlateAction
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases

/-!
# Tests for the action of a vibrating plate

* Both mixed entries of the spatial Hessian matrix count. For `u (x, t) = x₀ x₁` the Hessian
  matrix has the two off-diagonal entries `1` and a zero diagonal, so the Laplacian vanishes and,
  with no load, the action density is `-2 α`; a sum over unordered pairs would give `-α`.
* The operator of the plate equation on a polynomial. For `u (x, t) = t² / 2 + x₀⁴ / 24` the
  spatial Laplacian is `x₀² / 2`, its own Laplacian is `1`, and `u_tt = 1`, so
  `u_tt + (α + β) Δ²u = 1 + (α + β)` at every point: `u` satisfies the plate equation for the
  constant load `1 + (α + β)`.
-/

namespace PhyslibExtTest.Elasticity.VibratingPlateActionTest

open MetaMathlibExt Elasticity.VibratingPlate

-- The Hessian matrix of `x₀ x₁` has the two mixed entries `1` and a zero diagonal.
example (x : Fin 2 → ℝ) (i j : Fin 2) :
    hessianMatrix (fun y : Fin 2 → ℝ => y 0 * y 1) x i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [hessianMatrix_apply]

-- The action density of `x₀ x₁` with no load counts both mixed entries: it is `-2 α`.
example (α β : ℝ) (x : Fin 2 → ℝ) (t : ℝ) :
    actionDensity α β (fun _ _ => 0) (fun y _ => y 0 * y 1) x t = -2 * α := by
  simp [actionDensity, hessianMatrix_apply, Matrix.trace_fin_two, Fin.sum_univ_two]
  ring

private lemma deriv_add_pow (a : ℝ) (n : ℕ) :
    deriv (fun s : ℝ => (a + s) ^ n) 0 = n * a ^ (n - 1) := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_add a).pow n
  simp only [id_eq, add_zero, mul_one] at h
  exact h.deriv

-- The spatial Laplacian of `t² / 2 + x₀⁴ / 24` is `x₀² / 2`.
private lemma trace_hessianMatrix_quartic (t : ℝ) : (fun y : Fin 2 → ℝ =>
    (hessianMatrix (fun z : Fin 2 → ℝ => t ^ 2 / 2 + z 0 ^ 4 / 24) y).trace) =
    fun y => y 0 ^ 2 / 2 := by
  funext y
  simp only [Matrix.trace_fin_two, hessianMatrix_apply]
  simp
  have h : (fun s : ℝ => deriv (fun r => (y 0 + s + r) ^ 4) 0) = fun s => 4 * (y 0 + s) ^ 3 := by
    funext s
    rw [deriv_add_pow]
    norm_num
  rw [h, deriv_const_mul _ (by fun_prop), deriv_add_pow]
  ring

-- `u (x, t) = t² / 2 + x₀⁴ / 24` satisfies the plate equation for the load `1 + (α + β)`.
example (α β : ℝ) (x : Fin 2 → ℝ) (t : ℝ) :
    deriv (fun s => deriv (fun r => r ^ 2 / 2 + x 0 ^ 4 / 24) s) t +
      (α + β) * (hessianMatrix (fun y =>
        (hessianMatrix (fun z : Fin 2 → ℝ => t ^ 2 / 2 + z 0 ^ 4 / 24) y).trace) x).trace =
      1 + (α + β) := by
  rw [trace_hessianMatrix_quartic]
  simp [Matrix.trace_fin_two, hessianMatrix_apply]
  have h : (fun s : ℝ => deriv (fun r => (x 0 + s + r) ^ 2) 0) = fun s => 2 * (x 0 + s) ^ 1 := by
    funext s
    rw [deriv_add_pow]
    norm_num
  rw [h, deriv_const_mul _ (by fun_prop), deriv_add_pow]
  norm_num

end PhyslibExtTest.Elasticity.VibratingPlateActionTest
