/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.SeveralVariables.RealSliceJacobian
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Tests for the holomorphic Jacobian on the real coordinate slice

The map `(z₀², z₀z₁)` is real on `ℝ²`, so its complex Jacobian has real entries at real points;
for a complex-linear map with real coefficients the theorem computes a Jacobian entry.
-/

open Complex Set

/-- The map `(z₀, z₁) ↦ (z₀², z₀ z₁)`. -/
private def F₀ : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun z => ![z 0 ^ 2, z 0 * z 1]

private theorem im_F₀_ofReal (y : Fin 2 → ℝ) (i : Fin 2) :
    (F₀ (fun k => (y k : ℂ)) i).im = 0 := by
  fin_cases i <;> simp [F₀, pow_two]

private theorem differentiable_F₀ : Differentiable ℂ F₀ := by
  rw [differentiable_pi]
  intro i
  fin_cases i <;> simp [F₀] <;> fun_prop

-- The complex Jacobian of `(z₀², z₀ z₁)` has real entries at every real point.
example (x : Fin 2 → ℝ) (i j : Fin 2) :
    (fderiv ℂ F₀ (fun k => (x k : ℂ)) (Pi.single j 1) i).im = 0 :=
  (jacobianMatrix_re_comp_ofReal_eq_fderiv isOpen_univ differentiable_F₀.differentiableOn
    (fun y _ => im_F₀_ofReal y) (mem_univ _) i j).2

/-- The complex-linear map `z ↦ z₀ + 2 z₁` into `ℂ¹`, with real coefficients. -/
private noncomputable def L₀ : (Fin 2 → ℂ) →L[ℂ] (Fin 1 → ℂ) :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj 0 + (2 : ℂ) • ContinuousLinearMap.proj 1

private theorem L₀_apply (z : Fin 2 → ℂ) (i : Fin 1) : L₀ z i = z 0 + 2 * z 1 := rfl

-- Its restriction to `ℝ²` has `∂/∂x₁` of its component equal to `2` at every real point.
example (x : Fin 2 → ℝ) :
    MetaMathlibExt.jacobianMatrix (fun y i => (L₀ (fun k => (y k : ℂ)) i).re) x 0 1 = 2 := by
  have h := (jacobianMatrix_re_comp_ofReal_eq_fderiv (F := L₀) isOpen_univ
    L₀.differentiable.differentiableOn
    (fun y _ i => by simp [L₀_apply]) (mem_univ (fun k => (x k : ℂ))) 0 1).1
  rw [ContinuousLinearMap.fderiv, L₀_apply] at h
  have h2 : (Pi.single 1 1 : Fin 2 → ℂ) 0 + 2 * (Pi.single 1 1 : Fin 2 → ℂ) 1 = 2 := by simp
  rw [h2] at h
  exact_mod_cast h
