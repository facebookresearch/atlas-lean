/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.ODE.ResonantExponentialForcing

open Real MathlibExt.Analysis.ODE MathlibExt.Analysis.ODE.Caratheodory

namespace MathlibExtTest.Analysis.ODE.ResonantExponentialForcing

-- With `c₁ = c₂ = 0` the general solution is the particular solution, which starts at `(1/2, -1)`.
example : ∃ c₁ c₂ : ℝ, (fun t : ℝ => exp t / 2) = (fun t => exp t / 2 + c₁ * exp (-t)) ∧
    (fun t : ℝ => -t * exp t - t - 1) =
      (fun t => -t * exp t - t - 1 + c₁ * exp (-t) + c₂ * exp t) :=
  ⟨0, 0, by simp, by simp⟩

-- Every solution starting at `(0, 0)` is the member with `c₁ = -1/2`, `c₂ = 3/2`.
example {x₁ x₂ : ℝ → ℝ}
    (h : ∀ t, DifferentiableAt ℝ x₁ t ∧ DifferentiableAt ℝ x₂ t ∧
      deriv x₁ t = -x₁ t + exp t ∧ deriv x₂ t = -2 * x₁ t + x₂ t + t)
    (h₁ : x₁ 0 = 0) (h₂ : x₂ 0 = 0) :
    x₁ = (fun t => exp t / 2 - 1 / 2 * exp (-t)) ∧
      x₂ = (fun t => -t * exp t - t - 1 - 1 / 2 * exp (-t) + 3 / 2 * exp t) := by
  obtain ⟨c₁, c₂, rfl, rfl⟩ := resonant_triangular_system_iff.1 h
  have hc₁ : c₁ = -1 / 2 := by simp at h₁; linarith
  have hc₂ : c₂ = 3 / 2 := by simp at h₂; linarith
  subst hc₁ hc₂
  constructor <;> funext t <;> ring

-- The particular solution at `t = 0`: the slope of `x₁` is `-1/2 + 1 = 1/2`.
example : deriv (fun t : ℝ => exp t / 2) 0 = 1 / 2 := by
  have h := (resonant_triangular_system_particular 0).1
  rw [h, exp_zero]
  norm_num

-- `x₁ = t eᵗ` alone (`b = 1`, `c = d = 0`) does not satisfy the first equation.
example : ¬∀ t, deriv (fun t => 1 * t * exp t + 0 * t + 0) t =
    -(1 * t * exp t + 0 * t + 0) + exp t :=
  resonant_trial_without_exp_term_fails 1 0 0

-- `(1, 1)` is an eigenvector for `-1`, and `(0, 1)` one for `1`.
example : Module.End.HasEigenvector
    (matrixOperator !![(-1 : ℝ), 0; -2, 1] : Module.End ℝ (Fin 2 → ℝ)) (-1) ![1, 1] :=
  (hasEigenvector_resonant_triangular_matrix_iff (-1) ![1, 1]).2
    (Or.inl ⟨rfl, fun h => by simpa using congrFun h 0, rfl⟩)

example : Module.End.HasEigenvector
    (matrixOperator !![(-1 : ℝ), 0; -2, 1] : Module.End ℝ (Fin 2 → ℝ)) 1 ![0, 1] :=
  (hasEigenvector_resonant_triangular_matrix_iff 1 ![0, 1]).2
    (Or.inr ⟨rfl, fun h => by simpa using congrFun h 1, rfl⟩)

-- `0` is not an eigenvalue: no vector is an eigenvector for it.
example (v : Fin 2 → ℝ) : ¬Module.End.HasEigenvector
    (matrixOperator !![(-1 : ℝ), 0; -2, 1] : Module.End ℝ (Fin 2 → ℝ)) 0 v := by
  rw [hasEigenvector_resonant_triangular_matrix_iff]
  norm_num

end MathlibExtTest.Analysis.ODE.ResonantExponentialForcing
