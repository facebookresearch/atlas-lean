/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.ODE.DefectiveExponentialForcing

open Real Polynomial MathlibExt.Analysis.ODE MathlibExt.Analysis.ODE.Caratheodory

namespace MathlibExtTest.Analysis.ODE.DefectiveExponentialForcing

-- The solution starts at `(1, 0)` and, at `t = 1`, equals `(-e⁻², -(5/3) e⁻² - e/3)`.
example : (fun t : ℝ => (1 - 2 * t) * exp (-2 * t)) 1 = -exp (-2) ∧
    (fun t : ℝ => (1 / 3 - 2 * t) * exp (-2 * t) - 1 / 3 * exp t) 1 =
      -(5 / 3) * exp (-2) - exp 1 / 3 := by
  constructor
  · norm_num
  · norm_num
    ring

-- The first equation at `t = 0`: the first component starts with slope `e⁰ - 5 · 1 + 3 · 0 = -4`.
example : deriv (fun t : ℝ => (1 - 2 * t) * exp (-2 * t)) 0 = -4 := by
  obtain ⟨hsys, -, -⟩ := exponentially_forced_defective_system_iff.2 ⟨rfl, rfl⟩
  have h := (hsys 0).2.2.1
  have e₁ : (1 - 2 * (0 : ℝ)) * exp (-2 * 0) = 1 := by norm_num
  have e₂ : (1 / 3 - 2 * (0 : ℝ)) * exp (-2 * 0) - 1 / 3 * exp 0 = 0 := by norm_num
  rw [e₁, e₂, exp_zero] at h
  linarith

-- A solution of the system with the same initial values is the explicit pair.
example {x₁ x₂ : ℝ → ℝ}
    (h : ∀ t, DifferentiableAt ℝ x₁ t ∧ DifferentiableAt ℝ x₂ t ∧
      deriv x₁ t + 5 * x₁ t - 3 * x₂ t = exp t ∧ deriv x₂ t + 3 * x₁ t - x₂ t = 0)
    (h₁ : x₁ 0 = 1) (h₂ : x₂ 0 = 0) : x₁ 1 = -exp (-2) := by
  obtain ⟨rfl, -⟩ := exponentially_forced_defective_system_iff.1 ⟨h, h₁, h₂⟩
  norm_num

-- The double root: the characteristic polynomial and its derivative both vanish at `2`.
example : ((!![5, -3; 3, -1] : Matrix (Fin 2) (Fin 2) ℝ).charpoly).eval 2 = 0 ∧
    (derivative (!![5, -3; 3, -1] : Matrix (Fin 2) (Fin 2) ℝ).charpoly).eval 2 = 0 := by
  rw [charpoly_defective_decay_matrix]
  constructor
  · simp
  · simp [derivative_pow]

-- `(1, 1)` is an eigenvector for the eigenvalue `2`.
example : Module.End.HasEigenvector
    (matrixOperator !![(5 : ℝ), -3; 3, -1] : Module.End ℝ (Fin 2 → ℝ)) 2 ![1, 1] :=
  (hasEigenvector_defective_decay_matrix_iff 2 ![1, 1]).2
    ⟨rfl, fun h => by simpa using congrFun h 0, rfl⟩

-- `(1, 0)` is an eigenvector for no eigenvalue.
example (μ : ℝ) : ¬Module.End.HasEigenvector
    (matrixOperator !![(5 : ℝ), -3; 3, -1] : Module.End ℝ (Fin 2 → ℝ)) μ ![1, 0] := by
  rw [hasEigenvector_defective_decay_matrix_iff]
  rintro ⟨-, -, h⟩
  simp at h

end MathlibExtTest.Analysis.ODE.DefectiveExponentialForcing
