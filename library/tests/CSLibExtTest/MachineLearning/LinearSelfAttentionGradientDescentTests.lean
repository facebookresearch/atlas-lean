/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LinearSelfAttentionGradientDescent
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open WantedExt.ComputerScience.LinearSelfAttentionGradientDescentWanted

-- One training pair (1, 3), query 2 and unit step size give prediction 6.
example : maskedResidualLinearAttention (labelBlock 1 1) (featureBlock 1)
    !![1, 2; 3, 0] (Fin.last 1) (Fin.last 1) = 6 := by
  have h := linear_self_attention_implements_gradient_descent 1 1 le_rfl le_rfl 1 zero_lt_one
    ![![1], ![2]] ![3] !![1, 2; 3, 0]
    (by intro r c; fin_cases r; fin_cases c <;> rfl) (by intro i; fin_cases i; rfl) rfl
    1 (labelBlock 1 1) 1 (featureBlock 1) (by simp) (by simp)
  have hp := h.2.1
  norm_num [dotProduct, Fin.sum_univ_succ] at hp
  exact hp

-- With zero training residual the nonzero query label cannot feed back into the layer.
example : maskedResidualLinearAttention (labelBlock 1 (-1)) (featureBlock 1)
    !![1, 2; 0, -6] = !![1, 2; 0, -6] := by
  have hz : labelBlock 1 (-1) * !![1, 2; 0, -6] *
      Matrix.diagonal (Fin.lastCases (0 : ℝ) (fun _ : Fin 1 => 1)) = 0 := by
    ext i j
    rw [Matrix.mul_diagonal, labelBlock, Matrix.diagonal_mul]
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Matrix.zero_apply, zero_mul, mul_zero]
    rename_i j
    fin_cases j
    change (-1 : ℝ) * 0 * 1 = 0
    simp
  simp [maskedResidualLinearAttention, hz]
