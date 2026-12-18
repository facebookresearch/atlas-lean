/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.NormalEquationsCondition

/-! Tests for condition numbers of normal equations. -/

open Matrix

-- Full rank in one column gives condition number one, even for an overdetermined system.
example {k : ℕ} (A : Matrix (Fin (1 + k)) (Fin 1) ℝ) (h : LinearIndependent ℝ A.col) :
    SignConditionNumber.conditionNumber (Aᵀ * A) = 1 := by
  obtain ⟨hsq, hrank, -⟩ := conditionNumber_transpose_mul_self (n := 0) A
  simpa [(hrank.mpr h).ne'] using hsq

-- A loss of column rank gives infinity, not a finite condition number obtained by ignoring
-- the zero singular values.
example {n k : ℕ} (A : Matrix (Fin (n + 1 + k)) (Fin (n + 1)) ℝ)
    (h : ¬ LinearIndependent ℝ A.col) : SignConditionNumber.conditionNumber (Aᵀ * A) = ⊤ := by
  obtain ⟨hsq, hrank, -⟩ := conditionNumber_transpose_mul_self A
  have hz := le_antisymm (le_of_not_gt fun hp => h (hrank.mp hp))
    (A.toEuclideanLin.singularValues_nonneg n)
  simpa [hz] using hsq

-- For square matrices the input convention agrees with the existing square-matrix API.
example {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    SignConditionNumber.conditionNumber (Aᵀ * A) = SignConditionNumber.conditionNumber A ^ 2 :=
  (conditionNumber_transpose_mul_self (k := 0) A).1
