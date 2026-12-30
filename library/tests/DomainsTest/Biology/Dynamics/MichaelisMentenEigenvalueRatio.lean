/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.MichaelisMentenEigenvalueRatio
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Tests for the eigenvalue-ratio criterion against quasi-steady-state reduction

With $k_1 = k_2 = e_0 = 1$ and $k_{-1} = 0$ the two eigenvalues at the stationary point coincide,
and the comparison quantity $K e_0 / (K_M + e_0)^2$ equals $1/4$; the trace–determinant form of the
criterion is checked on a diagonal matrix.
-/

open Polynomial MathlibExt.Biology.Dynamics.MichaelisMenten
open Domains.Biology.Dynamics.MichaelisMentenEigenvalueRatio

-- The stationary point of the reduced system is `(0, 0)`.
example : totalEnzymeField 2 1 3 5 0 = 0 := (hasFDerivAt_totalEnzymeField 2 1 3 5).1

-- With `k₁ e₀ = k₂` and `k₋₁ = 0`, the Jacobian has a double eigenvalue.
example : ∃ l₁ l₂ : ℝ, 0 < l₁ ∧ l₁ = l₂ ∧
    (LinearMap.toMatrix'
      (fderiv ℝ (totalEnzymeField 1 0 1 1) 0 : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)).charpoly =
      (X + C l₁) * (X + C l₂) := by
  obtain ⟨-, l₁, l₂, h₁, -, hJ⟩ := jacobian_charpoly (k₁ := 1) (kb := 0) (k₂ := 1) (e₀ := 1)
    one_pos le_rfl one_pos one_pos
  exact ⟨l₁, l₂, h₁, (eigenvalues_eq_iff one_pos le_rfl one_pos one_pos hJ).2 ⟨by norm_num, rfl⟩,
    hJ⟩

-- With `k₋₁ = 1 > 0` the eigenvalues differ.
example (l₁ l₂ : ℝ)
    (hJ : (LinearMap.toMatrix'
      (fderiv ℝ (totalEnzymeField 1 1 1 1) 0 : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)).charpoly =
        (X + C l₁) * (X + C l₂)) : l₁ ≠ l₂ := fun h ↦ by
  have := ((eigenvalues_eq_iff one_pos zero_le_one one_pos one_pos hJ).1 h).2
  norm_num at this

-- For `k₁ = k₂ = e₀ = 1` and `k₋₁ = 0`, `q = 1/4`, so the ratio lies in `[1/4, 1]`.
example (l₁ l₂ : ℝ) (hl : l₁ ≤ l₂)
    (hJ : (LinearMap.toMatrix'
      (fderiv ℝ (totalEnzymeField 1 0 1 1) 0 : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)).charpoly =
        (X + C l₁) * (X + C l₂)) : 1 / 4 ≤ l₁ / l₂ ∧ l₁ / l₂ ≤ 1 := by
  have h := ratio_bounds one_pos le_rfl one_pos one_pos hl hJ
  norm_num [michaelisConstant] at h
  constructor <;> linarith [h.1, h.2]

-- The criterion with `δ = 1/2`, in the rate constants `k₁ = k₂ = e₀ = 1`, `k₋₁ = 0`.
example (l₁ l₂ : ℝ) (hl : l₁ ≤ l₂)
    (hJ : (LinearMap.toMatrix'
      (fderiv ℝ (totalEnzymeField 1 0 1 1) 0 : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)).charpoly =
        (X + C l₁) * (X + C l₂)) : 1 / 2 ≤ l₁ / l₂ := by
  refine ((ratio_iff_rates one_pos le_rfl one_pos one_pos (by norm_num) (by norm_num) hl hJ).1).2 ?_
  norm_num

-- The eigenvalue-ratio criterion on the diagonal matrix with eigenvalues `-1` and `-2`, at
-- `δ = 1/2`: the ratio is `1/2` and `σ₂ / (σ₁² - 2σ₂) = 2/5 = δ / (1 + δ²)`.
example : (1 / 2 : ℝ) / (1 + (1 / 2) ^ 2) ≤
    (!![-1, 0; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ).det /
      ((-(!![-1, 0; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ).trace) ^ 2 -
        2 * (!![-1, 0; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ).det) := by
  have hA : (!![-1, 0; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      (X - C (-1)) * (X - C (-2)) := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
    simp only [map_neg, map_add, map_sub, map_mul, map_one, map_zero]
    norm_num
    ring
  exact (ratio_ge_iff hA (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 (by norm_num)
