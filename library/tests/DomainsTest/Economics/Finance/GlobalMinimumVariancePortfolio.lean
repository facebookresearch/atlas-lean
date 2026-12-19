/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.GlobalMinimumVariancePortfolio
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the global minimum-variance portfolio -/

open Matrix
open MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence (quadForm)
open MathlibExt.Probability.Finance.MeanVariancePortfolio

private abbrev S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]

private theorem diagonal_inv : S⁻¹ = diagonal ![1, 1 / 4] := by
  apply inv_eq_right_inv
  rw [diagonal_mul_diagonal, ← diagonal_one']
  congr 1
  ext i
  fin_cases i <;> norm_num

private theorem denominator : (1 : Fin 2 → ℝ) ⬝ᵥ (S⁻¹ *ᵥ 1) = 5 / 4 := by
  rw [diagonal_inv]
  norm_num [one_dotProduct, Fin.sum_univ_two, mulVec_diagonal]

private theorem weights : globalMinVariancePortfolio S = ![4 / 5, 1 / 5] := by
  unfold globalMinVariancePortfolio
  dsimp only
  rw [denominator, diagonal_inv]
  ext i
  fin_cases i <;> norm_num [mulVec_diagonal]

-- Both the budget and the advertised minimum value are attained by the computed weights.
example :
    (∑ i, globalMinVariancePortfolio S i) = 1 ∧ quadForm S (globalMinVariancePortfolio S) = 4 / 5 := by
  rw [weights]
  norm_num [S, quadForm, dotProduct, Fin.sum_univ_two, mulVec_diagonal]

-- Compute the variance gap for every feasible pair, without the optimizer theorem.
example (w : Fin 2 → ℝ) (hw : (∑ i, w i) = 1) :
    4 / 5 ≤ quadForm S w ∧ (quadForm S w = 4 / 5 ↔ w = ![4 / 5, 1 / 5]) := by
  rw [Fin.sum_univ_two] at hw
  have hw₀ : w 0 = 1 - w 1 := by linarith
  have hgap : quadForm S w = 4 / 5 + 5 * (w 1 - 1 / 5) ^ 2 := by
    simp only [S, quadForm, dotProduct, mulVec_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hw₀]
    ring
  refine ⟨by rw [hgap]; linarith [sq_nonneg (w 1 - 1 / 5)], ?_⟩
  constructor
  · intro h
    rw [hgap] at h
    have hz : (w 1 - 1 / 5) ^ 2 = 0 := by linarith
    have hw₁ : w 1 = 1 / 5 := by
      by_contra hne
      exact (pow_ne_zero 2 (sub_ne_zero.mpr hne)) hz
    ext i
    fin_cases i <;> norm_num [hw₀, hw₁]
  · rintro rfl
    norm_num [S, quadForm, dotProduct, Fin.sum_univ_two, mulVec_diagonal]

-- A feasible signed portfolio need not be optimal: this short position raises variance to 8.
example : (∑ i, (![2, -1] : Fin 2 → ℝ) i) = 1 ∧ quadForm S ![2, -1] = 8 := by
  norm_num [S, Fin.sum_univ_two, quadForm, dotProduct, mulVec_diagonal]

-- The one-asset optimizer holds the whole budget in the single asset.
example :
    let S₁ : Matrix (Fin 1) (Fin 1) ℝ := diagonal ![3]
    globalMinVariancePortfolio S₁ = 1 ∧ quadForm S₁ (globalMinVariancePortfolio S₁) = 3 := by
  intro S₁
  have hInv : S₁⁻¹ = diagonal ![1 / 3] := by
    apply inv_eq_right_inv
    change diagonal (![3] : Fin 1 → ℝ) * diagonal ![1 / 3] = 1
    rw [diagonal_mul_diagonal, ← diagonal_one']
    congr 1
    ext i
    fin_cases i
    norm_num
  have h : globalMinVariancePortfolio S₁ = 1 := by
    unfold globalMinVariancePortfolio
    dsimp only
    rw [hInv]
    ext i
    fin_cases i
    norm_num [one_dotProduct, Fin.sum_univ_one, mulVec_diagonal]
  rw [h]
  norm_num [S₁, quadForm, dotProduct, Fin.sum_univ_one, mulVec_diagonal]

-- The weight formula is total even for a singular covariance matrix.
example : globalMinVariancePortfolio (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  simp [globalMinVariancePortfolio]

-- Client: the public theorem gives the minimum value and identifies every minimizer.
example (w : Fin 2 → ℝ) (hw : (∑ i, w i) = 1) :
    4 / 5 ≤ quadForm S w ∧ (quadForm S w = 4 / 5 ↔ w = ![4 / 5, 1 / 5]) := by
  have hS : S.PosDef := Matrix.PosDef.diagonal (by
    intro i
    fin_cases i <;> norm_num)
  obtain ⟨_, _, hvalue, hopt⟩ := global_min_variance_portfolio hS
  have hv : quadForm S (globalMinVariancePortfolio S) = 4 / 5 := by
    rw [hvalue, denominator]
    norm_num
  have hcmp := hopt w hw
  rw [hv, weights] at hcmp
  exact hcmp
