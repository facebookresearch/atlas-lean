/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.EquilibriumFromSamples
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for equilibria from sampled results

* $\varepsilon = 0$: optimal laws of a table form a Nash equilibrium of the zero-sum game, the
  zero-tolerance case of the additive approximate equilibrium.
* One row, with the results $(3, 1, 2)$ measured as $(31/10, 9/10, 2)$: the values differ by exactly
  $1/10$, so the bound $\varepsilon = 1/10$ on the change of the value is attained.
* The family with $\varepsilon = 1/10$: the tables with rows $(1/10, -1/10)$, $(-1, -2)$ and
  $(-1/10, 1/10)$, $(-1, -2)$ have value $-1/10$. The second column of the first table is $(-1/10,
  -2)$ and the first column of the second table is $(-1/10, -1)$.
* The number of games for $m = n = 2$, $\varepsilon = 1/10$ and $\delta = 1/20$:
  $\log(160)/(2 \cdot (1/10)^2) \le 254$.
-/

open Matrix Convexity
open MathlibExt.GameTheory MathlibExt.GameTheory.ZeroSumOptimal MathlibExt.GameTheory.ZeroSumLP
open MathlibExt.GameTheory.EquilibriumFromSamples

namespace MathlibExtTest.GameTheory.EquilibriumFromSamples

-- With `ε = 0` optimal laws form a Nash equilibrium of the game with payoffs `S` and `-S`.
example {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) {p : StdSimplex ℝ (Fin m)}
    {q : StdSimplex ℝ (Fin n)} (hp : IsMaximinStrategy S p) (hq : IsMinimaxStrategy S q) :
    LemkeHowsonWanted.IsBimatrixNash S (fun i j ↦ -S i j) p q := by
  have h := (approx_optimal_of_optimal (S := S) (Ŝ := S) (ε := 0) (fun i j ↦ by simp) hp hq).2.2
  rw [mul_zero] at h
  exact (isAdditiveApproxBimatrixNash_zero_iff_isBimatrixNash _ _ _ _).1 h

/- The value of the table with one row `(3, 1, 2)` is `1`. -/
private theorem value_one_row : matrixGameValue (!![3, 1, 2] : Matrix (Fin 1) (Fin 3) ℝ) = 1 := by
  refine (matrixGameValue_eq_of_certificate (StdSimplex.single 0) (StdSimplex.single 1)
    (fun j ↦ ?_) (fun i ↦ ?_)).1
  · fin_cases j <;> simp [Matrix.vecMul, dotProduct, StdSimplex.single]
  · fin_cases i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, StdSimplex.single]

/- The value of the table with one row `(31/10, 9/10, 2)` is `9/10`. -/
private theorem value_one_row' :
    matrixGameValue (!![31 / 10, 9 / 10, 2] : Matrix (Fin 1) (Fin 3) ℝ) = 9 / 10 := by
  refine (matrixGameValue_eq_of_certificate (StdSimplex.single 0) (StdSimplex.single 1)
    (fun j ↦ ?_) (fun i ↦ ?_)).1
  · fin_cases j <;> simp [Matrix.vecMul, dotProduct, StdSimplex.single] <;> norm_num
  · fin_cases i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, StdSimplex.single]

-- One row: the values differ by exactly `ε = 1/10`, so the bound is attained.
example : |matrixGameValue (!![3, 1, 2] : Matrix (Fin 1) (Fin 3) ℝ) -
      matrixGameValue (!![31 / 10, 9 / 10, 2] : Matrix (Fin 1) (Fin 3) ℝ)| ≤ 1 / 10 ∧
    |matrixGameValue (!![3, 1, 2] : Matrix (Fin 1) (Fin 3) ℝ) -
      matrixGameValue (!![31 / 10, 9 / 10, 2] : Matrix (Fin 1) (Fin 3) ℝ)| = 1 / 10 := by
  refine ⟨abs_matrixGameValue_sub_le (by norm_num) fun i j ↦ ?_, ?_⟩
  · fin_cases i; fin_cases j <;> norm_num
  · rw [value_one_row, value_one_row']
    norm_num

-- The family with `ε = 1/10`.
example : matrixGameValue (jumpScores (1 / 10)) = -(1 / 10) ∧
    matrixGameValue (jumpScores (-(1 / 10))) = -(1 / 10) ∧
    jumpScores (1 / 10) *ᵥ (StdSimplex.single (R := ℝ) (1 : Fin 2)).weights = ![-(1 / 10), -2] ∧
    jumpScores (-(1 / 10)) *ᵥ (StdSimplex.single (R := ℝ) (0 : Fin 2)).weights =
      ![-(1 / 10), -1] := by
  obtain ⟨-, h1, h2, -, -, -, -, h3, h4⟩ :=
    optimal_law_jumps (ε := 1 / 10) (by norm_num) (by norm_num)
  exact ⟨h1, h2, h3, h4⟩

-- For `m = n = 2`, `ε = 1/10` and `δ = 1/20`, `log(2mn/δ)/(2ε²)` is at most `254`.
example : Real.log (2 * 2 * 2 / (1 / 20)) / (2 * (1 / 10) ^ 2) ≤ (254 : ℕ) := by
  have hexp : (160 : ℝ) ≤ Real.exp (508 / 100) := by
    have h1 := Real.exp_one_gt_d9
    have h2 := Real.add_one_le_exp (8 / 100)
    have h3 : Real.exp (508 / 100) = Real.exp 1 ^ 5 * Real.exp (8 / 100) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      norm_num
    rw [h3]
    have h4 : (2.7182818283 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h1.le 5
    nlinarith [Real.exp_pos (8 / 100), pow_pos (Real.exp_pos 1) 5]
  have hlog : Real.log 160 ≤ 508 / 100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    exact hexp
  norm_num
  rw [div_le_iff₀ (by norm_num)]
  linarith

end MathlibExtTest.GameTheory.EquilibriumFromSamples
