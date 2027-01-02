/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.LinearBandit.RegularizedConfidence
import Mathlib.Algebra.Order.Star.Real

/-!
# Tests for the confidence bound of least squares with a matrix regularizer

* The source's regularizer: a diagonal matrix with positive entries is positive definite, so the
  confidence bound holds for it.
* One round in one dimension: with $\Lambda = 1$, $x_1 = 1$ and $r_1 = 2$, the Gram matrix is $2$
  and the estimate is $1$.
* The same data: the estimate $1$ minimizes $(\alpha - 2)^2 + \alpha^2$, so this sum is at least $2$
  for every real $\alpha$.
-/

namespace CSLibExtTest.MachineLearning.LinearBandit.RegularizedConfidence

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.LinearBandit
open scoped Matrix

/-- The source's regularizer $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_N)$ with
$\lambda_i > 0$. The example assumes the measurability of the features and rewards, the noise
condition, $\lVert \alpha^* \rVert_\Lambda \le C$, $R \ge 0$ and $\delta > 0$; the other hypotheses
used are proved. -/
example {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝓕 : Filtration ℕ m0) {lam : Fin N → ℝ} (hlam : ∀ i, 0 < lam i) {R C : ℝ} (hR : 0 ≤ R)
    {α : Fin N → ℝ} (hα : √(α ⬝ᵥ (Matrix.diagonal lam *ᵥ α)) ≤ C) {x : ℕ → Ω → Fin N → ℝ}
    {r : ℕ → Ω → ℝ} (hx : ∀ t, Measurable[𝓕 t] (x (t + 1)))
    (hr : ∀ t, Measurable[𝓕 (t + 1)] (r (t + 1)))
    (hsg : ∀ t, ∀ s : ℝ,
      Integrable (fun ω ↦ Real.exp (s * (r (t + 1) ω - x (t + 1) ω ⬝ᵥ α))) μ ∧
        μ[fun ω ↦ Real.exp (s * (r (t + 1) ω - x (t + 1) ω ⬝ᵥ α)) | 𝓕 t] ≤ᵐ[μ]
          fun _ ↦ Real.exp (s ^ 2 * R ^ 2 / 2))
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | ∀ t, 1 ≤ t → ∀ y : Fin N → ℝ,
      |y ⬝ᵥ (regularizedEstimate (Matrix.diagonal lam) (fun s ↦ x s ω) (fun s ↦ r s ω) (t - 1) -
          α)| ≤
        √(y ⬝ᵥ ((ellipticalGram (Matrix.diagonal lam) (fun k ↦ x (k + 1) ω) (t - 1))⁻¹ *ᵥ y)) *
          (R * √(2 * Real.log
            (√(ellipticalGram (Matrix.diagonal lam) (fun k ↦ x (k + 1) ω) (t - 1)).det /
              (δ * √(Matrix.diagonal lam).det))) + C)} :=
  abs_dotProduct_regularizedEstimate_sub_le 𝓕 (Matrix.posDef_diagonal_iff.2 hlam) hR hα hx hr hsg
    hδ

/- With `Λ = 1`, `x_1 = 1` and `r_1 = 2`, the Gram matrix of the first round is `2`. -/
private theorem gram_one :
    ellipticalGram (!![1] : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ ![1]) 1 = !![2] := by
  ext i j
  fin_cases i
  fin_cases j
  simp [ellipticalGram]
  norm_num

/-- One round in one dimension: with $\Lambda = 1$, $x_1 = 1$ and $r_1 = 2$, the estimate is
$\hat\alpha = (1 + 1)^{-1} \cdot 2 = 1$. -/
example : regularizedEstimate (!![1] : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ ![1]) (fun _ ↦ 2) 1 =
    ![1] := by
  have hinv : (!![2] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![1 / 2] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [regularizedEstimate, gram_one, hinv]
  ext i
  fin_cases i
  simp

/-- The same data: the estimate $1$ minimizes $(\alpha - 2)^2 + \alpha^2$, whose value there is
$2$. -/
example (a : ℝ) : 2 ≤ (a - 2) ^ 2 + a ^ 2 := by
  have hpd : (!![1] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
    have h1 : (!![1] : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp
    rw [h1]
    exact Matrix.PosDef.one
  have hest : regularizedEstimate (!![1] : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ ![1]) (fun _ ↦ 2) 1 =
      ![1] := by
    have hinv : (!![2] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![1 / 2] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i
      fin_cases j
      simp
    rw [regularizedEstimate, gram_one, hinv]
    ext i
    fin_cases i
    simp
  have h := regularizedEstimate_le hpd (fun _ ↦ ![1]) (fun _ ↦ 2) 1 ![a]
  rw [hest] at h
  norm_num [Matrix.mulVec, dotProduct] at h
  nlinarith [h]

end CSLibExtTest.MachineLearning.LinearBandit.RegularizedConfidence
