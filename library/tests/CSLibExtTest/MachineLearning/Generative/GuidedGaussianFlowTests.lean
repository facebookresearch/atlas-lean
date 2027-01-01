/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Generative.GuidedGaussianFlow
import Mathlib.Tactic

/-!
# Tests for guided sampling of Gaussian data

* At the noise level $T = 0$ the flow slope is $1$.
* Without guidance ($w = 0$) the guided velocity is $-\sigma$ times the score of the conditional
  law at the noise level $\sigma$.
* For $w = 1$, $s_0 = 1$ and $s_1 = 1/2$: the limit $V$ of the output variance is $1/16$, smaller
  than the variance $W = 1/7$ of the guided law.
* For $w = -1/2$, $s_0 = 1$ and $s_1 = 1/2$: the limit $V$ of the output variance is larger than
  the variance $W$ of the guided law.
* For $w = 1$, $s_0 = 1$ and $s_1 = 2$: the function $p_1^2 p_0^{-1}$ is not integrable.
* With equal variances $s_0 = s_1 = 1$ the two variances agree for every $w$.
* For $w = 1$, $s_0 = 1$ and $s_1 = 1/2$: $p_1^2 p_0^{-1}$ is a positive multiple of the Gaussian
  density with mean $(8\mu_1 - \mu_0)/7$ and variance $1/7$.

The first two examples assume $s_0, s_1 > 0$; every other hypothesis is proved.
-/

open MeasureTheory ProbabilityTheory Real Cslib.MachineLearning.GuidedGaussianFlow
open Cslib.MachineLearning.ScoreDiffusion (logDensityScore)

example (w s₀ s₁ : ℝ) (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) : flowSlope w s₀ s₁ 0 = 1 := by
  unfold flowSlope
  have a0 : s₀ ^ 2 ≠ 0 := by positivity
  have a1 : s₁ ^ 2 ≠ 0 := by positivity
  simp [a0, a1]

example (μ₀ s₀ μ₁ s₁ σ x : ℝ) (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) :
    guidedVelocity 0 μ₀ s₀ μ₁ s₁ σ x =
      -σ * logDensityScore (gaussianPDFReal μ₁ (s₁ ^ 2 + σ ^ 2).toNNReal) x := by
  rw [guidedVelocity_eq_score hs₀ hs₁]
  ring

example : (1 / 2 : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2) ^ (1 : ℝ) = 1 / 16 ∧
    1 / ((1 + 1) / (1 / 2 : ℝ) ^ 2 - 1 / 1 ^ 2) = 1 / 7 ∧
    (1 / 2 : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2) ^ (1 : ℝ) <
      1 / ((1 + 1) / (1 / 2 : ℝ) ^ 2 - 1 / 1 ^ 2) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact (flowVariance_cmp_tiltedVariance (w := 1) (μ₀ := 0) (s₀ := 1) (μ₁ := 0) (s₁ := 1 / 2)
    one_pos (by norm_num) (by norm_num)).2.2.2 (by norm_num) (Or.inl one_pos)

example : 1 / ((1 + -1 / 2) / (1 / 2 : ℝ) ^ 2 - -1 / 2 / 1 ^ 2) <
    (1 / 2 : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2) ^ (-1 / 2 : ℝ) :=
  (flowVariance_cmp_tiltedVariance (w := -1 / 2) (μ₀ := 0) (s₀ := 1) (μ₁ := 0) (s₁ := 1 / 2)
    one_pos (by norm_num) (by norm_num)).2.2.1 (by norm_num) (by norm_num) (by norm_num)

example (μ₀ μ₁ : ℝ) :
    ¬ Integrable (fun x => gaussianPDFReal μ₁ ((2 : ℝ) ^ 2).toNNReal x ^ (1 + (1 : ℝ)) *
      gaussianPDFReal μ₀ ((1 : ℝ) ^ 2).toNNReal x ^ (-(1 : ℝ))) :=
  not_integrable_tilted (w := 1) one_pos two_pos (by norm_num)

example (w : ℝ) :
    (1 : ℝ) ^ 2 * (1 ^ 2 / 1 ^ 2) ^ w = 1 / ((1 + w) / 1 ^ 2 - w / 1 ^ 2) :=
  (flowVariance_cmp_tiltedVariance (μ₀ := 0) (μ₁ := 0) one_pos one_pos (by norm_num)).2.1
    (Or.inl rfl)

example (μ₀ μ₁ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ x,
    gaussianPDFReal μ₁ ((1 / 2 : ℝ) ^ 2).toNNReal x ^ (1 + (1 : ℝ)) *
      gaussianPDFReal μ₀ ((1 : ℝ) ^ 2).toNNReal x ^ (-(1 : ℝ)) =
        C * gaussianPDFReal ((8 * μ₁ - μ₀) / 7) (1 / 7 : ℝ).toNNReal x := by
  obtain ⟨C, hC, h⟩ := (flowVariance_cmp_tiltedVariance (w := 1) (μ₀ := μ₀) (s₀ := 1)
    (μ₁ := μ₁) (s₁ := 1 / 2) one_pos (by norm_num) (by norm_num)).1
  refine ⟨C, hC, fun x => ?_⟩
  rw [h x]
  congr 2
  · ring
  · norm_num
