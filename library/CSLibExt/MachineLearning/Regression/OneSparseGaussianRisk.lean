/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Ring

/-! # Squared prediction error for a one-sparse Gaussian signal -/

open Matrix Finset MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace Cslib.MachineLearning.OneSparseGaussian

/-- **Regression risk for a one-sparse signal.** In dimension $d > 0$, let $Z$ be a centered
Gaussian vector with diagonal covariance and strictly positive diagonal entries $\lambda_j$.
For a fixed coordinate $t$ and a fixed real vector $w$, predict the noiseless response
$Z_t/\sqrt{\lambda_t}$ by $\langle w,Z\rangle$. Write $S=\sqrt{\lambda_t}w_t$ and
$N=(\sum_{j\ne t}\lambda_j w_j^2)^{1/2}$, with an empty sum equal to zero. The expectation
over $Z$ alone of the squared error is $(1-S)^2+N^2$. The dimension bound is retained
explicitly although the choice of $t$ already implies it.

Source: V. Muthukumar, A. Narang, V. Subramanian, M. Belkin, D. Hsu, and A. Sahai,
Classification vs regression in overparameterized regimes: Does the loss function matter?,
Journal of Machine Learning Research 22(222) (2021), published version
https://jmlr.org/papers/v22/20-603.html, Section 5.2, Proposition 17, equation (17), with
notation in equations (14)–(16) (not read; unverified). -/
public theorem regression_risk {d : ℕ} (_hd : 0 < d) (ev : Fin d → ℝ) (h : ∀ i, 0 < ev i)
    (t : Fin d) (w : EuclideanSpace ℝ (Fin d)) :
    let S := √(ev t) * w t
    let N := √(∑ j ∈ univ.erase t, ev j * w j ^ 2)
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (diagonal ev)
    (∫ z, (z t / √(ev t) - ⟪w, z⟫) ^ 2 ∂μ) = (1 - S) ^ 2 + N ^ 2 := by
  intro S N μ
  let v := EuclideanSpace.single t (1 / √(ev t)) - w
  have error (z : EuclideanSpace ℝ (Fin d)) : ⟪v, z⟫ = z t / √(ev t) - ⟪w, z⟫ := by
    simp [v, inner_sub_left, EuclideanSpace.inner_single_left, div_eq_mul_inv, mul_comm]
  have hcov := covarianceBilin_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin d)))
    (posSemidef_diagonal_iff.mpr fun i => (h i).le) v v
  rw [covarianceBilin_apply IsGaussian.memLp_two_id, integral_id_multivariateGaussian'] at hcov
  simp only [sub_zero, error, ← sq] at hcov
  rw [hcov]
  change (∑ i, v i * (diagonal ev *ᵥ v.ofLp) i) = _
  simp_rw [mulVec_diagonal]
  rw [← add_sum_erase _ _ (mem_univ t)]
  apply congrArg₂ (· + ·)
  · have hs : √(ev t) * v t = 1 - S := by
      simp [v, S, mul_sub, (Real.sqrt_pos_of_pos (h t)).ne']
    rw [← hs, mul_pow, Real.sq_sqrt (h t).le]
    ring
  · unfold N
    rw [Real.sq_sqrt (sum_nonneg fun i _ => mul_nonneg (h i).le (sq_nonneg _))]
    refine sum_congr rfl fun i hi => ?_
    simp [v, (mem_erase.mp hi).1]
    ring

end Cslib.MachineLearning.OneSparseGaussian
