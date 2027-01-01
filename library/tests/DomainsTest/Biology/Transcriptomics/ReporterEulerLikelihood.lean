/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Transcriptomics.ReporterEulerLikelihood

/-!
# Tests for the Euler likelihood of the reporter diffusion model

* A single observation has likelihood `1` (the empty product).
* With unit rates and scales, `τ ≡ 1`, observations `(1, 1)` at times `0` and `1`: the drifts
  vanish and both variances are `2`, so the likelihood is `1 / (4 π)`.
* With `τ ≡ 0` and the state `(0, 0)` both total jump rates vanish, so the covariance is singular
  and the likelihood is `0`.
-/

open Real
open Domains.Biology.Transcriptomics.ReporterEulerLikelihood

/-- A single observation has likelihood `1`. -/
example : eulerLikelihood (fun _ => 1) 1 1 1 1 1 (fun _ => zero_le_one) one_pos one_pos one_pos
    one_pos one_pos (n := 0) (fun _ => 0)
    (by intro a b h; fin_cases a; fin_cases b; exact absurd h (lt_irrefl _))
    (fun _ => (1, 1)) = 1 := by
  simp [eulerLikelihood]

/-- Unit rates and scales, `τ ≡ 1`, observations `(1, 1)` at times `0` and `1`: the likelihood
is `1 / (4 π)`. -/
example : eulerLikelihood (fun _ => 1) 1 1 1 1 1 (fun _ => zero_le_one) one_pos one_pos one_pos
    one_pos one_pos (n := 1) ![0, 1] (by simp [StrictMono, Fin.forall_fin_two])
    (fun _ => (1, 1)) = 1 / (4 * π) := by
  unfold eulerLikelihood
  rw [Fin.prod_univ_one]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, MetaMathlibExt.multivariateGaussianPDFReal,
    Matrix.det_diagonal, Fin.prod_univ_two]
  norm_num
  have h4 : √4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt pi_pos.le]
  field_simp
  ring

/-- With `τ ≡ 0` and the state `(0, 0)`, the covariance is singular and the likelihood is `0`. -/
example : eulerLikelihood (fun _ => 0) 1 1 1 1 1 (fun _ => le_rfl) one_pos one_pos one_pos
    one_pos one_pos (n := 1) ![0, 1] (by simp [StrictMono, Fin.forall_fin_two])
    (fun _ => (0, 0)) = 0 := by
  simp [eulerLikelihood, MetaMathlibExt.multivariateGaussianPDFReal, Matrix.det_diagonal]
