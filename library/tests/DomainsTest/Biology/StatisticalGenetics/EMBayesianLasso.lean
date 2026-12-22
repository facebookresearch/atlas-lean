/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.EMBayesianLasso
import Mathlib.Tactic.NormNum

/-!
# Scalar EM-Bayesian LASSO checks

A unit design and equal prior and noise variances of `1/2` give observation variance `1`.
Compare the conditional second moment at a known zero fixed effect with the plug-in update
that fits the observation exactly.
-/

namespace DomainsTest.Biology.StatisticalGenetics.EMBayesianLasso

open MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Biology.StatisticalGenetics.MixedModel
open MathlibExt.Probability.Statistics.GeneralizedLeastSquares
open WantedExt.Biology.StatisticalGenetics.EMBayesianLassoWanted

private abbrev E := EuclideanSpace ℝ (Fin 1)
private abbrev M := Matrix (Fin 1) (Fin 1) ℝ

private lemma unit_covariance :
    phenCov (Matrix.of fun i (j : Σ _ : Fin 1, Fin 1) => (1 : M) i j.2)
      (blockDiagonal' fun _ : Fin 1 => (1 / 2 : ℝ) • (1 : M)) ((1 / 2 : ℝ) • (1 : M)) = 1 := by
  ext i j
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  norm_num [phenCov, Matrix.mul_apply, Fintype.sum_sigma, blockDiagonal'_apply_eq, Function.swap]

private lemma scalar_moment (y : E) :
    squaredEffect (locusMean (1 : M) 1 0 1 (1 / 2) y) (locusCovariance (1 : M) 1 (1 / 2)) =
      (y 0 / 2) ^ 2 + 1 / 4 := by
  norm_num [squaredEffect, locusMean, locusCovariance, Matrix.toLpLin_apply, Matrix.trace,
    Matrix.diag, mulVec, dotProduct]
  ring

-- The sample space is the product of the actual Gaussian laws: the hypotheses are realizable.
example :
    let μ := multivariateGaussian (0 : E) ((1 / 2 : ℝ) • (1 : M))
    let P := μ.prod μ
    let Y := fun x : E × E => x.1 + x.2
    ∀ᵐ y ∂P.map Y, (∫ g, (g 0) ^ 2 ∂condDistrib Prod.fst Y P y) = (y 0 / 2) ^ 2 + 1 / 4 := by
  intro μ P Y
  have hi : IndepFun (fun x : E × E => fun _ : Fin 1 => x.1) Prod.snd P :=
    (indepFun_prod (μ := μ) (ν := μ) measurable_id measurable_id).comp
      (Measurable.of_eval fun _ => measurable_id) measurable_id
  have h := em_step P 1 1 1 (fun _ => 1) (1 : M) (fun _ => 1) 0 (1 / 2) (fun _ => 1 / 2)
    (fun _ => Prod.fst) Prod.snd (fun _ _ => 0) (by decide) (fun _ => by decide)
    (by norm_num) (fun _ => by norm_num) (fun _ => measurable_fst) measurable_snd
    iIndepFun.of_subsingleton hi (fun _ => measurePreserving_fst.map_eq)
    measurePreserving_snd.map_eq (by rw [unit_covariance]; simp)
  have hY : (fun x : E × E => toEuclideanLin (1 : M) 0 +
      (∑ _ : Fin 1, toEuclideanLin (1 : M) x.1) + x.2) = Y := by
    funext x
    simp [Y]
  dsimp only at h
  rw [hY, unit_covariance] at h
  filter_upwards [h.2.2] with y hy
  simpa only [Fin.sum_univ_one] using (hy 0).2.2.2.1.trans (scalar_moment y)

-- With a fitted intercept rather than a known zero one, the residual vanishes. Only
-- the posterior variance, not the squared conditional mean at zero intercept, enters the M-step.
example (y : E) (lp : ℝ → ℝ) :
    emUpdate (1 : M) (m := fun _ : Fin 1 => 1) (fun _ => 1) (1 / 2) (fun _ => 1 / 2)
      (fun _ => lp) y = (y, 0, fun _ => varianceMaximizers 1 lp (1 / 4)) := by
  unfold emUpdate
  rw [unit_covariance]
  norm_num [glsMatrix, residualVariance, locusMean, locusCovariance, squaredEffect,
    Matrix.toEuclideanLin, Matrix.trace, Matrix.diag]

-- Two blocks of sizes one and two contribute three units to a scalar residual of five.
-- The residual update is 5(5 - 3), not the square of the remaining residual.
example : residualVariance (0 : M) (m := fun k : Fin 2 => k.val + 1)
    (fun _ => Matrix.of fun _ _ => 1) 0 (fun _ => WithLp.toLp 2 fun _ => 1)
    (WithLp.toLp 2 fun _ => 5) = 10 := by
  norm_num [residualVariance, Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]

end DomainsTest.Biology.StatisticalGenetics.EMBayesianLasso
