/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.PoissonExcessRelativeRiskSumaCovarianceComputation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for transformed dose covariance and its arithmetic work

A nonidentity transformation of three distinct dose replicates has a nonsingular covariance
with a nonzero off-diagonal entry. Numerical tests check both retained work definitions. Corollaries
of the joint asymptotic bounds use dimensions growing at different polynomial rates.

Source: Z. Zhang et al., "Correction of confidence intervals in excess relative risk
models using Monte Carlo dosimetry systems with shared errors", PLoS ONE 12(4) (2017),
e0174641, Data and methods, the efficient calculation of the correction term,
https://doi.org/10.1371/journal.pone.0174641.
-/

@[expose] public section

namespace DomainsTest.Biology.PoissonExcessRelativeRiskSumaCovarianceComputation

open Matrix Filter
open MathlibExt.Probability.Statistics.PCA
open WantedExt.Biology.PoissonExcessRelativeRiskWanted

private def A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; -1, 1]

private def R : Matrix (Fin 2) (Fin 3) ℝ := !![1, 2, 4; 0, 3, 1]

example : sampleCov (A * R)ᵀ = A * sampleCov Rᵀ * Aᵀ :=
  (suma_covariance_computation 2).1 2 3 (by norm_num) (by norm_num) A R

example : sampleCov (A * R)ᵀ = !![13, 2; 2, 4] := by
  rw [(suma_covariance_computation 2).1 2 3 (by norm_num) (by norm_num) A R]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sampleCov_apply, colMean,
      A, R, Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num

example : efficientWork 2 2 3 = 61 ∧ directWork 2 2 3 = 85 := by
  norm_num [efficientWork, directWork, productWork, covarianceWork,
    Fin.sum_univ_two, Fin.sum_univ_three]

private theorem unequal_growth :
    Tendsto (fun t : ℕ => (t, t ^ 2, t ^ 3)) atTop atTop := by
  have h2 : Tendsto (fun t : ℕ => t ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_self_pow (by decide) t) tendsto_id
  have h3 : Tendsto (fun t : ℕ => t ^ 3) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_self_pow (by decide) t) tendsto_id
  simpa only [prod_atTop_atTop_eq, id_eq] using tendsto_id.prodMk (h2.prodMk h3)

example : Asymptotics.IsTheta (atTop : Filter ℕ)
    (fun t => (efficientWork t (t ^ 2) (t ^ 3) : ℝ))
    (fun t => ((t ^ 6 + t ^ 5 : ℕ) : ℝ)) := by
  have hpoly (t : ℕ) : t * t ^ 2 * t ^ 3 + t ^ 2 * t ^ 3 = t ^ 6 + t ^ 5 := by ring
  simpa only [Function.comp_def, hpoly] using
    (suma_covariance_computation 2).2.1.comp_tendsto unequal_growth

example : Asymptotics.IsTheta (atTop : Filter ℕ)
    (fun t => (directWork t (t ^ 2) (t ^ 3) : ℝ))
    (fun t => ((t ^ 7 + t ^ 6 : ℕ) : ℝ)) := by
  have hpoly (t : ℕ) : (t ^ 2) ^ 2 * t ^ 3 + t ^ 2 * (t ^ 2) ^ 2 =
      t ^ 7 + t ^ 6 := by ring
  simpa only [Function.comp_def, hpoly] using
    (suma_covariance_computation 2).2.2.comp_tendsto unequal_growth

end DomainsTest.Biology.PoissonExcessRelativeRiskSumaCovarianceComputation
