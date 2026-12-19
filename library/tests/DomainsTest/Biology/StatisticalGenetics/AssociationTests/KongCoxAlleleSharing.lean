/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.KongCoxAlleleSharing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open WantedExt.Biology.StatisticalGenetics.KongCoxAlleleSharingWanted

-- The two log-affine terms have different signed slopes and both contribute to the score.
example : HasDerivAt (fun δ : ℝ => Real.log (1 + δ * 6) + Real.log (1 + δ * (-1))) 5 0 := by
  have h := hasDerivAt_sum_log_zero (![(2 : ℝ), 1]) (![3, -1])
  norm_num [Fin.sum_univ_two] at h ⊢
  exact h

-- An empty set of pedigrees gives the constant zero function and zero score.
example : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := by
  simpa using (hasDerivAt_sum_log_zero (ι := Fin 0) (fun _ => 1) (fun _ => 1))

-- Independent of `likelihood_eq`: sum the two null observation contributions.
example : likelihood (fun _ : Fin 2 => 1 / 2) ![-1, 1] ![1 / 4, 3 / 4] 1 0 = 1 / 2 := by
  rw [likelihood_zero]
  norm_num [Fin.sum_univ_two]

-- The factorization's public API at a positive parameter, with a nonzero baseline.
example (hvar : 0 < nullVariance (fun _ : Fin 2 => 1 / 2) ![-1, 1]) :
    likelihood (fun _ : Fin 2 => 1 / 2) ![-1, 1] ![1 / 4, 3 / 4] 1 (1 / 2) =
      (1 / 2) * (1 + (1 / 2) *
        posteriorMeanScore (fun _ : Fin 2 => 1 / 2) ![-1, 1] ![1 / 4, 3 / 4]) := by
  have h := likelihood_eq (fun _ : Fin 2 => 1 / 2) ![-1, 1] ![1 / 4, 3 / 4]
    (by norm_num [Fin.sum_univ_two]) hvar (by norm_num [Fin.sum_univ_two]) 1 (1 / 2)
  rw [likelihood_zero] at h
  norm_num [Fin.sum_univ_two] at h
  exact h

-- Compute the two masses from the null mean 0 and variance 1. The first loses 1/4 and
-- the second gains 1/4, so the tilted masses still sum to one.
example :
    let P₀ : Fin 2 → ℝ := fun _ => 1 / 2
    let S : Fin 2 → ℝ := ![-1, 1]
    linearModel P₀ S 1 (1 / 2) 0 = 1 / 4 ∧ linearModel P₀ S 1 (1 / 2) 1 = 3 / 4 ∧
      (∑ v, linearModel P₀ S 1 (1 / 2) v) = 1 := by
  intro P₀ S
  have hμ : ∑ v, P₀ v * S v = 0 := by norm_num [P₀, S, Fin.sum_univ_two]
  have hσ : ∑ v, P₀ v * (S v - 0) ^ 2 = 1 := by norm_num [P₀, S, Fin.sum_univ_two]
  have h₀ : linearModel P₀ S 1 (1 / 2) 0 = 1 / 4 := by
    rw [linearModel_eq_of_mean_variance P₀ S 1 (1 / 2) 0 hμ hσ]
    norm_num [P₀, S]
  have h₁ : linearModel P₀ S 1 (1 / 2) 1 = 3 / 4 := by
    rw [linearModel_eq_of_mean_variance P₀ S 1 (1 / 2) 1 hμ hσ]
    norm_num [P₀, S]
  exact ⟨h₀, h₁, by rw [Fin.sum_univ_two, h₀, h₁]; norm_num⟩

-- Client of the total-mass API at the same nonzero tilt.
example (hvar : 0 < nullVariance (fun _ : Fin 2 => 1 / 2) ![-1, 1]) :
    (∑ v, linearModel (fun _ : Fin 2 => 1 / 2) ![-1, 1] 1 (1 / 2) v) = 1 :=
  sum_linearModel _ _ (by norm_num [Fin.sum_univ_two]) hvar 1 (1 / 2)
