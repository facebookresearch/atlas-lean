/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.AssociationTests.KongCoxAdmissibility
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Domains.Biology.StatisticalGenetics.KongCoxAlleleSharing
open WantedExt.Biology.StatisticalGenetics.KongCoxAlleleSharingWanted
  (linearModel nullMean nullVariance)

-- Admissibility at the null endpoint δ = 0.
example : 0 ≤ linearModel (fun _ : Fin 2 => 1 / 2) ![-1, 1] 1 0 0 := by
  apply linearModel_nonneg _ _ (by intro v; norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by norm_num [nullVariance, nullMean, Fin.sum_univ_two]) (-1) 1 0
    (by intro v _; fin_cases v <;> norm_num) (by norm_num) (by norm_num)
  norm_num [nullVariance, nullMean, Fin.sum_univ_two]

-- Admissibility at the upper endpoint δ = σ / (γ (μ - a)) = 1, including an unsupported state.
example (v : Fin 3) : 0 ≤ linearModel ![1 / 2, 1 / 2, 0] ![-1, 1, -100] 1 1 v := by
  apply linearModel_nonneg _ _ (by intro w; fin_cases w <;> norm_num)
    (by norm_num [Fin.sum_univ_three])
    (by norm_num [nullVariance, nullMean, Fin.sum_univ_three]) (-1) 1 1
    (by intro w hw; fin_cases w <;> [norm_num; norm_num; norm_num at hw]) (by norm_num) (by norm_num)
  norm_num [nullVariance, nullMean, Fin.sum_univ_three]

-- Going strictly beyond that endpoint produces a negative mass at the minimum score.
example : linearModel (fun _ : Fin 2 => 1 / 2) ![-1, 1] 1 2 0 < 0 := by
  apply linearModel_neg_of_gt _ _ (by intro v; norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by norm_num [nullVariance, nullMean, Fin.sum_univ_two])
    0 (by norm_num) (by norm_num [nullMean, Fin.sum_univ_two]) 1 2 (by norm_num)
  norm_num [nullVariance, nullMean, Fin.sum_univ_two]

-- Empty pedigree index set still gives concavity of the zero log-likelihood ratio.
example : ConcaveOn ℝ {δ : ℝ | ∀ i : Fin 0, 0 < 1 + δ * ((Fin.elim0 i : ℝ) * 0)}
    (fun δ => ∑ i : Fin 0, Real.log (1 + δ * ((Fin.elim0 i : ℝ) * 0))) :=
  (concaveOn_sum_log (fun i : Fin 0 => (Fin.elim0 i : ℝ)) (fun _ => 0)).1

-- One informative pedigree suffices for strict concavity; another may have zero coefficient.
example : StrictConcaveOn ℝ {δ : ℝ | ∀ i : Fin 2, 0 < 1 + δ * ((![(0 : ℝ), 1] i) * 1)}
    (fun δ => ∑ i : Fin 2, Real.log (1 + δ * ((![(0 : ℝ), 1] i) * 1))) :=
  (concaveOn_sum_log ![0, 1] (fun _ => 1)).2 ⟨1, by norm_num⟩
