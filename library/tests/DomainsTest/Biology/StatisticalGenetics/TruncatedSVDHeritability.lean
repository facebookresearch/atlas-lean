/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.TruncatedSVDHeritability

/-! These examples distinguish the paper's `reportedGenomeVariance` approximation from the exact
null variance and check direction selection, unequal truncation levels and the stability cutoff. -/

open WantedExt.Biology.LocalSNPHeritabilityWanted (heritabilityVariance)
open WantedExt.Biology.TruncatedSVDHeritabilityWanted

example (b : Fin 2 → ℝ) :
    truncatedForm 1 ![2, 1] ![![1, 0], ![0, 1]] b = b 0 ^ 2 / 2 := by
  simp [truncatedForm, Finset.sum_filter, Fin.sum_univ_two, dotProduct]

example : genomeEstimator 10 ![1, 2] ![1 / 5, 2 / 5] = 3 / 7 := by
  norm_num [genomeEstimator, Fin.sum_univ_two]

example : CoupledEstimates 10 ![1, 2] ![1 / 5, 2 / 5] ![1 / 7, 2 / 7] := by
  intro i
  fin_cases i <;> norm_num [Finset.sum_filter, Fin.sum_univ_two]

example : reportedGenomeVariance 10 2 1 ≠ 2 * (2 : ℝ) / (10 - 2) ^ 2 := by
  norm_num [reportedGenomeVariance, heritabilityVariance]

example : ¬ (12 : ℝ) / (12 - 2 * 3) < 2 := by
  have h := (truncatedSVDHeritability_estimators (MeasureTheory.Measure.dirac ()) 12
    (by decide)).2.2.1 2 3 (by norm_num)
  exact fun hlt => (by norm_num : ¬ 2 * (2 : ℝ) * 3 < 12) (h.mp hlt)
