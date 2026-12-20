/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.SibPairHasemanElston
import Mathlib.Tactic.NormNum

open WantedExt.Biology.SibPairHasemanElstonWanted

private lemma cases_one {α : Type*} (a : α) (g : Fin 2 → α) :
    (Fin.cases a g (1 : Fin 3) : α) = g 0 := rfl

private lemma cases_two {α : Type*} (a : α) (g : Fin 2 → α) :
    (Fin.cases a g (2 : Fin 3) : α) = g 1 := rfl

-- The sample mean and the empirical sharing variance use the divisor `n`.
example : sampleMean ![1, 2, 3] = 2 := by
  norm_num [sampleMean, Fin.sum_univ_succ]

example : sharingVariance ![0, 1] = 1 / 4 := by
  norm_num [sharingVariance, centered, sampleMean, Fin.sum_univ_succ]

-- Two pairs sharing `0` and `1` with squared differences `4` and `1`: the centered slope is
-- `(-1/2 * 4 + 1/2 * 1) / (1/4 + 1/4) = -3`.
example : slopeEstimate ![0, 1] ![4, 1] = -3 := by
  simp only [slopeEstimate, MathlibExt.Biology.StatisticalGenetics.GREML.heEstimate,
    MathlibExt.Biology.StatisticalGenetics.GREML.pairs, Finset.sum_filter, Fintype.sum_prod_type,
    Fin.sum_univ_succ, regressionMatrix]
  norm_num [cases_one, cases_two, centered, sampleMean, Fin.sum_univ_succ]

example : squaredDifferences ![((2 : ℝ), 0), (1, 0)] = ![4, 1] := by
  ext i
  fin_cases i <;> norm_num [squaredDifferences]

-- The heritability estimate is minus the slope over twice the phenotypic variance estimate.
example : heritabilityEstimate ![0, 1] ![((2 : ℝ), 0), (1, 0)] (3 / 2) = 1 := by
  have hd : squaredDifferences ![((2 : ℝ), 0), (1, 0)] = ![4, 1] := by
    ext i
    fin_cases i <;> norm_num [squaredDifferences]
  have hs : slopeEstimate ![0, 1] ![4, 1] = -3 := by
    simp only [slopeEstimate, MathlibExt.Biology.StatisticalGenetics.GREML.heEstimate,
      MathlibExt.Biology.StatisticalGenetics.GREML.pairs, Finset.sum_filter,
      Fintype.sum_prod_type, Fin.sum_univ_succ, regressionMatrix]
    norm_num [cases_one, cases_two, centered, sampleMean, Fin.sum_univ_succ]
  rw [heritabilityEstimate, hd, hs]
  norm_num

-- At the true phenotypic variance the linearization is the plug-in ratio.
example (x : Fin 2 → ℝ) (y : Fin 2 → ℝ × ℝ) (p a : ℝ) :
    linearizedHeritability x y p p a = heritabilityEstimate x y p := by
  simp [linearizedHeritability, heritabilityEstimate]
