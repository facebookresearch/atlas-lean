/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.WeightedKappa
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for weighted kappa with quadratic weights

For two categories with scores $0$ and $1$, the table with rows $(3/8, 1/8)$ and $(1/8, 3/8)$ has
quadratically weighted kappa $1/2$, which is also its Cohen's kappa. For three categories with
scores $0$, $1$, $2$, a second rater who gives the next category every time up, with the table $1/2$
at $(0, 1)$ and $1/2$ at $(1, 2)$, has concordance $1/3$ while Pearson's correlation is $1$: the
shift of one category is charged. No example assumes a hypothesis.
-/

@[expose] public section

open WantedExt.Biology.StatisticalGenetics.CohenKappaWanted MathlibExt.Probability.FiniteProbability

namespace DomainsTest.Biology.StatisticalGenetics.WeightedKappa

/-- A symmetric table on two categories. -/
noncomputable def symmetric : Fin 2 → Fin 2 → ℝ := ![![3 / 8, 1 / 8], ![1 / 8, 3 / 8]]

/-- For two categories, quadratic weights give the same value as Cohen's kappa, here `1/2`. -/
example : weightedKappa (fun t j => ((t : ℝ) - j) ^ 2) symmetric = 1 / 2 ∧
    kappa symmetric = 1 / 2 := by
  constructor
  · simp [weightedKappa, rowMargin, colMargin, symmetric, Fin.sum_univ_two]
    norm_num
  · simp [kappa, observed, chance, rowMargin, colMargin, symmetric, Fin.sum_univ_two]
    norm_num

/-- A second rater who gives the next category up every time. -/
noncomputable def shifted : Fin 3 → Fin 3 → ℝ :=
  ![![0, 1 / 2, 0], ![0, 0, 1 / 2], ![0, 0, 0]]

/-- A shift of one category: concordance `1/3` against Pearson's correlation `1`. -/
example : concordance (fun t => (t : ℝ)) shifted = 1 / 3 ∧
    pearson (fun t => (t : ℝ)) shifted = 1 := by
  have hm : rowMean (fun t => (t : ℝ)) shifted = 1 / 2 ∧
      colMean (fun t => (t : ℝ)) shifted = 3 / 2 := by
    constructor
    · simp [rowMean, expectation, rowMargin, shifted, Fin.sum_univ_three]
    · simp [colMean, expectation, colMargin, shifted, Fin.sum_univ_three]
      norm_num
  have hv : rowVar (fun t => (t : ℝ)) shifted = 1 / 4 ∧
      colVar (fun t => (t : ℝ)) shifted = 1 / 4 ∧
      scoreCov (fun t => (t : ℝ)) shifted = 1 / 4 := by
    refine ⟨?_, ?_, ?_⟩
    · simp [rowVar, variance, expectation, rowMargin, shifted, Fin.sum_univ_three]
      norm_num
    · simp [colVar, variance, expectation, colMargin, shifted, Fin.sum_univ_three]
      norm_num
    · simp [scoreCov, covariance, expectation, Fintype.sum_prod_type, shifted,
        Fin.sum_univ_three]
      norm_num
  constructor
  · rw [concordance, hv.1, hv.2.1, hv.2.2, hm.1, hm.2]; norm_num
  · rw [pearson, hv.1, hv.2.1, hv.2.2]
    rw [show (1 / 4 : ℝ) * (1 / 4) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

end DomainsTest.Biology.StatisticalGenetics.WeightedKappa
