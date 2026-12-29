/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.BrownMethod
import Mathlib.Tactic.NormNum

/-!
# Brown's method checks

Two sources: without null covariance the scale is `1`, there are `4` degrees of freedom and
Brown's p-value is Fisher's; with null covariance `1` between the two sources the scale is
`5 / 4`, there are `16 / 5` degrees of freedom, and their product is the mean `4`.
-/

namespace DomainsTest.Biology.Omics.BrownMethod

open Domains.Biology.Omics.BrownMethod MathlibExt.Probability.Statistics.MetaAnalysis
open ProbabilityTheory

/-- Two independent sources: scale `1` and `4` degrees of freedom. -/
example : scale (fun _ _ : Fin 2 => (0 : ℝ)) = 1 ∧ dof (fun _ _ : Fin 2 => (0 : ℝ)) = 4 := by
  have h := scale_eq_one_and_dof_eq_of_cov_zero (k := 2) (by norm_num) (fun _ _ => 0)
    (fun _ _ _ => rfl)
  norm_num at h
  exact h

/-- Two independent sources: Brown's p-value is Fisher's p-value `Pr(χ²₄ > X)`. -/
example (p : Fin 2 → ℝ) :
    brownPValue (fun _ _ => 0) p = (chiSquareSurvival 4 (fisherStatistic p)).toReal :=
  brownPValue_eq_fisher_of_cov_zero (k := 2) (by norm_num) _ (fun _ _ _ => rfl) p

/-- Null covariance `1` between two sources: scale `5 / 4`, `16 / 5` degrees of freedom. -/
example :
    scale (fun _ _ : Fin 2 => (1 : ℝ)) = 5 / 4 ∧ dof (fun _ _ : Fin 2 => (1 : ℝ)) = 16 / 5 := by
  constructor <;> norm_num [scale, dof, fisherVariance, fisherMean, Fin.sum_univ_two]

/-- Null covariance `1`: the scale exceeds `1`, there are fewer than `4` degrees of freedom, and
their product is the mean `4`. -/
example : 1 < scale (fun _ _ : Fin 2 => (1 : ℝ)) ∧ dof (fun _ _ : Fin 2 => (1 : ℝ)) < 2 * 2 ∧
    scale (fun _ _ : Fin 2 => (1 : ℝ)) * dof (fun _ _ : Fin 2 => (1 : ℝ)) = 2 * 2 := by
  have hpos : (0 : ℝ) < ∑ i : Fin 2, ∑ j ∈ Finset.Ioi i, (fun _ _ : Fin 2 => (1 : ℝ)) i j := by
    norm_num [Fin.sum_univ_two]
  refine ⟨one_lt_scale _ hpos, by exact_mod_cast dof_lt _ hpos, ?_⟩
  exact_mod_cast scale_mul_dof (k := 2) (by norm_num) _
    (by norm_num [fisherVariance, Fin.sum_univ_two])

end DomainsTest.Biology.Omics.BrownMethod
