/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DowkerHalfSumWatsonCosSumAlmostAsymptotic

/-!
# Tests of the almost-asymptotic expansion of Watson's cosine sum
-/

open MetaMathlibExt Real

-- At the smallest admissible indices, the second term gives a strict two-sided bound.
example :
    0 < -1 + 4 / π * log 2 - 2 * watsonExpansionTerm 1 2 1 ∧
    -1 + 4 / π * log 2 - 2 * watsonExpansionTerm 1 2 1 < 2 * watsonExpansionTerm 2 2 1 := by
  obtain ⟨r, hr, hr', he⟩ :=
    watson_cos_sum_almost_asymptotic 2 1 2 (by decide) (by decide) (by decide) (by decide)
  rw [watsonCosSum_two_one] at he
  norm_num [Real.sin_pi_div_two] at he
  have ht : 0 < watsonExpansionTerm 2 2 1 := by
    have hd := watson_odd_cotangent_deriv_neg 2 2 1 (by decide) (by decide) (by decide)
    rw [watsonExpansionTerm, bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 * 2 ≠ 1),
      show 2 * 2 = (4 : ℕ) by decide, bernoulli'_four]
    apply div_pos _ (by positivity)
    apply mul_pos_of_neg_of_neg _ hd
    apply mul_neg_of_pos_of_neg
    · exact mul_pos (by norm_num) (by positivity)
    · norm_num
  constructor
  · nlinarith [mul_pos hr ht]
  · nlinarith [mul_pos (sub_pos.mpr hr') ht]

-- A nonsymmetric angle at the upper frequency boundary and a longer truncation.
example : ∃ r : ℝ, r ∈ Set.Ioo 0 1 ∧
    watsonCosSum 5 4 =
      -(10 / π) * log (2 * sin (π * 4 / 5)) +
      2 * (watsonExpansionTerm 1 5 4 + watsonExpansionTerm 2 5 4) +
      2 * r * watsonExpansionTerm 3 5 4 := by
  obtain ⟨r, hr, hr', he⟩ :=
    watson_cos_sum_almost_asymptotic 5 4 3 (by decide) (by decide) (by decide) (by decide)
  refine ⟨r, ⟨hr, hr'⟩, ?_⟩
  rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 1 + 1)] at he
  norm_num at he ⊢
  exact he
