/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SchulzBernoulliOptimum

/-!
# Esseen’s constant as the threshold for two-point laws

The examples apply `schulz2016BernoulliOptimum_holds`: every coefficient above Esseen's constant
gives a Berry–Esseen bound for all standardized two-point laws and all positive sample sizes, and
no coefficient below it does.
-/

open MeasureTheory BerryEsseenConstant BerryEsseenModel

example {C : ℝ} (hC : esseenConstant < C) {μ : Measure ℝ} (hμ : IsBernoulliLaw μ) (n : ℕ+) :
    kolmogorovError μ n ≤ C * thirdMoment μ / Real.sqrt (n.1 : ℝ) := by
  have h : bernoulliValue = esseenConstant := BerryEsseenWanted.schulz2016BernoulliOptimum_holds
  obtain ⟨D, hD, hDC⟩ := exists_lt_of_csInf_lt bernoulliAdmissible_nonempty (h.trans_lt hC)
  exact (hD μ hμ n).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hDC.le (thirdMoment_nonnegative μ)) (Real.sqrt_nonneg _))

example {C : ℝ} (hC : C < esseenConstant) : ¬ IsBernoulliAdmissible C := by
  have h : bernoulliValue = esseenConstant := BerryEsseenWanted.schulz2016BernoulliOptimum_holds
  exact fun hadm ↦ hC.not_ge (h ▸ csInf_le bernoulliAdmissible_bddBelow hadm)
