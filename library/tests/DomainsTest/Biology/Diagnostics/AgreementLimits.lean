/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Diagnostics.AgreementLimits

/-!
# Tests for the estimated limits of agreement

The formula in terms of the readings, a two-subject sample, devices with a constant difference, and
the exchange of the two devices.
-/

open Domains.Biology.Diagnostics
open MathlibExt.Probability.FiniteProbability

namespace DomainsTest.Biology.Diagnostics.AgreementLimits

-- The two limits in terms of the readings.
private theorem limits_eq {n : ℕ} (a b : Fin n → ℝ) :
    let m := (∑ i, (a i - b i)) / n
    let s := √((∑ i, (a i - b i - m) ^ 2) / ((n : ℝ) - 1))
    agreementLimits a b = (m - 1.96 * s, m + 1.96 * s) := by
  have h : agreementLimits a b =
      (sampleMean (fun i => a i - b i) - 49 / 25 * √(sampleVarUnbiased fun i => a i - b i),
        sampleMean (fun i => a i - b i) + 49 / 25 * √(sampleVarUnbiased fun i => a i - b i)) := rfl
  rw [h, sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, Fintype.card_fin]
  norm_num

-- Two subjects with differences 2 and 0: the mean is 1 and, with divisor `n - 1 = 1`, the sample
-- variance is 2.
example : agreementLimits ![2, 0] ![0, 0] = (1 - 1.96 * √2, 1 + 1.96 * √2) := by
  rw [limits_eq]
  norm_num [Fin.sum_univ_two]

-- When the devices differ by the same amount `c` on every subject, both limits are `c`. With
-- `c = 0`, coincident readings give the limits 0 and 0.
example {n : ℕ} (hn : 2 ≤ n) (b : Fin n → ℝ) (c : ℝ) :
    agreementLimits (fun i => b i + c) b = (c, c) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [limits_eq]
  simp [hn0]

-- Exchanging the devices negates the limits and exchanges them.
example {n : ℕ} (a b : Fin n → ℝ) :
    agreementLimits b a = (-(agreementLimits a b).2, -(agreementLimits a b).1) := by
  have hm : (∑ i, (b i - a i)) / (n : ℝ) = -((∑ i, (a i - b i)) / n) := by
    rw [← neg_div, ← Finset.sum_neg_distrib]
    simp
  have hs (m : ℝ) : ∑ i, (b i - a i - -m) ^ 2 = ∑ i, (a i - b i - m) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [limits_eq, limits_eq, hm, hs]
  exact Prod.ext (by ring) (by ring)

end DomainsTest.Biology.Diagnostics.AgreementLimits
