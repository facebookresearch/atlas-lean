/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.HiCTADBoundaryScanTendstoInMeasureGlrStatisticSubScanStatistic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Asymptotic equivalence of the negative binomial GLR and the scan statistic: checks

Applies `tendstoInMeasure_glrStatistic_sub_scanStatistic` to independent negative binomial counts
of size `1` and mean `2` on the infinite product space, with the midpoint boundaries `m n = n / 2`
(so `t = 1 / 2`), and reads off the probability bound for a fixed tolerance.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.Omics.HiCTADBoundaryScan
open WantedExt.Biology.HiCTADBoundaryScanWanted

namespace DomainsTest.Biology.HiCTADBoundaryScanTendstoInMeasureGlrStatisticSubScanStatistic

instance : IsProbabilityMeasure (negBinomialMeasure 1 2) :=
  isProbabilityMeasure_negBinomialMeasure one_pos zero_le_two

/-- Midpoint boundaries: `(n / 2) / n → 1 / 2`. -/
theorem tendsto_half_div : Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  have hlow : Tendsto (fun n : ℕ => (1 : ℝ) / 2 - 1 / 2 * (1 / (n : ℝ))) atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
      |>.const_sub (1 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hd : ((2 * (n / 2) + n % 2 : ℕ) : ℝ) = n := by exact_mod_cast Nat.div_add_mod n 2
    have hm : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt n two_pos)
    push_cast at hd
    rw [le_div_iff₀ hn']
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hc : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
    rw [div_le_iff₀ hn']
    linarith

/-- The product of `NB(1, 2)` laws over the cells `ℕ × ℕ`. -/
noncomputable abbrev productModel : Measure (ℕ × ℕ → ℕ) :=
  Measure.infinitePi fun _ : ℕ × ℕ => negBinomialMeasure 1 2

/-- The coordinates of the product model are independent. -/
theorem iIndepFun_productModel : iIndepFun (fun (p : ℕ × ℕ) (ω : ℕ × ℕ → ℕ) => ω p) productModel :=
  iIndepFun_infinitePi (P := fun _ : ℕ × ℕ => negBinomialMeasure 1 2) (X := fun _ => id)
    fun _ => measurable_id

/-- Each coordinate of the product model has the law `NB(1, 2)`. -/
theorem hasLaw_productModel (p : ℕ × ℕ) :
    HasLaw (fun ω : ℕ × ℕ → ℕ => ω p) (negBinomialMeasure 1 2) productModel :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ => negBinomialMeasure 1 2) p).hasLaw

/-- The concrete model: coordinates of the product of `NB(1, 2)` laws over `ℕ × ℕ`, with
midpoint boundaries. -/
theorem tendstoInMeasure_productModel :
    TendstoInMeasure productModel
      (fun n (ω : ℕ × ℕ → ℕ) => glrStatistic 1 (fun p => (ω p : ℝ)) n (n / 2) -
        scanStatistic (fun p => (ω p : ℝ)) n (n / 2) (2 + 2 ^ 2 / 1))
      atTop (fun _ => 0) := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 : ℝ) / 2 < 1 := by norm_num
  exact tendstoInMeasure_glrStatistic_sub_scanStatistic (r := 1) (μ₀ := 2) (t := 1 / 2)
    productModel one_pos two_pos h0 h1 (fun p ω => ω p) (fun p => measurable_pi_apply p)
    iIndepFun_productModel hasLaw_productModel (fun n => n / 2) tendsto_half_div

/-- For the concrete model, the probability that `|GLR - Z| ≥ 1/10` tends to `0`. -/
example : Tendsto (fun n : ℕ => productModel
      {ω | 1 / 10 ≤ |glrStatistic 1 (fun p => (ω p : ℝ)) n (n / 2) -
        scanStatistic (fun p => (ω p : ℝ)) n (n / 2) 6|}) atTop (𝓝 0) := by
  have h := tendstoInMeasure_iff_dist.mp tendstoInMeasure_productModel (1 / 10) (by norm_num)
  norm_num [Real.dist_eq] at h
  exact h

end DomainsTest.Biology.HiCTADBoundaryScanTendstoInMeasureGlrStatisticSubScanStatistic
