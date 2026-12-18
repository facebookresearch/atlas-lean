/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RootedExtensionTail
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum

/-!
# Refined Poisson-binomial tail examples

Four independent trials with success probability `1 / 8` have mean `1 / 2`.
The relative excess `3` is above the switch, and the cutoff `2` has tail `323 / 4096`.
The examples apply
`ProbabilityTheory.RootedExtension.poissonBinomialTail_le_prefactor_mul_exp_neg_rate`
in `MathlibExtTest.Probability.RootedExtensionTail.attainable_cutoff` at that attainable cutoff
and in `MathlibExtTest.Probability.RootedExtensionTail.beyond_trial_count` at the cutoff `5`,
beyond the number of trials.
`MathlibExtTest.Probability.RootedExtensionTail.mean_four_eighths` and
`MathlibExtTest.Probability.RootedExtensionTail.switch_half_lt_three` verify their mean and switch.

E. Birmelé, *Detecting local network motifs*, Electron. J. Statist. 6 (2012), 908–933,
Sections 2–3, https://doi.org/10.1214/12-EJS698.
-/

namespace MathlibExtTest.Probability.RootedExtensionTail

open ProbabilityTheory ProbabilityTheory.RootedExtension Real
open ProbabilityTheory.PoissonBinomial (rate)

private lemma mean_four_eighths :
    (∑ _j : Fin 4, (1 / 8 : ℝ)) = 1 / 2 := by
  norm_num

private lemma switch_half_lt_three : switchPoint (1 / 2) < 3 := by
  have hpi := Real.pi_gt_three
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 16 * π * (1 / 2))
  have hroot := Real.sqrt_nonneg (1 + 16 * π * (1 / 2))
  have hden : (0 : ℝ) < 4 * π * (1 / 2) := by positivity
  have hnum : 1 + sqrt (1 + 16 * π * (1 / 2)) < 2 * (4 * π * (1 / 2)) := by
    nlinarith
  unfold switchPoint
  have hquot := (div_lt_iff₀ hden).mpr hnum
  linarith

example : poissonBinomialTail (fun _j : Fin 4 => (1 / 8 : ℝ)) 2 = 323 / 4096 := by
  rw [poissonBinomialTail_const]
  norm_num [binomTail, Finset.sum_Icc_succ_top, Nat.choose]

/-- `MathlibExtTest.Probability.RootedExtensionTail.attainable_cutoff` bounds a nonzero tail. -/
public theorem attainable_cutoff :
    (323 / 4096 : ℝ) ≤ prefactor (1 / 2) 3 * exp (-rate (1 / 2) 3) := by
  have h := poissonBinomialTail_le_prefactor_mul_exp_neg_rate
    (fun _j : Fin 4 => (1 / 8 : ℝ)) (by intro j; norm_num)
    (by rw [mean_four_eighths]; norm_num) 3
    (by rw [mean_four_eighths]; exact switch_half_lt_three) 2
    (by rw [mean_four_eighths]; norm_num)
  rw [mean_four_eighths, poissonBinomialTail_const] at h
  norm_num [binomTail, Finset.sum_Icc_succ_top, Nat.choose] at h
  exact h

example : poissonBinomialTail (fun _j : Fin 4 => (1 / 8 : ℝ)) 5 = 0 := by
  rw [poissonBinomialTail, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]

/-- `MathlibExtTest.Probability.RootedExtensionTail.beyond_trial_count`
tests the zero-tail branch. -/
public theorem beyond_trial_count : poissonBinomialTail (fun _j : Fin 4 => (1 / 8 : ℝ)) 5 ≤
    prefactor (1 / 2) 3 * exp (-rate (1 / 2) 3) := by
  simpa only [mean_four_eighths] using
    poissonBinomialTail_le_prefactor_mul_exp_neg_rate
      (fun _j : Fin 4 => (1 / 8 : ℝ)) (by intro j; norm_num)
      (by rw [mean_four_eighths]; norm_num) 3
      (by rw [mean_four_eighths]; exact switch_half_lt_three) 5
      (by rw [mean_four_eighths]; norm_num)

end MathlibExtTest.Probability.RootedExtensionTail
