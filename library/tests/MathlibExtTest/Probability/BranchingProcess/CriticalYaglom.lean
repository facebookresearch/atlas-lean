/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.CriticalYaglom
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Critical branching with zero-or-three and fair zero-or-two offspring -/

open MathlibExt.Probability.GaltonWatson MeasureTheory ProbabilityTheory Filter Set Real Topology
open scoped ENNReal ProbabilityTheory

namespace MathlibExtTest.Probability.GaltonWatsonYaglom

private noncomputable abbrev p : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩
private noncomputable abbrev μ := bernoulliMeasure (3 : ℕ) 0 p
private abbrev X (k : ℕ) : ℝ := k

private lemma moment : MemLp X 2 μ :=
  (memLp_two_iff_integrable_sq measurable_from_nat.aestronglyMeasurable).2
    (integrable_bernoulliMeasure ..)

private lemma mean_one : (∫ k, X k ∂μ) = 1 := by
  rw [integral_bernoulliMeasure]; norm_num [p, X]

private lemma var_two : Var[X; μ] = 2 := by
  rw [variance_eq_sub moment, mean_one, integral_bernoulliMeasure]; norm_num [p, X]

-- The finite second moment gives the constant one, rather than the constant two for
-- symmetric binary offspring. Positivity is established at every generation, including zero.
example : (∀ n, 0 < (law μ n).real (Ioi 0)) ∧
    Tendsto (fun n : ℕ ↦ n * (law μ n).real (Ioi 0)) atTop (𝓝 1) := by
  have h := critical_survival_asymptotic μ mean_one
    (show 0 < Var[X; μ] by rw [var_two]; norm_num)
  simpa only [var_two, div_self (by norm_num : (2 : ℝ) ≠ 0)] using h

-- Combining the two limit laws gives the *unconditional* probability of exceeding n.
example : Tendsto (fun n : ℕ ↦ n * (law μ n).real (Ioi n)) atTop (𝓝 (exp (-1))) := by
  have hv : 0 < Var[X; μ] := by rw [var_two]; norm_num
  obtain ⟨hpos, hsurv⟩ := critical_survival_asymptotic μ mean_one hv
  let Q (n : ℕ) := (law μ n)[|Ioi 0]
  have hQ (n : ℕ) : IsProbabilityMeasure (Q n) := cond_isProbabilityMeasure (by
    intro he; simpa [measureReal_def, he] using hpos n)
  have hE := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  have rate : 2 / Var[fun k : ℕ ↦ (k : ℝ); μ] = 1 := by
    rw [show Var[fun k : ℕ ↦ (k : ℝ); μ] = 2 from var_two]; norm_num
  have hw : TendstoInDistribution (fun (n k : ℕ) ↦ (k : ℝ) / n) atTop id Q (expMeasure 1) := by
    simpa only [Q, rate] using critical_yaglom μ mean_one hv
  have hn : NullSingletonClass (expMeasure 1) := by unfold expMeasure gammaMeasure; infer_instance
  have he := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw.tendsto
    (E := Ioi (1 : ℝ)) (by change (expMeasure 1).map id (frontier (Ioi 1)) = 0; simp)
  change Tendsto (fun n ↦ ((Q n).map (fun k : ℕ ↦ (k : ℝ) / n)) (Ioi 1)) atTop
    (𝓝 ((expMeasure 1).map id (Ioi 1))) at he
  rw [Measure.map_id] at he
  have hr := (ENNReal.tendsto_toReal (measure_ne_top (expMeasure 1) (Ioi 1))).comp he
  have hval : (expMeasure 1).real (Ioi 1) = exp (-1) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
      cdf_expMeasure_eq (by norm_num)]; norm_num
  change Tendsto (fun n : ℕ ↦ ((Q n).map (fun k : ℕ ↦ (k : ℝ) / n)).real (Ioi 1)) atTop
    (𝓝 ((expMeasure 1).real (Ioi 1))) at hr
  rw [hval] at hr
  rw [rate] at hsurv
  have hprod := hsurv.mul hr; rw [one_mul] at hprod
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb : (fun k : ℕ ↦ (k : ℝ) / n) ⁻¹' Ioi 1 = Ioi n := by
    ext k; change 1 < (k : ℝ) / n ↔ n < k; rw [lt_div_iff₀ hn', one_mul]; exact_mod_cast Iff.rfl
  rw [map_measureReal_apply measurable_from_nat measurableSet_Ioi, hb]
  have hsub : Ioi n ⊆ Ioi (0 : ℕ) := fun k hk ↦ hn.trans hk
  change _ * ((law μ n)[Ioi n | Ioi 0]).toReal = _
  rw [cond_apply measurableSet_Ioi, inter_eq_right.2 hsub, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (n : ℝ) * (law μ n).real (Ioi 0) *
    (((law μ n).real (Ioi 0))⁻¹ * (law μ n).real (Ioi n)) = _
  field_simp [(hpos n).ne']

-- Variance one distinguishes the exponential rate two from its mean one half.
private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev binary := bernoulliMeasure (2 : ℕ) 0 half

private lemma binary_mean : (∫ k, X k ∂binary) = 1 := by
  rw [integral_bernoulliMeasure]; norm_num [half, X]

private lemma binary_var : Var[X; binary] = 1 := by
  have hi : MemLp X 2 binary :=
    (memLp_two_iff_integrable_sq measurable_from_nat.aestronglyMeasurable).2
      (integrable_bernoulliMeasure ..)
  rw [variance_eq_sub hi, binary_mean, integral_bernoulliMeasure]; norm_num [half, X]

private lemma binary_pos_var : 0 < Var[X; binary] := by rw [binary_var]; exact zero_lt_one

example :
    have (n : ℕ) : IsProbabilityMeasure (law binary n)[|Ioi 0] := by
      apply cond_isProbabilityMeasure
      exact (measureReal_ne_zero_iff (measure_ne_top _ _)).mp
        ((critical_survival_asymptotic binary binary_mean binary_pos_var).1 n).ne'
    have : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure (by norm_num)
    TendstoInDistribution (fun (n k : ℕ) ↦ (k : ℝ) / n) atTop id
      (fun n ↦ (law binary n)[|Ioi 0]) (expMeasure 2) := by
  intro _ _
  simpa only [show Var[fun k : ℕ ↦ (k : ℝ); binary] = 1 from binary_var, div_one] using
    critical_yaglom binary binary_mean binary_pos_var

-- Zero variance excludes the deterministic-one law from Yaglom, not from finite-time survival.
example (n : ℕ) : 0 < (law (Measure.dirac (1 : ℕ)) n).real (Ioi 0) := by
  apply survival_pos_of_mean_ne_zero
  simp [mean, lintegral_dirac' _ measurable_from_nat]

end MathlibExtTest.Probability.GaltonWatsonYaglom
