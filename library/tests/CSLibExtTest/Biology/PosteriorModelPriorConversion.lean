/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Biology.PosteriorModelPriorConversion

/-!
# Tests for converting posterior model probabilities between priors
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bayesian
open CSLibExt.Biology.PosteriorModelPriorConversion
open scoped ENNReal NNReal

namespace CSLibExtTest.Biology.PosteriorModelPriorConversion

/-- Two models with different likelihoods for the observation `true`: `1/4` under
`false` and `3/4` under `true`. -/
noncomputable def likelihood : Kernel Bool Bool :=
  Kernel.boolKernel
    ((1 / 4 : ℝ≥0) • Measure.dirac true + (3 / 4 : ℝ≥0) • Measure.dirac false)
    ((3 / 4 : ℝ≥0) • Measure.dirac true + (1 / 4 : ℝ≥0) • Measure.dirac false)

/-- A non-uniform prior: `1/3` on `true`, `2/3` on `false`. -/
noncomputable def prior : Measure Bool :=
  (1 / 3 : ℝ≥0) • Measure.dirac true + (2 / 3 : ℝ≥0) • Measure.dirac false

/-- A uniform prior on the two models. -/
noncomputable def prior' : Measure Bool :=
  (1 / 2 : ℝ≥0) • Measure.dirac true + (1 / 2 : ℝ≥0) • Measure.dirac false

instance : IsProbabilityMeasure prior := by
  refine ⟨?_⟩
  simp only [prior, add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul,
    mul_one, ← ENNReal.coe_add, ENNReal.coe_eq_one]
  apply NNReal.eq
  push_cast
  norm_num

instance : IsProbabilityMeasure prior' := by
  refine ⟨?_⟩
  simp only [prior', add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul,
    mul_one, ← ENNReal.coe_add, ENNReal.coe_eq_one]
  apply NNReal.eq
  push_cast
  norm_num

theorem likelihood_false_true :
    likelihood false {true} = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  simp [likelihood, Kernel.boolKernel_apply]

theorem likelihood_true_true :
    likelihood true {true} = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
  simp [likelihood, Kernel.boolKernel_apply]

theorem prior_true : prior {true} = ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
  simp [prior]

theorem prior_false : prior {false} = ((2 / 3 : ℝ≥0) : ℝ≥0∞) := by
  simp [prior]

theorem prior'_true : prior' {true} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  simp [prior']

theorem prior'_false : prior' {false} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  simp [prior']

theorem prior_pos : ∀ i : Bool, 0 < prior {i} := by
  intro i
  cases i
  · rw [prior_false]
    exact ENNReal.coe_pos.mpr (by norm_num)
  · rw [prior_true]
    exact ENNReal.coe_pos.mpr (by norm_num)

theorem prior'_pos : ∀ i : Bool, 0 < prior' {i} := by
  intro i
  cases i
  · rw [prior'_false]
    exact ENNReal.coe_pos.mpr (by norm_num)
  · rw [prior'_true]
    exact ENNReal.coe_pos.mpr (by norm_num)

theorem likelihood_pos :
    ∀ i : Bool, 0 < likelihood i {true} ∧ likelihood i {true} < ⊤ := by
  intro i
  cases i
  · rw [likelihood_false_true]
    exact ⟨ENNReal.coe_pos.mpr (by norm_num), ENNReal.coe_lt_top⟩
  · rw [likelihood_true_true]
    exact ⟨ENNReal.coe_pos.mpr (by norm_num), ENNReal.coe_lt_top⟩

theorem prior_true_toReal : (prior {true}).toReal = 1 / 3 := by
  rw [prior_true, ENNReal.coe_toReal]
  norm_num

theorem prior_false_toReal : (prior {false}).toReal = 2 / 3 := by
  rw [prior_false, ENNReal.coe_toReal]
  norm_num

theorem prior'_true_toReal : (prior' {true}).toReal = 1 / 2 := by
  rw [prior'_true, ENNReal.coe_toReal]
  norm_num

theorem prior'_false_toReal : (prior' {false}).toReal = 1 / 2 := by
  rw [prior'_false, ENNReal.coe_toReal]
  norm_num

theorem likelihood_true_toReal : (likelihood true {true}).toReal = 3 / 4 := by
  rw [likelihood_true_true, ENNReal.coe_toReal]
  norm_num

theorem likelihood_false_toReal : (likelihood false {true}).toReal = 1 / 4 := by
  rw [likelihood_false_true, ENNReal.coe_toReal]
  norm_num

/-- Bayes' rule: with prior `1/3`–`2/3` and likelihoods `3/4`–`1/4`, the posterior of
`true` is `3/5`. -/
theorem posterior_true :
    (bayesPosterior likelihood prior true {true}).toReal = 3 / 5 := by
  have h := (posterior_model_prior_conversion
    likelihood prior prior' true prior_pos prior'_pos likelihood_pos).1 true
  simp only [Fintype.sum_bool, prior_true_toReal, prior_false_toReal, likelihood_true_toReal,
    likelihood_false_toReal] at h
  norm_num at h
  exact h

/-- Bayes' rule: the posterior of `false` is `2/5`. -/
theorem posterior_false :
    (bayesPosterior likelihood prior true {false}).toReal = 2 / 5 := by
  have h := (posterior_model_prior_conversion
    likelihood prior prior' true prior_pos prior'_pos likelihood_pos).1 false
  simp only [Fintype.sum_bool, prior_true_toReal, prior_false_toReal, likelihood_true_toReal,
    likelihood_false_toReal] at h
  norm_num at h
  exact h

/-- Bayes' rule under the uniform prior: the posterior of `true` is `3/4`. -/
theorem posterior'_true :
    (bayesPosterior likelihood prior' true {true}).toReal = 3 / 4 := by
  have h := (posterior_model_prior_conversion
    likelihood prior prior' true prior_pos prior'_pos likelihood_pos).2.1 true
  simp only [Fintype.sum_bool, prior'_true_toReal, prior'_false_toReal, likelihood_true_toReal,
    likelihood_false_toReal] at h
  norm_num at h
  exact h

/-- Bayes' rule under the uniform prior: the posterior of `false` is `1/4`. -/
theorem posterior'_false :
    (bayesPosterior likelihood prior' true {false}).toReal = 1 / 4 := by
  have h := (posterior_model_prior_conversion
    likelihood prior prior' true prior_pos prior'_pos likelihood_pos).2.1 false
  simp only [Fintype.sum_bool, prior'_true_toReal, prior'_false_toReal, likelihood_true_toReal,
    likelihood_false_toReal] at h
  norm_num at h
  exact h

/-- Posterior odds under the new prior from the new prior odds and the likelihood
ratios: `(3/4) / (1/4) = 1 * 3`. -/
theorem odds_new_first :
    (bayesPosterior likelihood prior' true {true}).toReal
      / (bayesPosterior likelihood prior' true {false}).toReal = 3 := by
  have h := ((posterior_model_prior_conversion
    likelihood prior prior' true prior_pos prior'_pos likelihood_pos).2.2.1
    true false).1
  simp only [prior'_true_toReal, prior'_false_toReal, likelihood_true_toReal,
    likelihood_false_toReal] at h
  norm_num at h
  exact h

/-- Posterior odds under the new prior from the change in prior odds and the old
posterior odds: `(3/4) / (1/4) = 1 * 2 * (3/2)`. -/
theorem odds_new_second :
    (bayesPosterior likelihood prior' true {true}).toReal
      / (bayesPosterior likelihood prior' true {false}).toReal = 3 := by
  have h := ((posterior_model_prior_conversion
    likelihood prior prior' true prior_pos prior'_pos likelihood_pos).2.2.1
    true false).2
  simp only [prior'_true_toReal, prior'_false_toReal, prior_false_toReal, prior_true_toReal,
    posterior_true, posterior_false] at h
  norm_num at h
  exact h

/-- The new posterior from reweighting the old one by the ratio of the priors:
`(3/2) * (3/5)` normalized by `(3/2) * (3/5) + (3/4) * (2/5)` is `3/4`. -/
theorem posterior'_true_reweighted :
    (bayesPosterior likelihood prior' true {true}).toReal = 3 / 4 := by
  have h := (posterior_model_prior_conversion
    likelihood prior prior' true prior_pos prior'_pos likelihood_pos).2.2.2.1 true
  simp only [Fintype.sum_bool, prior'_true_toReal, prior'_false_toReal, prior_true_toReal,
    prior_false_toReal, posterior_true, posterior_false] at h
  norm_num at h
  exact h

/-- The posterior under the old prior sums to one. -/
theorem sum_posterior :
    (bayesPosterior likelihood prior true {true}).toReal
      + (bayesPosterior likelihood prior true {false}).toReal = 1 := by
  have h := (posterior_model_prior_conversion
    likelihood prior prior' true prior_pos prior'_pos likelihood_pos).2.2.2.2.1
  rw [Fintype.sum_bool] at h
  exact h

/-- The posterior under the new prior sums to one. -/
theorem sum_posterior' :
    (bayesPosterior likelihood prior' true {true}).toReal
      + (bayesPosterior likelihood prior' true {false}).toReal = 1 := by
  have h := (posterior_model_prior_conversion
    likelihood prior prior' true prior_pos prior'_pos likelihood_pos).2.2.2.2.2.1
  rw [Fintype.sum_bool] at h
  exact h

/-- The Bayes factor from the old prior's posterior and prior odds:
`((3/5) / (2/5)) / ((1/3) / (2/3)) = (3/4) / (1/4) = 3`. -/
theorem bayes_factor_old :
    ((bayesPosterior likelihood prior true {true}).toReal
        / (bayesPosterior likelihood prior true {false}).toReal)
      / ((prior {true}).toReal / (prior {false}).toReal) = 3 := by
  have h := ((posterior_model_prior_conversion
    likelihood prior prior' true prior_pos prior'_pos likelihood_pos).2.2.2.2.2.2
    true false).1
  simp only [likelihood_true_toReal, likelihood_false_toReal] at h
  norm_num at h
  exact h

/-- The Bayes factor from the new prior's posterior and prior odds:
`((3/4) / (1/4)) / ((1/2) / (1/2)) = (3/4) / (1/4) = 3`. -/
theorem bayes_factor_new :
    ((bayesPosterior likelihood prior' true {true}).toReal
        / (bayesPosterior likelihood prior' true {false}).toReal)
      / ((prior' {true}).toReal / (prior' {false}).toReal) = 3 := by
  have h := ((posterior_model_prior_conversion
    likelihood prior prior' true prior_pos prior'_pos likelihood_pos).2.2.2.2.2.2
    true false).2
  simp only [likelihood_true_toReal, likelihood_false_toReal] at h
  norm_num at h
  exact h

end CSLibExtTest.Biology.PosteriorModelPriorConversion
