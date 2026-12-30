/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bayesian.Basic

/-!
# Converting posterior model probabilities between priors

For finitely many models with positive prior probabilities and positive finite
marginal likelihoods, the posterior probabilities under two priors satisfy Bayes'
rule, and the posterior under the new prior is recovered from the posterior under
the old one by reweighting with the ratio of the priors.

* `posterior_model_prior_conversion`: Bayes' rule for both priors; posterior odds
  under the new prior from the new prior odds and the likelihood ratios, hence from
  the change in prior odds and the old posterior odds; the reweighting formula; both
  posteriors sum to one; the Bayes factor `L i / L j` is the same under either prior.

The proof takes `toReal` of `bayesPosterior_apply_singleton` (the evidence is a finite
sum of positive finite terms) and finishes by real algebra.

Source: Z. Yang and B. Rannala, "Unguided species delimitation using DNA sequence data from
multiple loci", Molecular Biology and Evolution 31 (2014), 3125–3135, Discussion,
equations (1)–(2), doi:10.1093/molbev/msu279, PMCID: PMC4245825.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExt.Biology.PosteriorModelPriorConversion

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-- Real-valued Bayes formula for finitely many models: `toReal` of
`Cslib.MachineLearning.Bayesian.bayesPosterior_apply_singleton`. Each evidence summand
is finite since the prior is finite and the likelihoods are finite by hypothesis. -/
private theorem bayesPosterior_toReal_singleton
    {ι 𝓧 : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]
    (κ : Kernel ι 𝓧) (μ : Measure ι) [IsProbabilityMeasure μ] (x : 𝓧)
    (hL : ∀ i, 0 < κ i {x} ∧ κ i {x} < ⊤) (i : ι) :
    (Cslib.MachineLearning.Bayesian.bayesPosterior κ μ x {i}).toReal
      = (μ {i}).toReal * (κ i {x}).toReal
        / ∑ k, (μ {k}).toReal * (κ k {x}).toReal := by
  have hfin : ∀ k, μ {k} * κ k {x} ≠ ⊤ := fun k =>
    ENNReal.mul_ne_top (MeasureTheory.measure_ne_top μ _) (ne_of_lt (hL k).2)
  rw [Cslib.MachineLearning.Bayesian.bayesPosterior_apply_singleton,
    ENNReal.toReal_div, ENNReal.tsum_toReal_eq hfin, tsum_fintype]
  simp only [ENNReal.toReal_mul]

/-- The positive normalizing sum cancels from posterior odds, leaving prior odds
multiplied by the likelihood ratio. -/
private theorem posterior_odds
    {ι : Type*} [Fintype ι] {π L P : ι → ℝ}
    (hP : ∀ i, P i = π i * L i / ∑ k, π k * L k)
    (hS : 0 < ∑ k, π k * L k) (i j : ι) :
    P i / P j = (π i / π j) * (L i / L j) := by
  rw [hP i, hP j, div_div_div_cancel_right₀ hS.ne', mul_div_mul_comm]

/-- For positive prior masses and a positive normalizing sum, dividing posterior
odds by prior odds gives the likelihood ratio. -/
private theorem bayes_factor_single
    {ι : Type*} [Fintype ι] {π L P : ι → ℝ}
    (hπ : ∀ i, 0 < π i)
    (hP : ∀ i, P i = π i * L i / ∑ k, π k * L k)
    (hS : 0 < ∑ k, π k * L k) (i j : ι) :
    (P i / P j) / (π i / π j) = L i / L j := by
  rw [posterior_odds hP hS i j, mul_div_cancel_left₀ _ (div_pos (hπ i) (hπ j)).ne']

/-- The new posterior reweights the old one by `π' / π` and normalizes. Each
reweighted mass equals the new unnormalized mass divided by the old normalizing sum,
so the weights sum to the ratio of the normalizing sums. Only the old prior masses
and the old normalizing sum need to be positive. -/
private theorem reweight
    {ι : Type*} [Fintype ι] {π π' L P P' : ι → ℝ}
    (hπ : ∀ i, 0 < π i)
    (hP : ∀ i, P i = π i * L i / ∑ k, π k * L k)
    (hP' : ∀ i, P' i = π' i * L i / ∑ k, π' k * L k)
    (hS : 0 < ∑ k, π k * L k) (i : ι) :
    P' i = ((π' i / π i) * P i) / ∑ k, (π' k / π k) * P k := by
  have hw : ∀ k, (π' k / π k) * P k = (π' k * L k) / ∑ k, π k * L k := by
    intro k
    rw [hP k, ← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ (hπ k).ne']
  simp only [hP' i, hw, ← Finset.sum_div, div_div_div_cancel_right₀ hS.ne']

/-- Each posterior sums to one: the sum of the normalized masses is the normalizing
sum divided by itself. Needs the normalizing sum to be positive. -/
private theorem sum_posterior_eq_one
    {ι : Type*} [Fintype ι] {π L P : ι → ℝ}
    (hP : ∀ i, P i = π i * L i / ∑ k, π k * L k)
    (hS : 0 < ∑ k, π k * L k) : ∑ i, P i = 1 := by
  simp only [hP, ← Finset.sum_div]
  exact div_self (ne_of_gt hS)

/-- For a finite measure `μ` on a finite nonempty measurable space giving every
point positive mass, and positive reals `L i`: the real masses `(μ {i}).toReal` are
positive, and so is the normalizing sum `∑ k, (μ {k}).toReal * L k`. -/
private theorem prior_toReal_pos
    {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    (μ : Measure ι) [IsFiniteMeasure μ] {L : ι → ℝ}
    (hμ : ∀ i, 0 < μ {i}) (hL : ∀ i, 0 < L i) :
    (∀ i, 0 < (μ {i}).toReal) ∧ 0 < ∑ k, (μ {k}).toReal * L k := by
  have hπr : ∀ i, 0 < (μ {i}).toReal := fun i ↦
    ENNReal.toReal_pos (ne_of_gt (hμ i)) (MeasureTheory.measure_ne_top μ _)
  exact ⟨hπr, Finset.sum_pos (fun i _ ↦ mul_pos (hπr i) (hL i)) Finset.univ_nonempty⟩

/-- **Converting posterior model probabilities between priors.** Let `ι` be a finite nonempty
type of models and `𝓧` a type of observations, both measurable spaces with measurable
singletons. Let `μ` and `μ'` be prior probability measures on `ι` assigning positive
probability to every model, and let `κ` be a kernel from `ι` to `𝓧` whose masses `κ i {x}` at
the observation `x` are positive and finite: the marginal likelihoods, after integrating out
each model's parameters and latent gene trees. Write `π i`, `π' i` and `L i` for the real
values of `μ {i}`, `μ' {i}` and `κ i {x}`, and `P i`, `P' i` for those of the singleton masses
of `bayesPosterior κ μ x` and `bayesPosterior κ μ' x`.

Then `P` and `P'` satisfy Bayes' rule, `P i = π i * L i / ∑ k, π k * L k` and likewise for
`π'`. Changing the model prior multiplies posterior odds by the change in prior odds,
`P' i / P' j = (π' i / π' j) * (L i / L j) = (π' i / π' j) * (π j / π i) * (P i / P j)`, and
recovers the new posterior by reweighting the old probabilities by `π' / π` and normalizing,
`P' i = (π' i / π i) * P i / ∑ k, (π' k / π k) * P k`. Both posteriors sum to one. Dividing
posterior odds by prior odds gives the same Bayes factor `L i / L j` under either prior.

The kernel need not be Markov: its masses at `x` encode marginal likelihood values, which
may exceed one. Finiteness ensures these masses have their usual real-valued interpretation.

Source: Z. Yang and B. Rannala, "Unguided species delimitation using DNA sequence data from
multiple loci", Molecular Biology and Evolution 31 (2014), 3125–3135, Discussion,
equations (1)–(2), doi:10.1093/molbev/msu279, PMCID: PMC4245825. -/
public theorem posterior_model_prior_conversion
    {ι 𝓧 : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]
    (κ : Kernel ι 𝓧) (μ μ' : Measure ι)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (x : 𝓧)
    (hμ : ∀ i, 0 < μ {i}) (hμ' : ∀ i, 0 < μ' {i})
    (hL : ∀ i, 0 < κ i {x} ∧ κ i {x} < ⊤) :
    let π : ι → ℝ := fun i ↦ (μ {i}).toReal
    let π' : ι → ℝ := fun i ↦ (μ' {i}).toReal
    let L : ι → ℝ := fun i ↦ (κ i {x}).toReal
    let P : ι → ℝ := fun i ↦
      (Cslib.MachineLearning.Bayesian.bayesPosterior κ μ x {i}).toReal
    let P' : ι → ℝ := fun i ↦
      (Cslib.MachineLearning.Bayesian.bayesPosterior κ μ' x {i}).toReal
    (∀ i, P i = π i * L i / ∑ k, π k * L k) ∧
    (∀ i, P' i = π' i * L i / ∑ k, π' k * L k) ∧
    (∀ i j, P' i / P' j = (π' i / π' j) * (L i / L j) ∧
      P' i / P' j = (π' i / π' j) * (π j / π i) * (P i / P j)) ∧
    (∀ i, P' i = ((π' i / π i) * P i) / ∑ k, (π' k / π k) * P k) ∧
    (∑ i, P i = 1) ∧ (∑ i, P' i = 1) ∧
    (∀ i j, (P i / P j) / (π i / π j) = L i / L j ∧
      (P' i / P' j) / (π' i / π' j) = L i / L j)
    := by
  have hLr : ∀ i, 0 < (κ i {x}).toReal := fun i ↦
    ENNReal.toReal_pos (ne_of_gt (hL i).1) (ne_of_lt (hL i).2)
  obtain ⟨hπr, hS⟩ := prior_toReal_pos μ hμ hLr
  obtain ⟨hπr', hS'⟩ := prior_toReal_pos μ' hμ' hLr
  have hP := bayesPosterior_toReal_singleton κ μ x hL
  have hP' := bayesPosterior_toReal_singleton κ μ' x hL
  have hFactor := bayes_factor_single hπr hP hS
  have hFactor' := bayes_factor_single hπr' hP' hS'
  intro π π' L P P'
  refine ⟨hP, hP', ?_, reweight hπr hP hP' hS, sum_posterior_eq_one hP hS,
    sum_posterior_eq_one hP' hS', fun i j ↦ ⟨hFactor i j, hFactor' i j⟩⟩
  intro i j
  have hOdds := posterior_odds hP' hS' i j
  refine ⟨hOdds, ?_⟩
  rw [hOdds, mul_assoc, ← inv_div (π i) (π j), ← div_eq_inv_mul, hFactor i j]

end CSLibExt.Biology.PosteriorModelPriorConversion
