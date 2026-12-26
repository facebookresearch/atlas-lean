/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.RareVariantGlobalBayesFactor

import Mathlib.Tactic.NormNum

/-!
# Tests for the rare-variant global Bayes factor

The examples use two variants, two subjects with opposite disease outcomes, one covariate,
nonzero regression parameters, and an alternative mixture supported on both singleton models.
They check the mixture and posterior identities, both hypothesis-prior endpoints, model-size
expectations, inclusion/exclusion probabilities, rare-variant preference, and covariance bounds.

Source: F. Liang and M. Xiong, *Bayesian detection of causal rare variants under posterior
consistency*, PLoS ONE 8(7):e69633 (2013), equations 1–4 and Methods (priors, Bayes factor
estimation, rare variant detection), https://doi.org/10.1371/journal.pone.0069633.
-/

namespace DomainsTest.Biology.RareVariantGlobalBayesFactor

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.RareVariantGlobalBayesFactorWanted
open scoped BigOperators

private def genotypes (i j : Fin 2) : Fin 3 := if i = j then 2 else 1

private def covariates (i : Fin 2) (_ : Fin 1) : ℝ := if i = 0 then 1 else -1

private def outcomes (i : Fin 2) : Bool := i = 0

private def parameters : Parameters 2 1 := ((1, fun _ => 1), fun j => if j = 0 then 1 else -1)

private noncomputable def priors (_ : Finset (Fin 2)) : Measure (Parameters 2 1) :=
  Measure.dirac parameters

private noncomputable def weights (γ : Finset (Fin 2)) : ℝ :=
  if γ = {0} then 1 / 3 else if γ = {1} then 2 / 3 else 0

private noncomputable def frequencies (q : ℕ) (j : Fin q) : ℝ :=
  if j.val = 0 then 1 / 10 else 2 / 5

private def inclusion (_ : ℕ) (t : ℝ) : ℝ := 1 - t

private lemma subsets_two : (Finset.univ : Finset (Finset (Fin 2))) =
    {∅, {0}, {1}, {0, 1}} := by decide

private lemma sum_subsets_two (f : Finset (Fin 2) → ℝ) :
    ∑ γ, f γ = f ∅ + (f {0} + (f {1} + f {0, 1})) := by
  rw [subsets_two,
    Finset.sum_insert (show (∅ : Finset (Fin 2)) ∉ {{0}, {1}, {0, 1}} by decide),
    Finset.sum_insert (show ({0} : Finset (Fin 2)) ∉ {{1}, {0, 1}} by decide),
    Finset.sum_insert (show ({1} : Finset (Fin 2)) ∉ {{0, 1}} by decide),
    Finset.sum_singleton]

private theorem concreteResult (π₀ : ℝ) (hπ₀ : π₀ ∈ Set.Icc (0 : ℝ) 1) :
    let r := fun j => inclusion 2 (frequencies 2 j)
    let m₀ := modelEvidence 2 2 1 genotypes covariates outcomes priors ∅
    let m₁ := alternativeEvidence 2 2 1 genotypes covariates outcomes weights priors
    let BF := m₁ / m₀
    0 < m₀ ∧ 0 < m₁ ∧ 0 < π₀ * m₀ + (1 - π₀) * m₁ ∧
    BF = ∑ γ ∈ (Finset.univ : Finset (Finset (Fin 2))).filter (fun γ => γ ≠ ∅),
      weights γ * (modelEvidence 2 2 1 genotypes covariates outcomes priors γ / m₀) ∧
    alternativePosterior 2 2 1 genotypes covariates outcomes weights priors π₀ =
      (1 - π₀) * BF / (π₀ + (1 - π₀) * BF) ∧
    (∀ γ, IsProbabilityMeasure (parameterPrior 2 1 2 3 1 4 γ)) ∧
    (∀ γ, 0 ≤ alternativeWeight 2 r γ) ∧ (∑ γ, alternativeWeight 2 r γ = 1) ∧
    (variancePrior 2 3 1 4) (Set.Icc 1 4) = 1 ∧
    (∀ (γ : Finset (Fin 2)) (σ2 : ℝ), σ2 ∈ Set.Icc 1 4 →
      coefficientCovariance 2 γ σ2 = σ2 • (1 : Matrix γ γ ℝ) ∧
      ∀ (eig : ℝ) (v : γ → ℝ), v ≠ 0 →
        Matrix.mulVec (coefficientCovariance 2 γ σ2) v = eig • v →
        eig = σ2 ∧ eig ∈ Set.Icc 1 4) ∧
    (∀ (γ : Finset (Fin 2)) (eig : ℝ) (v : γ → ℝ), v ≠ 0 →
      Matrix.mulVec (marginalCoefficientCovariance 2 1 2 3 1 4 γ) v =
        eig • v → eig ∈ Set.Icc 1 4) ∧
    (∀ q, ∑ γ : Finset (Fin q),
      modelWeight q (fun j => inclusion q (frequencies q j)) γ = 1) ∧
    (∀ q (s t : Finset (Fin q)), Disjoint s t →
      (∑ γ ∈ (Finset.univ : Finset (Finset (Fin q))).filter
          (fun γ => s ⊆ γ ∧ Disjoint t γ),
        modelWeight q (fun j => inclusion q (frequencies q j)) γ) =
      (∏ j ∈ s, inclusion q (frequencies q j)) * (∏ j ∈ t, (1 - inclusion q (frequencies q j)))) ∧
    (∀ q (i j : Fin q), frequencies q i ≤ frequencies q j →
      (∑ γ ∈ (Finset.univ : Finset (Finset (Fin q))).filter (fun γ => j ∈ γ),
        modelWeight q (fun l => inclusion q (frequencies q l)) γ) ≤
      ∑ γ ∈ (Finset.univ : Finset (Finset (Fin q))).filter (fun γ => i ∈ γ),
        modelWeight q (fun l => inclusion q (frequencies q l)) γ) ∧
    (∀ q, expectedModelSize q (fun j => inclusion q (frequencies q j)) =
      ∑ j, inclusion q (frequencies q j)) ∧
    (let μrare := parameterPrior 2 1 2 3 1 4
     let wrare := alternativeWeight 2 r
     let mrare₀ := modelEvidence 2 2 1 genotypes covariates outcomes μrare ∅
     let mrare₁ := alternativeEvidence 2 2 1 genotypes covariates outcomes wrare μrare
     let BFrare := mrare₁ / mrare₀
     BFrare = ∑ γ ∈ (Finset.univ : Finset (Finset (Fin 2))).filter (fun γ => γ ≠ ∅),
       wrare γ * (modelEvidence 2 2 1 genotypes covariates outcomes μrare γ / mrare₀) ∧
     alternativePosterior 2 2 1 genotypes covariates outcomes wrare μrare π₀ =
       (1 - π₀) * BFrare / (π₀ + (1 - π₀) * BFrare)) :=
  globalBayesFactor_eq_mixture_and_posterior 2 2 1 genotypes covariates outcomes priors
    (by intro γ; unfold priors; infer_instance) weights
    (by
      intro γ
      unfold weights
      split
      · norm_num
      · split <;> norm_num)
    (by norm_num [weights,
      show (∅ : Finset (Fin 2)) ≠ {0} by decide,
      show (∅ : Finset (Fin 2)) ≠ {1} by decide])
    (by
      rw [sum_subsets_two]
      norm_num [weights,
        show (∅ : Finset (Fin 2)) ≠ {0} by decide,
        show (∅ : Finset (Fin 2)) ≠ {1} by decide,
        show ({0} : Finset (Fin 2)) ≠ {1} by decide,
        show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide,
        show ({0, 1} : Finset (Fin 2)) ≠ {1} by decide])
    2 3 1 4 π₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hπ₀
    frequencies inclusion
    (by intro q j; unfold frequencies; split <;> norm_num)
    (by
      intro q t ht
      exact ⟨sub_nonneg.mpr (ht.2.trans (by norm_num)), sub_le_self _ ht.1⟩)
    (by intro q s hs t ht hst; exact sub_le_sub_left hst 1)
    (by norm_num [modelWeight, frequencies, inclusion, Fin.prod_univ_two])

private noncomputable def nullEvidence : ℝ :=
  modelEvidence 2 2 1 genotypes covariates outcomes priors ∅

private noncomputable def mixtureEvidence : ℝ :=
  alternativeEvidence 2 2 1 genotypes covariates outcomes weights priors

example : mixtureEvidence / nullEvidence =
    (1 / 3) * (modelEvidence 2 2 1 genotypes covariates outcomes priors {0} / nullEvidence) +
    (2 / 3) * (modelEvidence 2 2 1 genotypes covariates outcomes priors {1} / nullEvidence) := by
  have h := (concreteResult (1 / 3) (by norm_num)).2.2.2.1
  rw [Finset.sum_filter, sum_subsets_two] at h
  simpa [weights, nullEvidence, mixtureEvidence,
    show ({0} : Finset (Fin 2)) ≠ {1} by decide,
    show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide,
    show ({0, 1} : Finset (Fin 2)) ≠ {1} by decide] using h

example : alternativePosterior 2 2 1 genotypes covariates outcomes weights priors (1 / 3) =
    (2 / 3) * (mixtureEvidence / nullEvidence) /
      ((1 / 3) + (2 / 3) * (mixtureEvidence / nullEvidence)) := by
  have h := (concreteResult (1 / 3) (by norm_num)).2.2.2.2.1
  simpa only [nullEvidence, mixtureEvidence, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]
    using h

example : alternativePosterior 2 2 1 genotypes covariates outcomes weights priors 0 = 1 := by
  have h := concreteResult 0 (by norm_num)
  have hBF : 0 < mixtureEvidence / nullEvidence := div_pos h.2.1 h.1
  change 0 < alternativeEvidence 2 2 1 genotypes covariates outcomes weights priors /
    modelEvidence 2 2 1 genotypes covariates outcomes priors ∅ at hBF
  simpa [hBF.ne'] using h.2.2.2.2.1

example : alternativePosterior 2 2 1 genotypes covariates outcomes weights priors 1 = 0 := by
  simpa using (concreteResult 1 (by norm_num)).2.2.2.2.1

example : (variancePrior 2 3 1 4) (Set.Icc 1 4) = 1 :=
  (concreteResult (1 / 3) (by norm_num)).2.2.2.2.2.2.2.2.1

example : coefficientCovariance 2 ({0, 1} : Finset (Fin 2)) 2 =
    (2 : ℝ) • (1 : Matrix ({0, 1} : Finset (Fin 2)) ({0, 1} : Finset (Fin 2)) ℝ) :=
  ((concreteResult (1 / 3) (by norm_num)).2.2.2.2.2.2.2.2.2.1 {0, 1} 2
    (by norm_num)).1

example (eig : ℝ)
    (he : Matrix.mulVec (coefficientCovariance 2 ({0, 1} : Finset (Fin 2)) 2)
      (fun _ => 1) = eig • (fun _ => 1)) : eig = 2 ∧ eig ∈ Set.Icc (1 : ℝ) 4 := by
  apply ((concreteResult (1 / 3) (by norm_num)).2.2.2.2.2.2.2.2.2.1
    {0, 1} 2 (by norm_num)).2 eig (fun _ => 1) _ he
  intro h
  have h1 : (1 : ℝ) = 0 := congrFun h ⟨0, by decide⟩
  norm_num at h1

example (eig : ℝ) (v : ({0, 1} : Finset (Fin 2)) → ℝ) (hv : v ≠ 0)
    (he : Matrix.mulVec (marginalCoefficientCovariance 2 1 2 3 1 4 {0, 1}) v = eig • v) :
    eig ∈ Set.Icc (1 : ℝ) 4 :=
  (concreteResult (1 / 3) (by norm_num)).2.2.2.2.2.2.2.2.2.2.1 {0, 1} eig v hv he

example : expectedModelSize 2 (fun j => inclusion 2 (frequencies 2 j)) = 3 / 2 := by
  have h := (concreteResult (1 / 3) (by norm_num)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 2
  convert h using 1
  norm_num [inclusion, frequencies, Fin.sum_univ_two]

example : (∑ γ ∈ (Finset.univ : Finset (Finset (Fin 2))).filter
      (fun γ => ({1} : Finset (Fin 2)) ⊆ γ ∧ Disjoint ({0} : Finset (Fin 2)) γ),
      modelWeight 2 (fun j => inclusion 2 (frequencies 2 j)) γ) = 3 / 50 := by
  have h := (concreteResult (1 / 3) (by norm_num)).2.2.2.2.2.2.2.2.2.2.2.2.1
    2 {1} {0} (by decide)
  convert h using 1
  norm_num [inclusion, frequencies]

example : (∑ γ ∈ (Finset.univ : Finset (Finset (Fin 2))).filter (fun γ => (1 : Fin 2) ∈ γ),
      modelWeight 2 (fun j => inclusion 2 (frequencies 2 j)) γ) ≤
    ∑ γ ∈ (Finset.univ : Finset (Finset (Fin 2))).filter (fun γ => (0 : Fin 2) ∈ γ),
      modelWeight 2 (fun j => inclusion 2 (frequencies 2 j)) γ :=
  (concreteResult (1 / 3) (by norm_num)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    2 0 1 (by norm_num [frequencies])

example : (∀ γ, IsProbabilityMeasure (parameterPrior 2 1 2 3 1 4 γ)) ∧
    (∀ γ, 0 ≤ alternativeWeight 2 (fun j => inclusion 2 (frequencies 2 j)) γ) ∧
    (∑ γ, alternativeWeight 2 (fun j => inclusion 2 (frequencies 2 j)) γ) = 1 ∧
    (∑ γ, modelWeight 2 (fun j => inclusion 2 (frequencies 2 j)) γ) = 1 := by
  have h := concreteResult (1 / 3) (by norm_num)
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1 2⟩

example :
    let μ := parameterPrior 2 1 2 3 1 4
    let w := alternativeWeight 2 (fun j => inclusion 2 (frequencies 2 j))
    let BF := alternativeEvidence 2 2 1 genotypes covariates outcomes w μ /
      modelEvidence 2 2 1 genotypes covariates outcomes μ ∅
    alternativePosterior 2 2 1 genotypes covariates outcomes w μ (1 / 3) =
      (2 / 3) * BF / ((1 / 3) + (2 / 3) * BF) := by
  have h := (concreteResult (1 / 3) (by norm_num)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simpa only [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] using h

end DomainsTest.Biology.RareVariantGlobalBayesFactor
