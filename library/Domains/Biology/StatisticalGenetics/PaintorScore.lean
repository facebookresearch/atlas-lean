/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.PaintorDefs
public import MathlibExt.Probability.Statistics.GLM.Canonical

/-!
# Logistic regression in the PAINTOR M-step

The rows of the design are the SNPs pooled across loci, with a column of ones for the
intercept. The responses are the inclusion probabilities from the preceding E-step.
-/

namespace WantedExt.Biology.PaintorWanted

open MeasureTheory Finset MathlibExt.Probability.Statistics.GLM

private lemma weighted_log_prior {m K : ℕ} (a : Fin m → Fin K → Bool)
    (γ : Option (Fin K) → ℝ) (cap : ℕ) (w : (Fin m → Bool) → ℝ)
    (hw : ∑ C ∈ configurations m cap, w C = 1) :
    (∑ C ∈ configurations m cap, w C * Real.log (configurationPrior a γ C)) =
      ∑ i, let p := ∑ C ∈ configurations m cap with C i, w C
           p * Real.log (inclusionPrior a γ i) + (1 - p) * Real.log (1 - inclusionPrior a γ i) := by
  classical
  have hlog (C : Fin m → Bool) : Real.log (configurationPrior a γ C) =
      ∑ i, Real.log (if C i then inclusionPrior a γ i else 1 - inclusionPrior a γ i) := by
    apply Real.log_prod
    intro i _
    split
    · exact (Real.sigmoid_pos _).ne'
    · exact (sub_pos.mpr (Real.sigmoid_lt_one _)).ne'
  simp_rw [hlog, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let s := configurations m cap
  have comp : 1 - (∑ C ∈ s with C i, w C) = ∑ C ∈ s with ¬C i, w C := by
    rw [sub_eq_iff_eq_add, add_comm, sum_filter_add_sum_filter_not]
    exact hw.symm
  rw [comp, sum_mul, sum_mul, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun C _ => ?_
  cases C i <;> simp

/-- For independent loci with positive semidefinite LD matrices of unit diagonal and
positive continuous conditional Gaussian densities, the PAINTOR M-step is concave
logistic regression. The prior is the independent Bernoulli product, and the E-step
uses the same fixed configuration cap as `paintor_model_properties`.
For frozen inclusion posteriors `y`, the score at `γ` is `Xᵀ (y - p γ)`, where `p γ`
contains the inclusion priors. `none` indexes the intercept. An exact EM step maximizes
this logistic objective; no existence of a finite maximizer is assumed. Setting all
annotation effects to zero gives a constant inclusion prior and the same capped likelihood
as removing all annotations.

The regression identity uses `sigmoid_logLik_term` and the derivative uses
`hasFDerivAt_logisticLogLik`. The model, posterior normalization, and fitted likelihood
ratio are given by `paintor_model_properties`.

Source: G. Kichaev, W.-Y. Yang, S. Lindstrom, F. Hormozdiari, E. Eskin, A. L. Price,
P. Kraft, B. Pasaniuc, "Integrating functional data to prioritize causal variants in
statistical fine-mapping studies", PLoS Genetics 10 (2014), e1004722,
<https://doi.org/10.1371/journal.pgen.1004722> (PMC4214605), Methods "PAINTOR probabilistic
model" (Equations 1–5), "Model fitting" and "Measuring enrichment significance"
(not read; unverified) -/
public theorem emObjective_eq_logisticLogLik {J K : ℕ} {m : Fin J → ℕ}
    (Sigma : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℝ) (effects : ∀ j, Fin (m j) → ℝ)
    (a : ∀ j, Fin (m j) → Fin K → Bool) (Z : ∀ j, EuclideanSpace ℝ (Fin (m j)))
    (f : ∀ j, (Fin (m j) → Bool) → EuclideanSpace ℝ (Fin (m j)) → ℝ)
    (cap : ℕ) (γold : Option (Fin K) → ℝ)
    (hLD : ∀ j, (Sigma j).PosSemidef) (hDiagonal : ∀ j i, Sigma j i i = 1)
    (hDensity : ∀ j C, conditionalLaw (Sigma j) (effects j) C =
      volume.withDensity (fun z => ENNReal.ofReal (f j C z)))
    (hContinuous : ∀ j C, Continuous (f j C)) (hPositive : ∀ j C z, 0 < f j C z) :
    let X : Matrix (Σ j, Fin (m j)) (Option (Fin K)) ℝ := fun row k =>
      match k with
      | none => 1
      | some l => if a row.1 row.2 l then 1 else 0
    let y := fun row : Σ j, Fin (m j) =>
      inclusionPosterior (a row.1) (f row.1) (Z row.1) cap γold row.2
    let p := fun γ (row : Σ j, Fin (m j)) => inclusionPrior (a row.1) γ row.2
    emObjective a f Z cap γold = logisticLogLik X 0 y ∧
    ConcaveOn ℝ Set.univ (emObjective a f Z cap γold) ∧
    (∀ γ, EMStep a f Z cap γold γ ↔ IsMaxOn (logisticLogLik X 0 y) Set.univ γ) ∧
    (∀ γ, HasFDerivAt (emObjective a f Z cap γold) (Real.dotL (X.transpose.mulVec (y - p γ))) γ) ∧
    ∀ γ, (∀ k, γ (some k) = 0) →
      (∀ j i, inclusionPrior (a j) γ i = Real.sigmoid (γ none)) ∧
        likelihood a f Z cap γ = likelihood (fun _ _ _ => false) f Z cap γ := by
  intro X y p
  have model := paintor_model_properties J K m Sigma effects a Z f cap γold
    hLD hDiagonal hDensity hContinuous hPositive
  have pred (γ) : Real.sigmoid ∘ glmPredictor X 0 γ = p γ := by
    funext row
    simp [X, p, glmPredictor, Matrix.mulVec, dotProduct, Fintype.sum_option,
      inclusionPrior, mul_comm]
  have eq : emObjective a f Z cap γold = logisticLogLik X 0 y := by
    funext γ
    rw [emObjective, logisticLogLik_eq_sum, Fintype.sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    have hw := ((model.2.1 γold).2 j).2.1
    rw [weighted_log_prior (a j) γ cap _ hw]
    refine sum_congr rfl fun i _ => ?_
    rw [← sigmoid_logLik_term]
    have he := congrFun (pred γ) ⟨j, i⟩
    simp only [Function.comp_apply] at he
    rw [he]
    rfl
  refine ⟨eq, model.2.2.1, ?_, ?_, ?_⟩
  · intro γ
    rw [EMStep, eq]
  · intro γ
    rw [eq, ← pred γ]
    exact hasFDerivAt_logisticLogLik X 0 y γ
  · intro γ hγ
    simp [likelihood, evidence, configurationPrior, inclusionPrior, hγ]

end WantedExt.Biology.PaintorWanted
