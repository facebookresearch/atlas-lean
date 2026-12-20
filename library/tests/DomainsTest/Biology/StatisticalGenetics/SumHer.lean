/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.SumHer
import Mathlib.Tactic.FinCases

/-!
# Tests for SumHer: expected association statistics on a concrete instance

A two-SNP, two-annotation instance with a two-individual study, a four-individual
reference panel, and an eight-point probability space carrying mean-zero effects and noise
with diagonal second moments. The tests apply
`WantedExt.Biology.SumHerWanted.expected_association_statistics` to this instance and
check each conjunct at concrete values, alongside direct evaluations of the three
definitions it uses.
-/

namespace DomainsTest.Biology.StatisticalGenetics.SumHer

open MeasureTheory
open MathlibExt.Biology.StatisticalGenetics
open WantedExt.Biology.SumHerWanted
open scoped ENNReal

/-- The eight-point uniform probability space: each point has mass `1 / 8`. -/
noncomputable def mu : Measure (Fin 2 × Fin 4) := (8⁻¹ : ℝ≥0∞) • Measure.count

instance : IsProbabilityMeasure mu := by
  refine ⟨?_⟩
  unfold mu
  rw [smul_apply, ← Finset.coe_univ, Measure.count_apply_finset]
  simp [smul_eq_mul, ENNReal.inv_mul_cancel]

/-- Integrals against `mu` are averages over the eight points. -/
private theorem integral_avg (f : Fin 2 × Fin 4 → ℝ) :
    ∫ ω, f ω ∂mu = (∑ ω, f ω) / 8 := by
  unfold mu
  rw [integral_smul_measure, integral_count]
  simp [smul_eq_mul]
  ring

/-- Mean-zero SNP effects: SNP `j` takes values `±4 / 3` on the points `(j, 0)` and
`(j, 1)`, and `0` elsewhere. -/
noncomputable def beta : Fin 2 → Fin 2 × Fin 4 → ℝ := fun j p =>
  if p.1 = j then (if p.2 = 0 then 4 / 3 else if p.2 = 1 then -4 / 3 else 0) else 0

/-- Mean-zero noise: individual `i` takes values `±2 / 3` on the points `(i, 2)` and
`(i, 3)`, and `0` elsewhere. -/
noncomputable def eps : Fin 2 → Fin 2 × Fin 4 → ℝ := fun i p =>
  if p.1 = i then (if p.2 = 2 then 2 / 3 else if p.2 = 3 then -2 / 3 else 0) else 0

/-- Per-SNP effect variance `4 / 9` of the test instance. -/
noncomputable def sigma2 : Fin 2 → ℝ := fun _ => 4 / 9

/-- Noise variance `1 / 9` of the test instance. -/
noncomputable def sigmaE2 : ℝ := 1 / 9

private theorem memLp_beta (k : Fin 2) : MemLp (beta k) 2 mu := by
  refine MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_finite _)) (4 / 3) ?_
  apply Filter.Eventually.of_forall
  intro x
  unfold beta
  split_ifs <;> norm_num

private theorem memLp_eps (i : Fin 2) : MemLp (eps i) 2 mu := by
  refine MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_finite _)) (2 / 3) ?_
  apply Filter.Eventually.of_forall
  intro x
  unfold eps
  split_ifs <;> norm_num

private theorem integral_beta_mul (k l : Fin 2) :
    ∫ ω, beta k ω * beta l ω ∂mu = if k = l then sigma2 k else 0 := by
  fin_cases k <;> fin_cases l <;> rw [integral_avg] <;>
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, beta, sigma2] <;>
    simp <;> norm_num

private theorem integral_eps_mul (i i' : Fin 2) :
    ∫ ω, eps i ω * eps i' ω ∂mu = if i = i' then sigmaE2 else 0 := by
  fin_cases i <;> fin_cases i' <;> rw [integral_avg] <;>
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, eps, sigmaE2] <;>
    simp <;> norm_num

private theorem integral_beta_mul_eps (k : Fin 2) (i : Fin 2) :
    ∫ ω, beta k ω * eps i ω ∂mu = 0 := by
  fin_cases k <;> fin_cases i <;> rw [integral_avg] <;>
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, beta, eps] <;>
    simp

/-- The stratified LD-score model of the test instance. -/
noncomputable def D : StratifiedLDScore.Model mu 2 2 where
  sigma2 := sigma2
  sigmaE2 := sigmaE2
  beta := beta
  eps := eps
  memLp_beta := memLp_beta
  memLp_eps := memLp_eps
  integral_beta_mul := integral_beta_mul
  integral_eps_mul := integral_eps_mul
  integral_beta_mul_eps := integral_beta_mul_eps

/-- Standardized study genotype matrix. -/
def X : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]

/-- Standardized reference-panel genotype matrix, with perfectly correlated columns
(nonzero off-diagonal LD). -/
def C : Matrix (Fin 4) (Fin 2) ℝ := !![1, 1; 1, 1; -1, -1; -1, -1]

private theorem hX : LDScore.IsStandardized X := by
  intro k
  fin_cases k <;> constructor <;> simp only [X, Fin.sum_univ_two] <;> simp <;> norm_num

private theorem hC : LDScore.IsStandardized C := by
  intro k
  fin_cases k <;> constructor <;> simp only [C, Fin.sum_univ_four] <;> simp <;> norm_num

/-- SNP neighborhoods: every SNP for SNP `0`, only itself for SNP `1`. -/
def W : Fin 2 → Finset (Fin 2) := fun j => if j = 0 then Finset.univ else {1}

/-- Annotation matrix of the test instance. -/
def a : Fin 2 → Fin 2 → ℝ := !![1, 2; 3, 1]

/-- Annotation parameters, with per-SNP variance `4 / 9` at both SNPs. -/
noncomputable def tau : Fin 2 → ℝ := ![4 / 45, 8 / 45]

/-- A supplied regression fit. -/
def tauhat : Fin 2 → ℝ := ![1, 2]

/-- Reference-error bounds of the test instance. -/
noncomputable def refErr : Fin 2 → ℝ := ![0, 0]

/-- Tail-error bounds of the test instance. -/
noncomputable def tailErr : Fin 2 → ℝ := ![0, 4 / 9]

/-- Study LD squares are all `1` on the test instance. -/
private theorem ldCorrX_sq (j l : Fin 2) : LDScore.ldCorr X j l ^ 2 = 1 := by
  fin_cases j <;> fin_cases l <;>
    simp only [LDScore.ldCorr, X, Fin.sum_univ_two] <;> simp

/-- Reference LD squares are all `1` on the test instance. -/
private theorem ldCorrC_sq (j l : Fin 2) : LDScore.ldCorr C j l ^ 2 = 1 := by
  fin_cases j <;> fin_cases l <;>
    simp only [LDScore.ldCorr, C, Fin.sum_univ_four] <;> simp <;> norm_num

/-- Per-SNP variances agree with the annotation predictor at both SNPs. -/
private theorem perSnp_val (j : Fin 2) : perSnpHeritability a tau j = 4 / 9 := by
  fin_cases j <;>
    simp only [perSnpHeritability, a, tau, Fin.sum_univ_two] <;> simp <;> norm_num

private theorem hvariance (j : Fin 2) : D.sigma2 j = perSnpHeritability a tau j := by
  simp only [D, sigma2, perSnp_val]

private theorem hbeta (j : Fin 2) : ∫ ω, D.beta j ω ∂mu = 0 := by
  fin_cases j <;> simp only [D] <;> rw [integral_avg] <;>
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, beta] <;>
    simp <;> norm_num

private theorem hnoise (i : Fin 2) : ∫ ω, D.eps i ω ∂mu = 0 := by
  fin_cases i <;> simp only [D] <;> rw [integral_avg] <;>
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, eps] <;>
    simp <;> norm_num

private theorem hresidual : D.sigmaE2 = 1 - ∑ j, D.sigma2 j := by
  simp only [D, sigmaE2, sigma2, Fin.sum_univ_two]
  norm_num

private theorem hbaseline : |D.sigmaE2 - 1| ≤ 8 / 9 := by
  simp only [D, sigmaE2]
  norm_num

private theorem hreference (j : Fin 2) : ∑ l ∈ W j,
    |LDScore.ldCorr X j l ^ 2 - LDScore.ldCorr C j l ^ 2| * D.sigma2 l ≤
    refErr j := by
  fin_cases j
  · simp only [W, ldCorrX_sq, ldCorrC_sq, D, sigma2, refErr]
    simp
  · simp only [W, ldCorrX_sq, ldCorrC_sq, D, sigma2, refErr]
    simp

private theorem htail : ∀ j : Fin 2, ∑ l ∈ Finset.univ \ W j,
    LDScore.ldCorr X j l ^ 2 * D.sigma2 l ≤ tailErr j := by
  rw [Fin.forall_fin_two]
  constructor
  · simp only [W, ldCorrX_sq, D, sigma2, tailErr]
    simp
  · have hsub : (Finset.univ \ W 1 : Finset (Fin 2)) = {0} := by
      simp only [W]
      decide
    rw [hsub]
    simp only [Finset.sum_singleton, ldCorrX_sq, D, sigma2, tailErr]
    simp

/-- The main theorem applied to the test instance. -/
private theorem instance_conjunction :
    (∀ j, ∫ ω, D.beta j ω ^ 2 ∂mu = perSnpHeritability a tau j) ∧
    (∀ j, ∫ ω, D.chiSq X j ω ∂mu = D.sigmaE2 + ((2 : ℕ) : ℝ) *
      ∑ l, LDScore.ldCorr X j l ^ 2 * perSnpHeritability a tau l) ∧
    (∀ j, |(∫ ω, D.chiSq X j ω ∂mu) - associationPredictor 2 C W a tau j| ≤
      8 / 9 + ((2 : ℕ) : ℝ) * (refErr j + tailErr j)) ∧
    (∀ (t : Fin 2 → ℝ) (j : Fin 2), associationPredictor 2 C W a t j =
      1 + ((2 : ℕ) : ℝ) * ∑ k, t k * StratifiedLDScore.annotLDScore C
        (fun l k => if l ∈ W j then a l k else 0) j k) ∧
    totalHeritability a tauhat = ∑ k, tauhat k * ∑ j, a j k :=
  expected_association_statistics mu (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    D X hX C hC W a tau tauhat hvariance hbeta hnoise hresidual (8 / 9) refErr tailErr
    hbaseline hreference htail

example : ∫ ω, D.beta 0 ω ^ 2 ∂mu = 4 / 9 := by
  simpa [perSnp_val] using instance_conjunction.1 0

example : ∫ ω, D.chiSq X 0 ω ∂mu = 17 / 9 := by
  have h := instance_conjunction.2.1 0
  simp only [D, sigmaE2, perSnp_val, ldCorrX_sq, Fin.sum_univ_two] at h
  simp at h
  norm_num at h ⊢
  exact h

example : |(∫ ω, D.chiSq X 0 ω ∂mu) - associationPredictor 2 C W a tau 0| ≤ 8 / 9 := by
  have h := instance_conjunction.2.2.1 0
  simp only [refErr, tailErr] at h
  simp at h
  norm_num at h ⊢
  exact h

-- At SNP `0` the expectation-to-predictor gap is nonzero, so the third-conjunct
-- bound above is checked against a nontrivial error.
example : |(∫ ω, D.chiSq X 0 ω ∂mu) - associationPredictor 2 C W a tau 0| = 8 / 9 := by
  have hE : ∫ ω, D.chiSq X 0 ω ∂mu = 17 / 9 := by
    have h := instance_conjunction.2.1 0
    simp only [D, sigmaE2, perSnp_val, ldCorrX_sq, Fin.sum_univ_two] at h
    simp at h
    norm_num at h ⊢
    exact h
  have hP : associationPredictor 2 C W a tau 0 = 25 / 9 := by
    have h := instance_conjunction.2.2.2.1 tau 0
    rw [h]
    simp only [StratifiedLDScore.annotLDScore, W, Fin.sum_univ_two]
    simp [ldCorrC_sq, a, tau]
    norm_num
  rw [hE, hP]
  norm_num

example : |(∫ ω, D.chiSq X 1 ω ∂mu) - associationPredictor 2 C W a tau 1| ≤ 16 / 9 := by
  have h := instance_conjunction.2.2.1 1
  simp only [refErr, tailErr] at h
  simp at h
  norm_num at h ⊢
  exact h

example : associationPredictor 2 C W a tau 0 = 25 / 9 := by
  have h := instance_conjunction.2.2.2.1 tau 0
  rw [h]
  simp only [StratifiedLDScore.annotLDScore, W, Fin.sum_univ_two]
  simp [ldCorrC_sq, a, tau]
  norm_num

-- At SNP `1` masking drops the nonzero `l = 0` term (reference LD square `1`);
-- the value matches the direct evaluation below.
example : associationPredictor 2 C W a tau 1 = 17 / 9 := by
  have h := instance_conjunction.2.2.2.1 tau 1
  rw [h]
  simp only [StratifiedLDScore.annotLDScore, W, Fin.sum_univ_two]
  simp [ldCorrC_sq, a, tau]
  norm_num

example : totalHeritability a tauhat = 10 := by
  have h := instance_conjunction.2.2.2.2
  rw [h]
  simp only [tauhat, a, Fin.sum_univ_two]
  simp
  norm_num

example : perSnpHeritability a tau 1 = 4 / 9 := perSnp_val 1

example : associationPredictor 2 C W a tau 1 = 17 / 9 := by
  simp only [associationPredictor, W]
  simp [perSnp_val, ldCorrC_sq]
  norm_num

example : totalHeritability a tauhat = ∑ j, perSnpHeritability a tauhat j := rfl

end DomainsTest.Biology.StatisticalGenetics.SumHer
