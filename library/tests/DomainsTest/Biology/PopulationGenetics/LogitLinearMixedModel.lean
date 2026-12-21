/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.LogitLinearMixedModel

/-!
# Tests for the logit-linear mixed model

Concrete checks of every definition of
`Domains.Biology.PopulationGenetics.LogitLinearMixedModel`, with pairwise distinct parameters.

* Genotypes `G = [[2, 1], [0, 2]]` of two individuals at two SNPs with frequencies
  `f = (1/3, 1/9)`, for which `2 f_k (1 - f_k)` is `(2/3)²` and `(4/9)²`: standardized
  genotypes `2`, `7/4` and `4`, and relationship entries `A_01 = 5/2`, `A_00 = 113/32` and
  `A_11 = 17/2`.
* Five individuals in clusters `(0, 0, 2, 0, 2)` of three: sizes `3`, `0` and `2`, and, for the
  non-symmetric matrix `A_ij = 10 i + j + 1`, cluster entries `K_02 = 52/3`, `K_20 = 97/3` and
  `K_00 = 47/3`.
* Two clusters with dates `t = (-2, -5)`, intercept `α = 2` and selection coefficient `s = 3`:
  linear predictors `7` and `4` for the random effect `(11, 17)` and the frequency
  `(1 + e^{-4})⁻¹` of the second cluster, and for the random effect
  `(ln 3 + 4, 13 - ln 2)` the log-odds `ln 3` and `-ln 2`, frequencies `3/4` and `1/3`, and,
  with cluster sizes `n = (3, 4)`, the probability
  `(6 · (3/4)⁵ · 1/4) · (28 · (1/3)² · (2/3)⁶) = 7/72` of the counts `(5, 2)`, both for
  `countLaw` and for `countKernel`.
* The random effect law with `σ² = 7` and `K = diag(2, 5)`: coordinate variances `14` and `35`
  and coordinate mean `0`; the model's law with these parameters has first-coordinate variance
  `14`, and with `σ² = 0` (a Dirac random effect at `0`), dates `(-2, -5)` and the intercept and
  slope that give log-odds `ln 3` and `-ln 2`, it gives the event "counts `(5, 2)`" probability
  `7/72`.
* The non-diagonal covariance structure `K' = [[2, 3], [3, 5]]` with `σ² = 7`: covariance `21`
  of the two coordinates of the random effect law, and, under the model's law, the Gaussian law
  `N(0, 35)` of the second coordinate of the random effect.
* The variance share `varianceShare 3 5 7 = 45/52`.
-/

@[expose] public section

namespace DomainsTest.Biology.PopulationGenetics.LogitLinearMixedModel

open Domains.Biology.PopulationGenetics.LogitLinearMixedModel
open MeasureTheory ProbabilityTheory Matrix

private instance (n : Fin 2 → ℕ) (α s : ℝ) (t : Fin 2 → ℝ) :
    IsMarkovKernel (countKernel n α s t) :=
  ⟨fun x => by simp only [countKernel, Kernel.coe_mk, countLaw]; infer_instance⟩

private instance (σ2 : ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ) :
    IsProbabilityMeasure (randomEffectLaw σ2 K) := by
  unfold randomEffectLaw; infer_instance

/-- **Two genotype vectors.** Genotypes `(2, 1)` and `(0, 2)` of two individuals at two SNPs.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (4). -/
def G : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 2]

/-- **Two allele frequencies.** `f = (1/3, 1/9)`, where `2 f_k (1 - f_k)` is `4/9` and `16/81`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (4). -/
noncomputable def f : Fin 2 → ℝ := ![1 / 3, 1 / 9]

private theorem sqrt_f0 : √(2 * (1 / 3 : ℝ) * (1 - 1 / 3)) = 2 / 3 := by
  rw [show (2 * (1 / 3 : ℝ) * (1 - 1 / 3)) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem sqrt_f1 : √(2 * (1 / 9 : ℝ) * (1 - 1 / 9)) = 4 / 9 := by
  rw [show (2 * (1 / 9 : ℝ) * (1 - 1 / 9)) = (4 / 9) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

example : standardizedGenotype G f 0 0 = 2 := by
  simp only [standardizedGenotype, G, f, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    empty_val', sqrt_f0]
  norm_num

example : standardizedGenotype G f 0 1 = 7 / 4 := by
  simp only [standardizedGenotype, G, f, of_apply, cons_val', cons_val_one,
    cons_val_fin_one, empty_val', sqrt_f1]
  norm_num

example : standardizedGenotype G f 1 1 = 4 := by
  simp only [standardizedGenotype, G, f, of_apply, cons_val', cons_val_one,
    cons_val_fin_one, empty_val', sqrt_f1]
  norm_num

example : genotypeRelationship G f 0 1 = 5 / 2 := by
  simp [genotypeRelationship, G, f, Fin.sum_univ_two]
  norm_num

example : genotypeRelationship G f 0 0 = 113 / 32 := by
  simp [genotypeRelationship, G, f, Fin.sum_univ_two]
  norm_num

example : genotypeRelationship G f 1 1 = 17 / 2 := by
  simp [genotypeRelationship, G, f, Fin.sum_univ_two]
  norm_num

/-- **Cluster assignment.** Five individuals in clusters `0, 0, 2, 0, 2`; cluster `1` is empty.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (3). -/
def c : Fin 5 → Fin 3 := ![0, 0, 2, 0, 2]

example : clusterSize c 0 = 3 := by decide
example : clusterSize c 1 = 0 := by decide
example : clusterSize c 2 = 2 := by decide

/-- **A non-symmetric relationship matrix.** `A_ij = 10 i + j + 1` on five individuals.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (3). -/
def A : Matrix (Fin 5) (Fin 5) ℝ := fun i j => 10 * (i : ℕ) + (j : ℕ) + 1

private theorem filter_c0 : (Finset.univ.filter fun i => c i = 0) = {0, 1, 3} := by decide

private theorem filter_c2 : (Finset.univ.filter fun i => c i = 2) = {2, 4} := by decide

example : clusterRelationship c A 0 2 = 52 / 3 := by
  simp only [clusterRelationship, clusterSize, filter_c0, filter_c2]
  simp [A]
  norm_num

example : clusterRelationship c A 2 0 = 97 / 3 := by
  simp only [clusterRelationship, clusterSize, filter_c0, filter_c2]
  simp [A]
  norm_num

example : clusterRelationship c A 0 0 = 47 / 3 := by
  simp only [clusterRelationship, clusterSize, filter_c0]
  simp [A]
  norm_num

/-- **Sampling dates.** `t = (-2, -5)` for two clusters.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1). -/
def t : Fin 2 → ℝ := ![-2, -5]

/-- **A random effect.** `g = (11, 17)`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1). -/
noncomputable def g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![11, 17]

example : linearPredictor 2 3 t g 0 = 7 := by
  simp [linearPredictor, t, g]
  norm_num

example : linearPredictor 2 3 t g 1 = 4 := by
  simp [linearPredictor, t, g]
  norm_num

example : frequency 2 3 t g 1 = (1 + Real.exp (-4))⁻¹ := by
  simp [frequency, linearPredictor, t, g, Real.sigmoid_def]
  norm_num

/-- **Cluster sizes.** `n = (3, 4)` diploid individuals.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, "Fitting the generalized linear
mixed model (GLMM)". -/
def n : Fin 2 → ℕ := ![3, 4]

/-- **Allele counts.** `y = (5, 2)`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, "Fitting the generalized linear mixed
model (GLMM)". -/
def y : Fin 2 → ℕ := ![5, 2]

/-- **A random effect with logarithmic log-odds.** `g = (ln 3 + 4, 13 - ln 2)`, which with
`α = 2`, `s = 3` and `t = (-2, -5)` gives the log-odds `ln 3` and `-ln 2`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1). -/
noncomputable def gL : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.log 3 + 4, 13 - Real.log 2]

private theorem coe_sigmoid (x : ℝ) : (unitInterval.sigmoid x : ℝ) = Real.sigmoid x := rfl

private theorem sigmoid_log_three : Real.sigmoid (Real.log 3) = 3 / 4 := by
  rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

private theorem sigmoid_neg_log_two : Real.sigmoid (-Real.log 2) = 1 / 3 := by
  rw [Real.sigmoid_def, neg_neg, Real.exp_log (by norm_num)]
  norm_num

example : frequency 2 3 t gL 0 = 3 / 4 := by
  have h0 : linearPredictor 2 3 t gL 0 = Real.log 3 := by
    simp [linearPredictor, t, gL]
    ring
  rw [frequency, h0, sigmoid_log_three]

example : (countLaw n 2 3 t gL).real {y} = 7 / 72 := by
  have h0 : linearPredictor 2 3 t gL 0 = Real.log 3 := by
    simp [linearPredictor, t, gL]
    ring
  have h1 : linearPredictor 2 3 t gL 1 = -Real.log 2 := by
    simp [linearPredictor, t, gL]
    ring
  rw [Measure.real, countLaw, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod,
    Fin.prod_univ_two]
  simp only [← Measure.real_def, binomial_real_singleton, coe_sigmoid, h0, h1, sigmoid_log_three,
    sigmoid_neg_log_two]
  simp [n, y, Nat.choose]
  norm_num

example : (countKernel n 2 3 t gL).real {y} = 7 / 72 := by
  have h0 : linearPredictor 2 3 t gL 0 = Real.log 3 := by
    simp [linearPredictor, t, gL]
    ring
  have h1 : linearPredictor 2 3 t gL 1 = -Real.log 2 := by
    simp [linearPredictor, t, gL]
    ring
  simp only [countKernel, Kernel.coe_mk]
  rw [Measure.real, countLaw, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod,
    Fin.prod_univ_two]
  simp only [← Measure.real_def, binomial_real_singleton, coe_sigmoid, h0, h1, sigmoid_log_three,
    sigmoid_neg_log_two]
  simp [n, y, Nat.choose]
  norm_num

/-- **A diagonal covariance structure.** `K = diag(2, 5)`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1). -/
noncomputable def K : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 5]

private theorem posSemidef_smul_K : ((7 : ℝ) • K).PosSemidef := by
  refine PosSemidef.smul ?_ (by norm_num)
  rw [K, posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

example : Var[fun x => x 0; randomEffectLaw 7 K] = 14 := by
  rw [randomEffectLaw, variance_eval_multivariateGaussian posSemidef_smul_K]
  norm_num [K]

example : Var[fun x => x 1; randomEffectLaw 7 K] = 35 := by
  rw [randomEffectLaw, variance_eval_multivariateGaussian posSemidef_smul_K]
  norm_num [K]

example : ∫ x, x 0 ∂randomEffectLaw 7 K = 0 := by
  rw [randomEffectLaw]
  have h := integral_map (μ := multivariateGaussian 0 ((7 : ℝ) • K))
    (φ := fun x : EuclideanSpace ℝ (Fin 2) => x 0) (f := fun y : ℝ => y) (by fun_prop)
    (by fun_prop)
  rw [(measurePreserving_eval_multivariateGaussian posSemidef_smul_K).map_eq,
    integral_id_gaussianReal] at h
  simpa using h.symm

example : Var[fun z => z.1 0; mixedModelLaw n t K 2 3 7] = 14 := by
  rw [show (fun z : EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℕ) => z.1 0) =
      (fun x : EuclideanSpace ℝ (Fin 2) => x 0) ∘ Prod.fst from rfl,
    ← variance_map (by fun_prop) measurable_fst.aemeasurable, ← Measure.fst, mixedModelLaw,
    Measure.fst_compProd, randomEffectLaw, variance_eval_multivariateGaussian posSemidef_smul_K]
  norm_num [K]

private theorem randomEffectLaw_zero : randomEffectLaw 0 K = Measure.dirac 0 := by
  rw [randomEffectLaw, zero_smul]
  simp [multivariateGaussian]

example : (mixedModelLaw n t K (Real.log 3 + 2 * Real.log 6 / 3) (Real.log 6 / 3) 0).real
    (Set.univ ×ˢ {y}) = 7 / 72 := by
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h0 : linearPredictor (Real.log 3 + 2 * Real.log 6 / 3) (Real.log 6 / 3) t 0 0 =
      Real.log 3 := by
    simp [linearPredictor, t]
    ring
  have h1 : linearPredictor (Real.log 3 + 2 * Real.log 6 / 3) (Real.log 6 / 3) t 0 1 =
      -Real.log 2 := by
    simp [linearPredictor, t, h6]
    ring
  rw [Measure.real, mixedModelLaw, randomEffectLaw_zero,
    Measure.compProd_apply_prod MeasurableSet.univ (measurableSet_singleton _),
    Measure.restrict_univ, lintegral_dirac]
  simp only [countKernel, Kernel.coe_mk]
  rw [countLaw, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_two]
  simp only [← Measure.real_def, binomial_real_singleton, coe_sigmoid, h0, h1, sigmoid_log_three,
    sigmoid_neg_log_two]
  simp [n, y, Nat.choose]
  norm_num

/-- **A non-diagonal covariance structure.** `K' = [[2, 3], [3, 5]]`, which is `Bᵀ B` for
`B = [[1, 1], [1, 2]]`.

Source: A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional
selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1). -/
noncomputable def K' : Matrix (Fin 2) (Fin 2) ℝ := !![2, 3; 3, 5]

private theorem posSemidef_smul_K' : ((7 : ℝ) • K').PosSemidef := by
  have h : K' = (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ)ᴴ * !![1, 1; 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K', Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [h]
  exact (posSemidef_conjTranspose_mul_self _).smul (by norm_num)

example : cov[fun x => x 0, fun x => x 1; randomEffectLaw 7 K'] = 21 := by
  rw [randomEffectLaw, covariance_eval_multivariateGaussian posSemidef_smul_K']
  norm_num [K']

example : (mixedModelLaw n t K' 2 3 7).map (fun z => z.1 1) = gaussianReal 0 35 := by
  rw [show (fun z : EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℕ) => z.1 1) =
      (fun x : EuclideanSpace ℝ (Fin 2) => x 1) ∘ Prod.fst from rfl,
    ← Measure.map_map (by fun_prop) measurable_fst, ← Measure.fst, mixedModelLaw,
    Measure.fst_compProd, randomEffectLaw,
    (measurePreserving_eval_multivariateGaussian posSemidef_smul_K').map_eq]
  congr 1
  norm_num [K']

example : varianceShare 3 5 7 = 45 / 52 := by
  norm_num [varianceShare]

end DomainsTest.Biology.PopulationGenetics.LogitLinearMixedModel
