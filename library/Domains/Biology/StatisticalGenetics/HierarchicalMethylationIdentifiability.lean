/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Identifiability of a hierarchical methylation mixture

The integrated model has independent Gaussian observations whose phenotype effects are
multiplied by cell proportions. Identifiability is stated on the parameter space with fixed,
labelled anchor sites and nondegenerate observed Gaussian densities.

This module declares the parameter structure `Parameters`, the integrated mean
`observedMean` and variance `observedVariance`, the product-of-Gaussians `likelihood`, the
mean and variance design matrices `meanDesign` and `varianceDesign`, and proves
`identifiable`: equal likelihoods for every observation array determine all compositions,
baselines, phenotype effects and variances. The proof identifies each coordinate Gaussian
from single-entry variations of the observations, recovers compositions at the anchor
sites, and recovers the remaining parameters by full-column-rank injectivity of the two
designs.

Source: X. Luo, C. Yang and Y. Wei, "Detection of cell-type-specific risk-CpG sites in
epigenome-wide association studies", Nature Communications 10 (2019), 3113, Methods,
Eqs. (3)–(4), model likelihood, Theorem 1 and its proof,
https://doi.org/10.1038/s41467-019-10864-z.
-/

@[expose] public section

open scoped BigOperators NNReal

namespace WantedExt.Biology.HierarchicalMethylationIdentifiabilityWanted

/-- The five parameter families, for `n` samples, `m` CpG sites, `K` cell types and `q`
phenotypes. Variance parameters are variances, rather than signed standard deviations. -/
public structure Parameters (n m K q : ℕ) where
  /-- Cell proportions, with cell types as rows and samples as columns. -/
  composition : Matrix (Fin K) (Fin n) ℝ
  /-- Baseline methylation by site and cell type. -/
  baseline : Fin m → Fin K → ℝ
  /-- Cell-type-specific phenotype effects. -/
  effect : Fin m → Fin K → Fin q → ℝ
  /-- Cell-type-specific methylation variances. -/
  cellVariance : Fin m → Fin K → ℝ≥0
  /-- Observation-noise variances. -/
  noiseVariance : Fin m → ℝ≥0

/-- Mean after integrating out the cell-type-specific methylation levels, for fixed
sample-by-phenotype covariates `x`. -/
public noncomputable def observedMean {n m K q : ℕ} (θ : Parameters n m K q)
    (x : Fin n → Fin q → ℝ) (i : Fin n) (j : Fin m) : ℝ :=
  (∑ k, θ.composition k i * θ.baseline j k) +
    ∑ ℓ, x i ℓ * ∑ k, θ.composition k i * θ.effect j k ℓ

/-- Variance of the independent weighted cell-type levels plus observation noise. -/
public noncomputable def observedVariance {n m K q : ℕ} (θ : Parameters n m K q)
    (i : Fin n) (j : Fin m) : ℝ≥0 :=
  θ.noiseVariance j +
    ∑ k, θ.cellVariance j k * ⟨θ.composition k i ^ 2, sq_nonneg _⟩

/-- Product of the marginal normal densities over every sample and CpG site. -/
public noncomputable def likelihood {n m K q : ℕ} (θ : Parameters n m K q)
    (x : Fin n → Fin q → ℝ) (O : Fin m → Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j, ProbabilityTheory.gaussianPDFReal
    (observedMean θ x i j) (observedVariance θ i j) (O j i)

/-- Concatenated baseline and phenotype-weighted composition blocks: `none` indexes the
baseline block and `some ℓ` the phenotype block `ℓ`. Rows are samples. -/
public def meanDesign {n K q : ℕ} (P : Matrix (Fin K) (Fin n) ℝ)
    (x : Fin n → Fin q → ℝ) : Matrix (Fin n) (Option (Fin q) × Fin K) ℝ :=
  fun i c => match c.1 with
    | none => P c.2 i
    | some ℓ => x i ℓ * P c.2 i

/-- Squared-composition design, with the noise column of ones indexed by `none`. -/
public def varianceDesign {n K : ℕ} (P : Matrix (Fin K) (Fin n) ℝ) :
    Matrix (Fin n) (Option (Fin K)) ℝ :=
  fun i c => match c with
    | none => 1
    | some k => P k i ^ 2

/-- Full column rank makes `Matrix.mulVec` injective. -/
private theorem mulVec_injective_of_rank_eq_card {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (h : A.rank = Fintype.card n) : Function.Injective A.mulVec := by
  have hfr := A.mulVecLin.finrank_range_add_finrank_ker
  have hdom : Module.finrank ℝ (n → ℝ) = Fintype.card n := Module.finrank_pi ℝ
  have hfin : Module.finrank ℝ (LinearMap.range A.mulVecLin) = Fintype.card n :=
    (Matrix.finrank_range_mulVecLin A).trans h
  have h0 : Module.finrank ℝ A.mulVecLin.ker = 0 := by omega
  have hker : A.mulVecLin.ker = ⊥ := Submodule.finrank_eq_zero.mp h0
  have hinj : Function.Injective A.mulVecLin := LinearMap.ker_eq_bot.mp hker
  intro x y hxy
  exact hinj (by simpa only [Matrix.mulVecLin_apply] using hxy)

/-- Two Gaussian densities agreeing up to cross-multiplication have equal parameters. -/
private theorem gaussian_eq_of_cross_mul {μ μ' : ℝ} {v v' : ℝ≥0} (hv : 0 < v)
    (hv' : 0 < v')
    (h : ∀ t s : ℝ, ProbabilityTheory.gaussianPDFReal μ v t
        * ProbabilityTheory.gaussianPDFReal μ' v' s
      = ProbabilityTheory.gaussianPDFReal μ v s * ProbabilityTheory.gaussianPDFReal μ' v' t) :
    μ = μ' ∧ v = v' := by
  have huv : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
  have huv' : (0 : ℝ) < (v' : ℝ) := NNReal.coe_pos.mpr hv'
  have hu0 : (v : ℝ) ≠ 0 := ne_of_gt huv
  have hu0' : (v' : ℝ) ≠ 0 := ne_of_gt huv'
  have hC : (√(2 * Real.pi * (v : ℝ)))⁻¹ ≠ 0 := by positivity
  have hC' : (√(2 * Real.pi * (v' : ℝ)))⁻¹ ≠ 0 := by positivity
  have hexp : ∀ t s : ℝ, Real.exp (-(t - μ) ^ 2 / (2 * (v : ℝ)))
      * Real.exp (-(s - μ') ^ 2 / (2 * (v' : ℝ)))
      = Real.exp (-(s - μ) ^ 2 / (2 * (v : ℝ)))
        * Real.exp (-(t - μ') ^ 2 / (2 * (v' : ℝ))) := by
    intro t s
    have hts := h t s
    simp only [ProbabilityTheory.gaussianPDFReal] at hts
    have hmul : Real.exp (-(t - μ) ^ 2 / (2 * (v : ℝ)))
        * Real.exp (-(s - μ') ^ 2 / (2 * (v' : ℝ)))
        * ((√(2 * Real.pi * (v : ℝ)))⁻¹ * (√(2 * Real.pi * (v' : ℝ)))⁻¹)
        = Real.exp (-(s - μ) ^ 2 / (2 * (v : ℝ)))
        * Real.exp (-(t - μ') ^ 2 / (2 * (v' : ℝ)))
        * ((√(2 * Real.pi * (v : ℝ)))⁻¹ * (√(2 * Real.pi * (v' : ℝ)))⁻¹) := by
      linear_combination hts
    exact mul_right_cancel₀ (mul_ne_zero hC hC') hmul
  have hadd : ∀ t s : ℝ, (-(t - μ) ^ 2 / (2 * (v : ℝ))) + (-(s - μ') ^ 2 / (2 * (v' : ℝ)))
      = (-(s - μ) ^ 2 / (2 * (v : ℝ))) + (-(t - μ') ^ 2 / (2 * (v' : ℝ))) := by
    intro t s
    have hts := hexp t s
    rw [← Real.exp_add, ← Real.exp_add] at hts
    exact Real.exp_eq_exp.mp hts
  have e1 : 2 * μ * (v' : ℝ) - (v' : ℝ) = 2 * μ' * (v : ℝ) - (v : ℝ) := by
    have h1 := hadd 1 0
    field_simp at h1
    linear_combination h1
  have e2 : 4 * μ * (v' : ℝ) - 4 * (v' : ℝ) = 4 * μ' * (v : ℝ) - 4 * (v : ℝ) := by
    have h2 := hadd 2 0
    field_simp at h2
    linear_combination h2
  have huv_eq : (v : ℝ) = (v' : ℝ) := by linear_combination e2 / 2 - e1
  have hmu : μ * (v : ℝ) = μ' * (v : ℝ) := by
    rw [← huv_eq] at e1
    linarith
  exact ⟨mul_right_cancel₀ hu0 hmu, NNReal.coe_injective huv_eq⟩

/-- Splitting the likelihood at one sample-site entry. -/
private theorem likelihood_factor {n m K q : ℕ} (θ : Parameters n m K q)
    (x : Fin n → Fin q → ℝ) (O₀ : Fin m → Fin n → ℝ) (O : ℝ → Fin m → Fin n → ℝ)
    (i₀ : Fin n) (j₀ : Fin m)
    (hO_at : ∀ t : ℝ, O t j₀ i₀ = t)
    (hO_off : ∀ (t : ℝ) (j : Fin m) (i : Fin n), j ≠ j₀ → O t j i = O₀ j i)
    (hO_off' : ∀ (t : ℝ) (j : Fin m) (i : Fin n), i ≠ i₀ → O t j i = O₀ j i)
    (t : ℝ) :
    likelihood θ x (O t)
      = ProbabilityTheory.gaussianPDFReal (observedMean θ x i₀ j₀)
          (observedVariance θ i₀ j₀) t
        * ((∏ j ∈ Finset.univ \ {j₀}, ProbabilityTheory.gaussianPDFReal
            (observedMean θ x i₀ j) (observedVariance θ i₀ j) (O₀ j i₀))
          * ∏ i ∈ Finset.univ \ {i₀}, ∏ j, ProbabilityTheory.gaussianPDFReal
            (observedMean θ x i j) (observedVariance θ i j) (O₀ j i)) := by
  have hinner : (∏ j, ProbabilityTheory.gaussianPDFReal (observedMean θ x i₀ j)
        (observedVariance θ i₀ j) (O t j i₀))
      = ProbabilityTheory.gaussianPDFReal (observedMean θ x i₀ j₀)
          (observedVariance θ i₀ j₀) (O t j₀ i₀)
        * (∏ j ∈ Finset.univ \ {j₀}, ProbabilityTheory.gaussianPDFReal
          (observedMean θ x i₀ j) (observedVariance θ i₀ j) (O t j i₀)) :=
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j₀) _
  have hinner' : (∏ j ∈ Finset.univ \ {j₀}, ProbabilityTheory.gaussianPDFReal
        (observedMean θ x i₀ j) (observedVariance θ i₀ j) (O t j i₀))
      = (∏ j ∈ Finset.univ \ {j₀}, ProbabilityTheory.gaussianPDFReal
        (observedMean θ x i₀ j) (observedVariance θ i₀ j) (O₀ j i₀)) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hjne : j ≠ j₀ := by simpa using hj
    rw [hO_off t j i₀ hjne]
  have houter : (∏ i, ∏ j, ProbabilityTheory.gaussianPDFReal (observedMean θ x i j)
        (observedVariance θ i j) (O t j i))
      = (∏ j, ProbabilityTheory.gaussianPDFReal (observedMean θ x i₀ j)
          (observedVariance θ i₀ j) (O t j i₀))
        * (∏ i ∈ Finset.univ \ {i₀}, ∏ j, ProbabilityTheory.gaussianPDFReal
          (observedMean θ x i j) (observedVariance θ i j) (O t j i)) :=
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i₀) _
  have houter' : (∏ i ∈ Finset.univ \ {i₀}, ∏ j, ProbabilityTheory.gaussianPDFReal
        (observedMean θ x i j) (observedVariance θ i j) (O t j i))
      = (∏ i ∈ Finset.univ \ {i₀}, ∏ j, ProbabilityTheory.gaussianPDFReal
        (observedMean θ x i j) (observedVariance θ i j) (O₀ j i)) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hine : i ≠ i₀ := by simpa using hi
    apply Finset.prod_congr rfl
    intro j _
    rw [hO_off' t j i hine]
  simp only [likelihood]
  rw [houter, hinner, hinner', houter', hO_at, mul_assoc]

/-- Equal likelihoods for all observations determine each coordinate mean and variance. -/
private theorem mean_variance_eq_of_likelihood {n m K q : ℕ} (θ θ' : Parameters n m K q)
    (x : Fin n → Fin q → ℝ)
    (hVariance : ∀ i j, 0 < observedVariance θ i j)
    (hVariance' : ∀ i j, 0 < observedVariance θ' i j)
    (hLikelihood : ∀ O : Fin m → Fin n → ℝ, likelihood θ x O = likelihood θ' x O)
    (i₀ : Fin n) (j₀ : Fin m) :
    observedMean θ x i₀ j₀ = observedMean θ' x i₀ j₀
      ∧ observedVariance θ i₀ j₀ = observedVariance θ' i₀ j₀ := by
  set O₀ : Fin m → Fin n → ℝ := fun _ _ => 0 with hO₀
  set O : ℝ → Fin m → Fin n → ℝ :=
    fun t => Function.update O₀ j₀ (Function.update (O₀ j₀) i₀ t) with hO
  have hO_at : ∀ t : ℝ, O t j₀ i₀ = t := by
    intro t
    simp only [hO, Function.update_self]
  have hO_off : ∀ (t : ℝ) (j : Fin m) (i : Fin n), j ≠ j₀ → O t j i = O₀ j i := by
    intro t j i hj
    simp only [hO]
    exact congrFun (Function.update_of_ne hj _ _) i
  have hO_off' : ∀ (t : ℝ) (j : Fin m) (i : Fin n), i ≠ i₀ → O t j i = O₀ j i := by
    intro t j i hi
    by_cases hj : j = j₀
    · rw [hj]
      simp only [hO, Function.update_self]
      exact Function.update_of_ne hi _ _
    · exact hO_off t j i hj
  have hfactor : ∀ t : ℝ, likelihood θ x (O t)
      = ProbabilityTheory.gaussianPDFReal (observedMean θ x i₀ j₀)
          (observedVariance θ i₀ j₀) t
        * ((∏ j ∈ Finset.univ \ {j₀}, ProbabilityTheory.gaussianPDFReal
            (observedMean θ x i₀ j) (observedVariance θ i₀ j) (O₀ j i₀))
          * ∏ i ∈ Finset.univ \ {i₀}, ∏ j, ProbabilityTheory.gaussianPDFReal
            (observedMean θ x i j) (observedVariance θ i j) (O₀ j i)) :=
    fun t => likelihood_factor θ x O₀ O i₀ j₀ hO_at hO_off hO_off' t
  have hfactor' : ∀ t : ℝ, likelihood θ' x (O t)
      = ProbabilityTheory.gaussianPDFReal (observedMean θ' x i₀ j₀)
          (observedVariance θ' i₀ j₀) t
        * ((∏ j ∈ Finset.univ \ {j₀}, ProbabilityTheory.gaussianPDFReal
            (observedMean θ' x i₀ j) (observedVariance θ' i₀ j) (O₀ j i₀))
          * ∏ i ∈ Finset.univ \ {i₀}, ∏ j, ProbabilityTheory.gaussianPDFReal
            (observedMean θ' x i j) (observedVariance θ' i j) (O₀ j i)) :=
    fun t => likelihood_factor θ' x O₀ O i₀ j₀ hO_at hO_off hO_off' t
  have hRpos : 0 < (∏ j ∈ Finset.univ \ {j₀}, ProbabilityTheory.gaussianPDFReal
          (observedMean θ x i₀ j) (observedVariance θ i₀ j) (O₀ j i₀))
      * (∏ i ∈ Finset.univ \ {i₀}, ∏ j, ProbabilityTheory.gaussianPDFReal
        (observedMean θ x i j) (observedVariance θ i j) (O₀ j i)) := by
    apply mul_pos
    · apply Finset.prod_pos
      intro j _
      exact ProbabilityTheory.gaussianPDFReal_pos _ _ _ (ne_of_gt (hVariance i₀ j))
    · apply Finset.prod_pos
      intro i _
      apply Finset.prod_pos
      intro j _
      exact ProbabilityTheory.gaussianPDFReal_pos _ _ _ (ne_of_gt (hVariance i j))
  have hRpos' : 0 < (∏ j ∈ Finset.univ \ {j₀}, ProbabilityTheory.gaussianPDFReal
          (observedMean θ' x i₀ j) (observedVariance θ' i₀ j) (O₀ j i₀))
      * (∏ i ∈ Finset.univ \ {i₀}, ∏ j, ProbabilityTheory.gaussianPDFReal
        (observedMean θ' x i j) (observedVariance θ' i j) (O₀ j i)) := by
    apply mul_pos
    · apply Finset.prod_pos
      intro j _
      exact ProbabilityTheory.gaussianPDFReal_pos _ _ _ (ne_of_gt (hVariance' i₀ j))
    · apply Finset.prod_pos
      intro i _
      apply Finset.prod_pos
      intro j _
      exact ProbabilityTheory.gaussianPDFReal_pos _ _ _ (ne_of_gt (hVariance' i j))
  have hcross : ∀ t s : ℝ, ProbabilityTheory.gaussianPDFReal (observedMean θ x i₀ j₀)
        (observedVariance θ i₀ j₀) t
        * ProbabilityTheory.gaussianPDFReal (observedMean θ' x i₀ j₀)
          (observedVariance θ' i₀ j₀) s
      = ProbabilityTheory.gaussianPDFReal (observedMean θ x i₀ j₀)
          (observedVariance θ i₀ j₀) s
        * ProbabilityTheory.gaussianPDFReal (observedMean θ' x i₀ j₀)
          (observedVariance θ' i₀ j₀) t := by
    intro t s
    have h1 := hLikelihood (O t)
    have h2 := hLikelihood (O s)
    rw [hfactor t, hfactor' t] at h1
    rw [hfactor s, hfactor' s] at h2
    have hRR : ((∏ j ∈ Finset.univ \ {j₀}, ProbabilityTheory.gaussianPDFReal
            (observedMean θ x i₀ j) (observedVariance θ i₀ j) (O₀ j i₀))
          * (∏ i ∈ Finset.univ \ {i₀}, ∏ j, ProbabilityTheory.gaussianPDFReal
            (observedMean θ x i j) (observedVariance θ i j) (O₀ j i)))
        * ((∏ j ∈ Finset.univ \ {j₀}, ProbabilityTheory.gaussianPDFReal
            (observedMean θ' x i₀ j) (observedVariance θ' i₀ j) (O₀ j i₀))
          * ∏ i ∈ Finset.univ \ {i₀}, ∏ j, ProbabilityTheory.gaussianPDFReal
            (observedMean θ' x i j) (observedVariance θ' i j) (O₀ j i)) ≠ 0 :=
      mul_ne_zero (ne_of_gt hRpos) (ne_of_gt hRpos')
    have hmul : ProbabilityTheory.gaussianPDFReal (observedMean θ x i₀ j₀)
          (observedVariance θ i₀ j₀) t
        * ProbabilityTheory.gaussianPDFReal (observedMean θ' x i₀ j₀)
          (observedVariance θ' i₀ j₀) s
        * (((∏ j ∈ Finset.univ \ {j₀}, ProbabilityTheory.gaussianPDFReal
              (observedMean θ x i₀ j) (observedVariance θ i₀ j) (O₀ j i₀))
            * (∏ i ∈ Finset.univ \ {i₀}, ∏ j, ProbabilityTheory.gaussianPDFReal
              (observedMean θ x i j) (observedVariance θ i j) (O₀ j i)))
          * ((∏ j ∈ Finset.univ \ {j₀}, ProbabilityTheory.gaussianPDFReal
              (observedMean θ' x i₀ j) (observedVariance θ' i₀ j) (O₀ j i₀))
            * ∏ i ∈ Finset.univ \ {i₀}, ∏ j, ProbabilityTheory.gaussianPDFReal
              (observedMean θ' x i j) (observedVariance θ' i j) (O₀ j i)))
        = ProbabilityTheory.gaussianPDFReal (observedMean θ x i₀ j₀)
          (observedVariance θ i₀ j₀) s
        * ProbabilityTheory.gaussianPDFReal (observedMean θ' x i₀ j₀)
          (observedVariance θ' i₀ j₀) t
        * (((∏ j ∈ Finset.univ \ {j₀}, ProbabilityTheory.gaussianPDFReal
              (observedMean θ x i₀ j) (observedVariance θ i₀ j) (O₀ j i₀))
            * (∏ i ∈ Finset.univ \ {i₀}, ∏ j, ProbabilityTheory.gaussianPDFReal
              (observedMean θ x i j) (observedVariance θ i j) (O₀ j i)))
          * ((∏ j ∈ Finset.univ \ {j₀}, ProbabilityTheory.gaussianPDFReal
              (observedMean θ' x i₀ j) (observedVariance θ' i₀ j) (O₀ j i₀))
            * ∏ i ∈ Finset.univ \ {i₀}, ∏ j, ProbabilityTheory.gaussianPDFReal
              (observedMean θ' x i j) (observedVariance θ' i j) (O₀ j i))) := by
      linear_combination (ProbabilityTheory.gaussianPDFReal (observedMean θ' x i₀ j₀)
            (observedVariance θ' i₀ j₀) s
          * ((∏ j ∈ Finset.univ \ {j₀}, ProbabilityTheory.gaussianPDFReal
              (observedMean θ' x i₀ j) (observedVariance θ' i₀ j) (O₀ j i₀))
            * ∏ i ∈ Finset.univ \ {i₀}, ∏ j, ProbabilityTheory.gaussianPDFReal
              (observedMean θ' x i j) (observedVariance θ' i j) (O₀ j i))) * h1
        - (ProbabilityTheory.gaussianPDFReal (observedMean θ' x i₀ j₀)
            (observedVariance θ' i₀ j₀) t
          * ((∏ j ∈ Finset.univ \ {j₀}, ProbabilityTheory.gaussianPDFReal
              (observedMean θ' x i₀ j) (observedVariance θ' i₀ j) (O₀ j i₀))
            * ∏ i ∈ Finset.univ \ {i₀}, ∏ j, ProbabilityTheory.gaussianPDFReal
              (observedMean θ' x i j) (observedVariance θ' i j) (O₀ j i))) * h2
    exact mul_right_cancel₀ hRR hmul
  exact gaussian_eq_of_cross_mul (hVariance i₀ j₀) (hVariance' i₀ j₀) hcross

/-- At an anchor site the integrated mean equals the corresponding composition entry. -/
private theorem anchor_mean {n m K q : ℕ} (θ : Parameters n m K q)
    (x : Fin n → Fin q → ℝ) (r : Fin K → Fin m) (i : Fin n) (k : Fin K)
    (hAnchorBaseline : ∀ k k', θ.baseline (r k) k' = if k' = k then 1 else 0)
    (hAnchorEffect : ∀ k k' ℓ, θ.effect (r k) k' ℓ = 0) :
    observedMean θ x i (r k) = θ.composition k i := by
  have hinner : ∀ ℓ : Fin q, (∑ k', θ.composition k' i * θ.effect (r k) k' ℓ) = 0 := by
    intro ℓ
    simp only [hAnchorEffect, mul_zero, Finset.sum_const_zero]
  simp only [observedMean, hinner, mul_zero, Finset.sum_const_zero, add_zero]
  simp only [hAnchorBaseline, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- Baseline and effect parameters of one site as a vector over the mean-design columns. -/
private def meanParams {n m K q : ℕ} (θ : Parameters n m K q) (j : Fin m) :
    Option (Fin q) × Fin K → ℝ :=
  fun c => match c.1 with
    | none => θ.baseline j c.2
    | some ℓ => θ.effect j c.2 ℓ

private theorem meanParams_none {n m K q : ℕ} (θ : Parameters n m K q) (j : Fin m)
    (k : Fin K) : meanParams θ j (none, k) = θ.baseline j k := rfl

private theorem meanParams_some {n m K q : ℕ} (θ : Parameters n m K q) (j : Fin m)
    (ℓ : Fin q) (k : Fin K) : meanParams θ j (some ℓ, k) = θ.effect j k ℓ := rfl

private theorem meanDesign_none {n K q : ℕ} (P : Matrix (Fin K) (Fin n) ℝ)
    (x : Fin n → Fin q → ℝ) (i : Fin n) (k : Fin K) :
    meanDesign P x i (none, k) = P k i := rfl

private theorem meanDesign_some {n K q : ℕ} (P : Matrix (Fin K) (Fin n) ℝ)
    (x : Fin n → Fin q → ℝ) (i : Fin n) (ℓ : Fin q) (k : Fin K) :
    meanDesign P x i (some ℓ, k) = x i ℓ * P k i := rfl

/-- The integrated mean is the mean design applied to the site parameters. -/
private theorem mulVec_meanParams {n m K q : ℕ} (θ : Parameters n m K q)
    (x : Fin n → Fin q → ℝ) (j : Fin m) (i : Fin n) :
    (meanDesign θ.composition x).mulVec (meanParams θ j) i = observedMean θ x i j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_option,
    meanDesign_none, meanDesign_some, meanParams_none, meanParams_some, observedMean]
  congr 1
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Noise and cell variances of one site as a vector over the variance-design columns. -/
private def varParams {n m K q : ℕ} (θ : Parameters n m K q) (j : Fin m) :
    Option (Fin K) → ℝ :=
  fun c => match c with
    | none => (θ.noiseVariance j : ℝ)
    | some k => (θ.cellVariance j k : ℝ)

private theorem varParams_none {n m K q : ℕ} (θ : Parameters n m K q) (j : Fin m) :
    varParams θ j none = (θ.noiseVariance j : ℝ) := rfl

private theorem varParams_some {n m K q : ℕ} (θ : Parameters n m K q) (j : Fin m)
    (k : Fin K) : varParams θ j (some k) = (θ.cellVariance j k : ℝ) := rfl

private theorem varianceDesign_none {n K : ℕ} (P : Matrix (Fin K) (Fin n) ℝ)
    (i : Fin n) : varianceDesign P i none = 1 := rfl

private theorem varianceDesign_some {n K : ℕ} (P : Matrix (Fin K) (Fin n) ℝ)
    (i : Fin n) (k : Fin K) : varianceDesign P i (some k) = P k i ^ 2 := rfl

/-- The observed variance coerced to `ℝ` is the variance design applied to the variances. -/
private theorem coe_observedVariance {n m K q : ℕ} (θ : Parameters n m K q) (i : Fin n)
    (j : Fin m) :
    ((observedVariance θ i j : ℝ≥0) : ℝ)
      = (varianceDesign θ.composition).mulVec (varParams θ j) i := by
  have hterm : ∀ k : Fin K, ((θ.cellVariance j k
      * ⟨θ.composition k i ^ 2, sq_nonneg _⟩ : ℝ≥0) : ℝ)
      = (θ.cellVariance j k : ℝ) * θ.composition k i ^ 2 := fun k => rfl
  simp only [observedVariance, Matrix.mulVec, dotProduct, Fintype.sum_option,
    varianceDesign_none, varianceDesign_some, varParams_none, varParams_some]
  push_cast
  simp only [hterm]
  congr 1
  · exact (one_mul _).symm
  · apply Finset.sum_congr rfl
    intro k _
    ring

set_option linter.unusedVariables false in
/-- **Identifiability of the hierarchical cell-type mixture model for methylation.**
For fixed covariates, equality of the integrated likelihoods for every observation array
identifies all compositions, baselines, phenotype effects, cell variances and noise variances,
provided the mean and variance designs have full column rank and each cell type has an anchor
CpG with its coordinate baseline and no phenotype effects.

The anchor sites `r` are fixed and labelled in the parameter space: both parameter sets obey
the same anchor restrictions. This makes explicit the anchor interpretation used to recover
labelled compositions, rather than identifying them only up to a cell-type permutation.
The observed variances are strictly positive in both parameter sets, making the normal
likelihood a product of probability densities. Individual variance components may be zero.
Finite samples, sites, cell types and phenotypes are indexed by `Fin`; nonempty cell types
are explicit. No further sample-size bounds are imposed beyond the two rank assumptions.

Source: X. Luo, C. Yang and Y. Wei, "Detection of cell-type-specific risk-CpG sites in
epigenome-wide association studies", Nature Communications 10 (2019), 3113, Methods,
Eqs. (3)–(4), model likelihood, Theorem 1 and its proof,
https://doi.org/10.1038/s41467-019-10864-z. -/
public theorem identifiable {n m K q : ℕ} (hK : 0 < K)
    (x : Fin n → Fin q → ℝ) (r : Fin K → Fin m)
    (θ θ' : Parameters n m K q)
    (hComposition : ∀ k i, 0 ≤ θ.composition k i)
    (hComposition' : ∀ k i, 0 ≤ θ'.composition k i)
    (hSimplex : ∀ i, ∑ k, θ.composition k i = 1)
    (hSimplex' : ∀ i, ∑ k, θ'.composition k i = 1)
    (hVariance : ∀ i j, 0 < observedVariance θ i j)
    (hVariance' : ∀ i j, 0 < observedVariance θ' i j)
    (hAnchorBaseline : ∀ k k', θ.baseline (r k) k' = if k' = k then 1 else 0)
    (hAnchorBaseline' : ∀ k k', θ'.baseline (r k) k' = if k' = k then 1 else 0)
    (hAnchorEffect : ∀ k k' ℓ, θ.effect (r k) k' ℓ = 0)
    (hAnchorEffect' : ∀ k k' ℓ, θ'.effect (r k) k' ℓ = 0)
    (hMeanRank : (meanDesign θ.composition x).rank = (q + 1) * K)
    (hVarianceRank : (varianceDesign θ.composition).rank = K + 1)
    (hLikelihood : ∀ O : Fin m → Fin n → ℝ, likelihood θ x O = likelihood θ' x O) :
    θ = θ' := by
  have hmv : ∀ i j, observedMean θ x i j = observedMean θ' x i j
      ∧ observedVariance θ i j = observedVariance θ' i j :=
    fun i j => mean_variance_eq_of_likelihood θ θ' x hVariance hVariance' hLikelihood i j
  have hP : θ.composition = θ'.composition := by
    ext k i
    have h := (hmv i (r k)).1
    rw [anchor_mean θ x r i k hAnchorBaseline hAnchorEffect,
      anchor_mean θ' x r i k hAnchorBaseline' hAnchorEffect'] at h
    exact h
  have hMeanFull : (meanDesign θ.composition x).rank
      = Fintype.card (Option (Fin q) × Fin K) := by
    rw [hMeanRank]
    simp [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  have hinjM : Function.Injective (meanDesign θ.composition x).mulVec :=
    mulVec_injective_of_rank_eq_card hMeanFull
  have hvecM : ∀ j : Fin m, (meanDesign θ.composition x).mulVec (meanParams θ j)
      = (meanDesign θ.composition x).mulVec (meanParams θ' j) := by
    intro j
    funext i
    rw [mulVec_meanParams θ x j i, hP, mulVec_meanParams θ' x j i]
    exact (hmv i j).1
  have hbase : θ.baseline = θ'.baseline := by
    funext j k
    have h := congrFun (hinjM (hvecM j)) (none, k)
    simpa only [meanParams_none] using h
  have heff : θ.effect = θ'.effect := by
    funext j k ℓ
    have h := congrFun (hinjM (hvecM j)) (some ℓ, k)
    simpa only [meanParams_some] using h
  have hVarFull : (varianceDesign θ.composition).rank
      = Fintype.card (Option (Fin K)) := by
    rw [hVarianceRank]
    simp [Fintype.card_option, Fintype.card_fin]
  have hinjV : Function.Injective (varianceDesign θ.composition).mulVec :=
    mulVec_injective_of_rank_eq_card hVarFull
  have hvecV : ∀ j : Fin m, (varianceDesign θ.composition).mulVec (varParams θ j)
      = (varianceDesign θ.composition).mulVec (varParams θ' j) := by
    intro j
    funext i
    rw [← coe_observedVariance θ i j, hP, ← coe_observedVariance θ' i j]
    exact congrArg (fun v : ℝ≥0 => (v : ℝ)) (hmv i j).2
  have hnoise : θ.noiseVariance = θ'.noiseVariance := by
    funext j
    have h := congrFun (hinjV (hvecV j)) none
    simp only [varParams_none] at h
    exact NNReal.coe_injective h
  have hcell : θ.cellVariance = θ'.cellVariance := by
    funext j k
    have h := congrFun (hinjV (hvecV j)) (some k)
    simp only [varParams_some] at h
    exact NNReal.coe_injective h
  obtain ⟨P, b, e, c, nz⟩ := θ
  obtain ⟨P', b', e', c', nz'⟩ := θ'
  have hP' : P = P' := hP
  have hbase' : b = b' := hbase
  have heff' : e = e' := heff
  have hcell' : c = c' := hcell
  have hnoise' : nz = nz' := hnoise
  subst hP'
  subst hbase'
  subst heff'
  subst hcell'
  subst hnoise'
  rfl

end WantedExt.Biology.HierarchicalMethylationIdentifiabilityWanted
