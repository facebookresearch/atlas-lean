/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.LDCorrection

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for LD correction of cross-population genetic correlation

Concrete non-degenerate instance with two SNPs and one genotyped SNP (the second).
The LD matrices `S₁Test = I` and `S₂Test = !![1, 0; 3/4, 1]` have genotyped block
`1`, giving the regression maps `M₁Test = !![0, 1]` and `M₂Test = !![3/4, 1]` with
factor `tau M₁Test M₂Test = 4/5`: nonzero and strictly below one. The main theorem
gives the identity `ρ_g = ρ_b * (4/5)`, the recovery `ρ_g / (4/5) = ρ_b`, and the
bound `|tau| = 4/5`. The equal-map instance (`S₁Test` for both populations) gives
the identity correction `tau = 1` and `ρ_g = ρ_b`. The reference-panel correction
at `ρHat_g = 2/5` gives `ρHat_b = 1/2` with strict inflation, and equal panels give
the identity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace DomainsTest.Biology.LDCorrection

open WantedExt.Biology.LDCorrectionWanted

/-- Test SNP embedding: the single genotyped SNP is the second of two. -/
noncomputable def GTest : Fin 1 ↪ Fin 2 := ⟨![1], by decide⟩

/-- Test LD matrix for population one (identity). -/
noncomputable def S₁Test : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]

/-- Test LD matrix for population two. -/
noncomputable def S₂Test : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 3 / 4, 1]

/-- Test regression map for population one. -/
noncomputable def M₁Test : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]

/-- Test regression map for population two. -/
noncomputable def M₂Test : Matrix (Fin 1) (Fin 2) ℝ := !![3 / 4, 1]

/-- The genotyped block of `S₁Test` is one. -/
theorem sub₁Test : S₁Test.submatrix GTest GTest = 1 := by
  ext i j
  fin_cases i; fin_cases j; rfl

/-- The genotyped block of `S₂Test` is one. -/
theorem sub₂Test : S₂Test.submatrix GTest GTest = 1 := by
  ext i j
  fin_cases i; fin_cases j; rfl

/-- Invertibility of the genotyped block of `S₁Test`. -/
theorem inv₁Test : IsUnit (S₁Test.submatrix GTest GTest).det := by
  rw [sub₁Test, Matrix.det_one]
  exact isUnit_one

/-- Invertibility of the genotyped block of `S₂Test`. -/
theorem inv₂Test : IsUnit (S₂Test.submatrix GTest GTest).det := by
  rw [sub₂Test, Matrix.det_one]
  exact isUnit_one

/-- The regression map of `S₁Test` is `M₁Test`. -/
theorem map₁Test : regressionMap GTest S₁Test = M₁Test := by
  unfold regressionMap
  rw [sub₁Test, inv_one, Matrix.one_mul]
  rw [← Matrix.ext_iff, Fin.forall_fin_one, Fin.forall_fin_two]
  exact ⟨rfl, rfl⟩

/-- The regression map of `S₂Test` is `M₂Test`. -/
theorem map₂Test : regressionMap GTest S₂Test = M₂Test := by
  unfold regressionMap
  rw [sub₂Test, inv_one, Matrix.one_mul]
  rw [← Matrix.ext_iff, Fin.forall_fin_one, Fin.forall_fin_two]
  exact ⟨rfl, rfl⟩

/-- The regression map of `S₁Test` is nonzero. -/
theorem mapne₁Test : regressionMap GTest S₁Test ≠ 0 := by
  rw [map₁Test]
  intro h
  have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ => M 0 1) h
  norm_num [M₁Test] at h1

/-- The regression map of `S₂Test` is nonzero. -/
theorem mapne₂Test : regressionMap GTest S₂Test ≠ 0 := by
  rw [map₂Test]
  intro h
  have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ => M 0 1) h
  norm_num [M₂Test] at h1

/-- Cross trace of the test maps is one. -/
theorem trace12Test : Matrix.trace (M₁Test * M₂Test.transpose) = 1 := by
  rw [Matrix.trace_fin_one, Matrix.mul_apply]
  simp only [Fin.sum_univ_two, Matrix.transpose_apply]
  norm_num [M₁Test, M₂Test]

/-- Self trace of the first test map is one. -/
theorem trace11Test : Matrix.trace (M₁Test * M₁Test.transpose) = 1 := by
  rw [Matrix.trace_fin_one, Matrix.mul_apply]
  simp only [Fin.sum_univ_two, Matrix.transpose_apply]
  norm_num [M₁Test]

/-- Self trace of the second test map is `25/16`. -/
theorem trace22Test : Matrix.trace (M₂Test * M₂Test.transpose) = 25 / 16 := by
  rw [Matrix.trace_fin_one, Matrix.mul_apply]
  simp only [Fin.sum_univ_two, Matrix.transpose_apply]
  norm_num [M₂Test]

/-- The test factor is `4/5`. -/
theorem tauTest : tau M₁Test M₂Test = 4 / 5 := by
  unfold tau
  rw [trace12Test, trace11Test, trace22Test, one_mul,
    show (25 / 16 : ℝ) = (5 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (show (0 : ℝ) ≤ 5 / 4 by norm_num)]
  norm_num

/-- Main identity, recovery, and bound on the test instance. -/
theorem test_main
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b₁ b₂ : Ω → Fin 2 → ℝ) (σ₁ σ₂ ρ_b : ℝ)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hGaussian₁ : HasGaussianLaw b₁ μ) (hGaussian₂ : HasGaussianLaw b₂ μ)
    (hMean₁ : ∀ i, ∫ ω, b₁ ω i ∂μ = 0)
    (hMean₂ : ∀ i, ∫ ω, b₂ ω i ∂μ = 0)
    (hMoment₁ : ∀ i j, ∫ ω, b₁ ω i * b₁ ω j ∂μ = if i = j then σ₁ ^ 2 else 0)
    (hMoment₂ : ∀ i j, ∫ ω, b₂ ω i * b₂ ω j ∂μ = if i = j then σ₂ ^ 2 else 0)
    (hCross : ∀ i j, ∫ ω, b₁ ω i * b₂ ω j ∂μ = if i = j then ρ_b * σ₁ * σ₂ else 0) :
    let M₁ := regressionMap GTest S₁Test
    let M₂ := regressionMap GTest S₂Test
    let g₁ := fun ω => M₁.mulVec (b₁ ω)
    let g₂ := fun ω => M₂.mulVec (b₂ ω)
    let ρ_g := geneticCorrelation μ g₁ g₂
    ρ_g = ρ_b * (4 / 5) ∧ ρ_g / (4 / 5) = ρ_b ∧ |tau M₁ M₂| = 4 / 5 := by
  intro M₁ M₂ g₁ g₂ ρ_g
  have hMain := ld_corrected_cross_population_correlation μ 2 1 GTest
    S₁Test S₂Test inv₁Test inv₂Test b₁ b₂ σ₁ σ₂ ρ_b
    hσ₁ hσ₂ hGaussian₁ hGaussian₂ hMean₁ hMean₂ hMoment₁ hMoment₂ hCross
    mapne₁Test mapne₂Test
  have hEq : ρ_g = ρ_b * tau M₁ M₂ := hMain.1
  have hRec : tau M₁ M₂ ≠ 0 → ρ_g / tau M₁ M₂ = ρ_b := hMain.2.1
  have eM₁ : M₁ = M₁Test := map₁Test
  have eM₂ : M₂ = M₂Test := map₂Test
  have hTau : tau M₁ M₂ = 4 / 5 := by
    rw [eM₁, eM₂]
    exact tauTest
  refine ⟨?_, ?_, ?_⟩
  · rw [hEq, hTau]
  · have hne : tau M₁ M₂ ≠ 0 := by
      rw [hTau]
      norm_num
    have h := hRec hne
    rw [hTau] at h
    exact h
  · rw [hTau, abs_of_nonneg (by norm_num)]

/-- Equal maps give the identity correction on the test instance. -/
theorem test_equal
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b₁ b₂ : Ω → Fin 2 → ℝ) (σ₁ σ₂ ρ_b : ℝ)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hGaussian₁ : HasGaussianLaw b₁ μ) (hGaussian₂ : HasGaussianLaw b₂ μ)
    (hMean₁ : ∀ i, ∫ ω, b₁ ω i ∂μ = 0)
    (hMean₂ : ∀ i, ∫ ω, b₂ ω i ∂μ = 0)
    (hMoment₁ : ∀ i j, ∫ ω, b₁ ω i * b₁ ω j ∂μ = if i = j then σ₁ ^ 2 else 0)
    (hMoment₂ : ∀ i j, ∫ ω, b₂ ω i * b₂ ω j ∂μ = if i = j then σ₂ ^ 2 else 0)
    (hCross : ∀ i j, ∫ ω, b₁ ω i * b₂ ω j ∂μ = if i = j then ρ_b * σ₁ * σ₂ else 0) :
    let M₁ := regressionMap GTest S₁Test
    let M₂ := regressionMap GTest S₁Test
    let g₁ := fun ω => M₁.mulVec (b₁ ω)
    let g₂ := fun ω => M₂.mulVec (b₂ ω)
    let ρ_g := geneticCorrelation μ g₁ g₂
    tau M₁ M₂ = 1 ∧ ρ_g = ρ_b ∧ ∀ ρHat_g : ℝ, ρHat_g / tau M₁ M₂ = ρHat_g := by
  intro M₁ M₂ g₁ g₂ ρ_g
  have hMain := ld_corrected_cross_population_correlation μ 2 1 GTest
    S₁Test S₁Test inv₁Test inv₁Test b₁ b₂ σ₁ σ₂ ρ_b
    hσ₁ hσ₂ hGaussian₁ hGaussian₂ hMean₁ hMean₂ hMoment₁ hMoment₂ hCross
    mapne₁Test mapne₁Test
  have hSame : M₁ = M₂ → tau M₁ M₂ = 1 ∧ ρ_g = ρ_b ∧
      ∀ ρHat_g : ℝ, ρHat_g / tau M₁ M₂ = ρHat_g := hMain.2.2.2.1
  exact hSame rfl

/-- Reference-panel correction on the test instance at `ρHat_g = 2/5`. -/
theorem test_panel
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b₁ b₂ : Ω → Fin 2 → ℝ) (σ₁ σ₂ ρ_b : ℝ)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hGaussian₁ : HasGaussianLaw b₁ μ) (hGaussian₂ : HasGaussianLaw b₂ μ)
    (hMean₁ : ∀ i, ∫ ω, b₁ ω i ∂μ = 0)
    (hMean₂ : ∀ i, ∫ ω, b₂ ω i ∂μ = 0)
    (hMoment₁ : ∀ i j, ∫ ω, b₁ ω i * b₁ ω j ∂μ = if i = j then σ₁ ^ 2 else 0)
    (hMoment₂ : ∀ i j, ∫ ω, b₂ ω i * b₂ ω j ∂μ = if i = j then σ₂ ^ 2 else 0)
    (hCross : ∀ i j, ∫ ω, b₁ ω i * b₂ ω j ∂μ = if i = j then ρ_b * σ₁ * σ₂ else 0) :
    let MHat₁ := regressionMap GTest S₁Test
    let MHat₂ := regressionMap GTest S₂Test
    let ρHat_b := (2 / 5 : ℝ) / tau MHat₁ MHat₂
    ρHat_b * tau MHat₁ MHat₂ = 2 / 5 ∧ |(2 / 5 : ℝ)| ≤ |ρHat_b| ∧ ρHat_b = 1 / 2 := by
  intro MHat₁ MHat₂ ρHat_b
  have hMain := ld_corrected_cross_population_correlation μ 2 1 GTest
    S₁Test S₂Test inv₁Test inv₂Test b₁ b₂ σ₁ σ₂ ρ_b
    hσ₁ hσ₂ hGaussian₁ hGaussian₂ hMean₁ hMean₂ hMoment₁ hMoment₂ hCross
    mapne₁Test mapne₂Test
  have hRef := hMain.2.2.2.2
  have e₁ : MHat₁ = M₁Test := map₁Test
  have e₂ : MHat₂ = M₂Test := map₂Test
  have hTau : tau MHat₁ MHat₂ = 4 / 5 := by
    rw [e₁, e₂]
    exact tauTest
  have hne : tau MHat₁ MHat₂ ≠ 0 := by
    rw [hTau]
    norm_num
  have hne' : tau (regressionMap GTest S₁Test) (regressionMap GTest S₂Test) ≠ 0 := hne
  have h2 := hRef S₁Test S₂Test inv₁Test inv₂Test hne'
  obtain ⟨-, hcorr⟩ := h2
  have hρ := hcorr (2 / 5)
  obtain ⟨hmul, hle, -⟩ := hρ
  have hmul' : ρHat_b * tau MHat₁ MHat₂ = 2 / 5 := hmul
  have hle' : |(2 / 5 : ℝ)| ≤ |ρHat_b| := hle
  have hval : ρHat_b = 1 / 2 := by
    have hr : ρHat_b = (2 / 5 : ℝ) / tau MHat₁ MHat₂ := rfl
    rw [hr, hTau]
    norm_num
  exact ⟨hmul', hle', hval⟩

/-- Equal reference panels give the identity correction. -/
theorem test_panel_equal
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b₁ b₂ : Ω → Fin 2 → ℝ) (σ₁ σ₂ ρ_b : ℝ)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hGaussian₁ : HasGaussianLaw b₁ μ) (hGaussian₂ : HasGaussianLaw b₂ μ)
    (hMean₁ : ∀ i, ∫ ω, b₁ ω i ∂μ = 0)
    (hMean₂ : ∀ i, ∫ ω, b₂ ω i ∂μ = 0)
    (hMoment₁ : ∀ i j, ∫ ω, b₁ ω i * b₁ ω j ∂μ = if i = j then σ₁ ^ 2 else 0)
    (hMoment₂ : ∀ i j, ∫ ω, b₂ ω i * b₂ ω j ∂μ = if i = j then σ₂ ^ 2 else 0)
    (hCross : ∀ i j, ∫ ω, b₁ ω i * b₂ ω j ∂μ = if i = j then ρ_b * σ₁ * σ₂ else 0)
    (ρHat_g : ℝ) :
    let MHat₁ := regressionMap GTest S₁Test
    let MHat₂ := regressionMap GTest S₁Test
    let ρHat_b := ρHat_g / tau MHat₁ MHat₂
    ρHat_b = ρHat_g := by
  intro MHat₁ MHat₂ ρHat_b
  have hMain := ld_corrected_cross_population_correlation μ 2 1 GTest
    S₁Test S₂Test inv₁Test inv₂Test b₁ b₂ σ₁ σ₂ ρ_b
    hσ₁ hσ₂ hGaussian₁ hGaussian₂ hMean₁ hMean₂ hMoment₁ hMoment₂ hCross
    mapne₁Test mapne₂Test
  have hRef := hMain.2.2.2.2
  have hTau1 : tau MHat₁ MHat₂ = 1 := by
    have e₁ : MHat₁ = M₁Test := map₁Test
    have e₂ : MHat₂ = M₁Test := map₁Test
    rw [e₁, e₂]
    unfold tau
    rw [trace11Test, one_mul, Real.sqrt_one, div_one]
  have hne : tau MHat₁ MHat₂ ≠ 0 := by
    rw [hTau1]
    norm_num
  have hne' : tau (regressionMap GTest S₁Test) (regressionMap GTest S₁Test) ≠ 0 := hne
  have h2 := hRef S₁Test S₁Test inv₁Test inv₁Test hne'
  obtain ⟨-, hcorr⟩ := h2
  have hρ := hcorr ρHat_g
  obtain ⟨-, -, heq⟩ := hρ
  have heq' : MHat₁ = MHat₂ → ρHat_b = ρHat_g := heq
  exact heq' rfl

end DomainsTest.Biology.LDCorrection
