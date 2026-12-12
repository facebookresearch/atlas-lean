/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.EffectiveSampleSizeBenchmark
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Effective sample size multiplier for families of equally related members

For families of `s ≥ 2` members with within-family relatedness `0 ≤ r < 1`, the trace
approximation `tr(V⁻¹ K) / N` of the mixed-model effective sample size multiplier has a closed
form in `s`, `r` and the variance components, and it is the mean of the benchmark multiplier for
mean-zero genotypes whose covariance is the relationship matrix `K`.

## Main results

* `WantedExt.Biology.FamilyEffectiveSampleSizeWanted.family_effective_sample_size`: the closed
  form and the mean of the benchmark multiplier.

## Implementation notes

* The theorem keeps the full name of the wanted statement it proves, so that its page stays
  linked.
* With `J` the all-ones matrix, `J * J = s • J`, so each block `a • 1 + b • J` of the covariance
  has the inverse `a⁻¹ • (1 - (b / (a + b * s)) • J)`.
* For every symmetric invertible `V`, the benchmark multiplier at a genotype vector `w` is
  `w ⬝ᵥ (V⁻¹ *ᵥ w) / N`, the case `w = 0` included; the mean over genotypes of mean zero and
  covariance `K` is then `tr(V⁻¹ K) / N`.
-/

@[expose] public section

namespace WantedExt.Biology.FamilyEffectiveSampleSizeWanted

open Matrix MeasureTheory ProbabilityTheory
open WantedExt.Biology.EffectiveSampleSizeWanted
  (benchmarkMultiplier genotypeDesign samplingVariance)
open MathlibExt.Probability.Statistics.GeneralizedLeastSquares (glsMatrix)

private theorem glsMatrix_mul_mul_transpose_of_transpose_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℝ} (hdet : IsUnit V.det) (hV : Vᵀ = V)
    (X : Matrix ι (Fin 1) ℝ) :
    glsMatrix X V * V * (glsMatrix X V)ᵀ = (Xᵀ * V⁻¹ * X)⁻¹ := by
  have hT : (V⁻¹)ᵀ = V⁻¹ := by rw [Matrix.transpose_nonsing_inv, hV]
  set G := Xᵀ * V⁻¹ * X with hG
  have hGT : Gᵀ = G := by
    rw [hG, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hT,
      Matrix.mul_assoc]
  have hGinvT : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hGT]
  by_cases hGu : IsUnit G.det
  · rw [glsMatrix, ← hG, Matrix.transpose_mul, Matrix.transpose_mul, hT, hGinvT,
      Matrix.transpose_transpose]
    calc G⁻¹ * Xᵀ * V⁻¹ * V * (V⁻¹ * (X * G⁻¹))
        = G⁻¹ * (Xᵀ * V⁻¹ * X) * G⁻¹ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc V⁻¹ V, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = G⁻¹ := by rw [← hG, Matrix.nonsing_inv_mul _ hGu, Matrix.one_mul]
  · have h0 : G⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hGu
    rw [glsMatrix, ← hG, h0]
    simp

private theorem benchmarkMultiplier_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hdet : IsUnit V.det) (hV : Vᵀ = V) (w : ι → ℝ) :
    benchmarkMultiplier V w = w ⬝ᵥ (V⁻¹ *ᵥ w) / Fintype.card ι := by
  have hG : ((genotypeDesign w)ᵀ * V⁻¹ * genotypeDesign w) 0 0 = w ⬝ᵥ (V⁻¹ *ᵥ w) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, genotypeDesign, dotProduct,
      Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hS : samplingVariance V w = (w ⬝ᵥ (V⁻¹ *ᵥ w))⁻¹ := by
    simp only [samplingVariance]
    rw [glsMatrix_mul_mul_transpose_of_transpose_eq hdet hV, Matrix.inv_def,
      Matrix.adjugate_fin_one, Matrix.det_fin_one, hG]
    simp [Ring.inverse_eq_inv']
  rw [benchmarkMultiplier, hS, one_div, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]

private theorem integral_dotProduct_mulVec {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A K : Matrix ι ι ℝ) (W : Ω → ι → ℝ)
    (hW : ∀ i, MemLp (fun ω => W ω i) 2 μ) (hmean : ∀ i, ∫ ω, W ω i ∂μ = 0)
    (hcov : ∀ i j, cov[fun ω => W ω i, fun ω => W ω j; μ] = K i j) :
    ∫ ω, W ω ⬝ᵥ (A *ᵥ W ω) ∂μ = (A * K).trace := by
  have hint : ∀ i j, Integrable (fun ω => W ω i * W ω j) μ := fun i j =>
    (hW i).integrable_mul (hW j)
  have hE : ∀ i j, ∫ ω, W ω i * W ω j ∂μ = K i j := fun i j => by
    rw [← hcov i j, covariance_eq_sub (hW i) (hW j)]
    simp [hmean]
  have hK : ∀ i j, K i j = K j i := fun i j => by
    rw [← hcov i j, ← hcov j i, covariance_comm]
  calc ∫ ω, W ω ⬝ᵥ (A *ᵥ W ω) ∂μ = ∫ ω, ∑ i, ∑ j, A i j * (W ω i * W ω j) ∂μ := by
        congr 1
        funext ω
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∫ ω, ∑ j, A i j * (W ω i * W ω j) ∂μ :=
        integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _
    _ = ∑ i, ∑ j, A i j * ∫ ω, W ω i * W ω j ∂μ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        refine (integral_finsetSum _ fun j _ => (hint i j).const_mul _).trans ?_
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    _ = (A * K).trace := by
        simp only [hE, Matrix.trace, Matrix.diag, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hK]

/-- **Effective sample size multiplier for families of equally related members.**
A finite nonempty set of families, each with `s ≥ 2` members and within-family relatedness
`0 ≤ r < 1`, has relationship matrix `K` with blocks `(1 - r) I + r J`, where `J` is the
all-ones matrix; different families are unrelated. For trait covariance
`V = σa² K + σr² I`, assume `σa² + σr² > 0`.
The trace approximation `γβ = tr(V⁻¹ K)/N`, with `N = s * card F`, equals
`s⁻¹ ((rs + 1 - r)/((rs + 1 - r)σa² + σr²) +
(s - 1)(1 - r)/((1 - r)σa² + σr²))`.
For square-integrable, mean-zero random genotypes with covariance `K`, this is the mean
of the existing benchmark ESS multiplier.

Finiteness, nonemptiness, positive total trait variance and the genotype moment conditions
make the population normalization, inverse covariance and expectation precise.

Source: A. Ziyatdinov, J. Kim, D. Prokopenko, F. Privé, F. Laporte, P.-R. Loh,
P. Kraft and H. Aschard, "Estimating the effective sample size in association studies of
quantitative traits", G3: Genes, Genomes, Genetics (2021), jkab057, Results Eqs. (28) and
(31), https://doi.org/10.1093/g3journal/jkab057. -/
public theorem family_effective_sample_size
    (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F]
    (s : ℕ) (hs : 2 ≤ s) (r : ℝ) (hr : 0 ≤ r) (hr_lt : r < 1)
    (σa σr : ℝ) (hσ : 0 < σa ^ 2 + σr ^ 2) :
    let K : Matrix (Fin s × F) (Fin s × F) ℝ :=
      Matrix.blockDiagonal (fun _ : F =>
        (1 - r) • (1 : Matrix (Fin s) (Fin s) ℝ) +
          r • Matrix.of (fun _ _ : Fin s => (1 : ℝ)))
    let V := σa ^ 2 • K + σr ^ 2 • (1 : Matrix (Fin s × F) (Fin s × F) ℝ)
    let N : ℝ := Fintype.card (Fin s × F)
    let γβ := (V⁻¹ * K).trace / N
    γβ = (1 / (s : ℝ)) *
      ((r * (s : ℝ) + 1 - r) /
          ((r * (s : ℝ) + 1 - r) * σa ^ 2 + σr ^ 2) +
        (((s : ℝ) - 1) * (1 - r)) / ((1 - r) * σa ^ 2 + σr ^ 2)) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : Ω → (Fin s × F) → ℝ),
      (∀ i, MemLp (fun ω => W ω i) 2 μ) →
      (∀ i, ∫ ω, W ω i ∂μ = 0) →
      (∀ i j, cov[fun ω => W ω i, fun ω => W ω j; μ] = K i j) →
      (∫ ω, benchmarkMultiplier V (W ω) ∂μ) = γβ) := by
  intro K V N γβ
  set J : Matrix (Fin s) (Fin s) ℝ := Matrix.of (fun _ _ : Fin s => (1 : ℝ)) with hJ
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hJJ : J * J = (s : ℝ) • J := by
    ext i j
    simp [hJ, Matrix.mul_apply]
  have htrJ : J.trace = s := by simp [hJ, Matrix.trace]
  have hJT : Jᵀ = J := by
    ext i j
    simp [hJ]
  set a : ℝ := (1 - r) * σa ^ 2 + σr ^ 2 with ha
  set b : ℝ := r * σa ^ 2 with hb
  have ha0 : 0 < a := by
    have : 0 < (1 - r) * (σa ^ 2 + σr ^ 2) := mul_pos (by linarith) hσ
    nlinarith [mul_nonneg hr (sq_nonneg σr)]
  have hb0 : 0 ≤ b := mul_nonneg hr (sq_nonneg σa)
  have hab0 : 0 < a + b * s := by nlinarith [mul_nonneg hb0 hs0.le]
  set c : ℝ := b / (a + b * s) with hc
  set Binv : Matrix (Fin s) (Fin s) ℝ := a⁻¹ • (1 - c • J) with hBinv
  have hK : K = blockDiagonal (fun _ : F => (1 - r) • (1 : Matrix (Fin s) (Fin s) ℝ) + r • J) :=
    rfl
  have hVblk : V = blockDiagonal (fun _ : F => a • (1 : Matrix (Fin s) (Fin s) ℝ) + b • J) := by
    have h1 : (1 : Matrix (Fin s × F) (Fin s × F) ℝ) =
        blockDiagonal (fun _ : F => (1 : Matrix (Fin s) (Fin s) ℝ)) :=
      blockDiagonal_one.symm
    change σa ^ 2 • K + σr ^ 2 • (1 : Matrix (Fin s × F) (Fin s × F) ℝ) = _
    rw [hK, h1, ← blockDiagonal_smul, ← blockDiagonal_smul, ← blockDiagonal_add]
    congr 1
    funext _
    simp only [Pi.add_apply, Pi.smul_apply, ha, hb]
    module
  have hblock : (a • (1 : Matrix (Fin s) (Fin s) ℝ) + b • J) * Binv = 1 := by
    simp only [hBinv, hc, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, hJJ]
    match_scalars
    · field_simp
    · field_simp
      ring
  have hVX : V * blockDiagonal (fun _ : F => Binv) = 1 := by
    rw [hVblk, ← blockDiagonal_mul]
    simp only [hblock]
    exact blockDiagonal_one
  have hVinv : V⁻¹ = blockDiagonal (fun _ : F => Binv) := Matrix.inv_eq_right_inv hVX
  have hVT : Vᵀ = V := by
    rw [hVblk, blockDiagonal_transpose]
    congr 1
    funext _
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
      hJT]
  refine ⟨?_, ?_⟩
  · have htr : (Binv * ((1 - r) • (1 : Matrix (Fin s) (Fin s) ℝ) + r • J)).trace =
        a⁻¹ * ((1 - r) * s + r * s - c * ((1 - r) * s) - c * (r * (s * s))) := by
      simp only [hBinv, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add,
        Matrix.mul_smul, Matrix.mul_one, hJJ, Matrix.trace_smul, Matrix.trace_sub,
        Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, htrJ, smul_eq_mul]
      ring
    have hN : N = s * Fintype.card F := by
      simp [N, Fintype.card_prod, Fintype.card_fin]
    have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    change (V⁻¹ * K).trace / N = _
    rw [hVinv, hK, ← blockDiagonal_mul, Matrix.trace_blockDiagonal, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, htr, hN]
    have hA1 : (r * (s : ℝ) + 1 - r) * σa ^ 2 + σr ^ 2 = a + b * s := by
      rw [ha, hb]
      ring
    have ha' : a ≠ 0 := ha0.ne'
    have hab' : a + b * s ≠ 0 := hab0.ne'
    have hs' : (s : ℝ) ≠ 0 := hs0.ne'
    have hF' : (Fintype.card F : ℝ) ≠ 0 := hF.ne'
    rw [hA1, hc]
    field_simp
    ring
  · intro Ω _ μ _ W hW hmean hcov
    have hdet : IsUnit V.det := Matrix.isUnit_det_of_right_inverse hVX
    calc ∫ ω, benchmarkMultiplier V (W ω) ∂μ = ∫ ω, W ω ⬝ᵥ (V⁻¹ *ᵥ W ω) / N ∂μ := by
          congr 1
          funext ω
          exact benchmarkMultiplier_eq hdet hVT (W ω)
      _ = (∫ ω, W ω ⬝ᵥ (V⁻¹ *ᵥ W ω) ∂μ) / N := integral_div _ _
      _ = γβ := by rw [integral_dotProduct_mulVec V⁻¹ K W hW hmean hcov]

end WantedExt.Biology.FamilyEffectiveSampleSizeWanted
