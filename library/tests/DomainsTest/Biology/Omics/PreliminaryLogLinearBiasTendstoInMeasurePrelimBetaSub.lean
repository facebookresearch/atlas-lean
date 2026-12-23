/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.PreliminaryLogLinearBiasTendstoInMeasurePrelimBetaSub
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Tests for consistency of the preliminary coefficient estimators

Single intercept column (`p = 1`): the design `X1 n` is the `n × 1` all-ones matrix, so the Gram
matrix is `[n]` and its inverse diagonal is `1 / n → 0`. The estimator difference vanishes
identically for every positive sample size, even when the raw errors are nonzero.

The two-column design `X2 n` adds a covariate with values `n`, `-n` and then zeros. For `n ≥ 2`,
its Gram matrix is diagonal with entries `n` and `2 * n²`. Both inverse diagonals tend to zero,
while the centered slope error is `(e₀ - e₁) / (2 * n)`, which need not vanish. The tests prove this
identity, exhibit a nonzero value, and apply the consistency theorem with two taxa (`j = 1`).

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equation (12). -/

public section

namespace DomainsTest.Biology.Omics.PreliminaryLogLinearBiasTendstoInMeasurePrelimBetaSub

open Filter MeasureTheory ProbabilityTheory Matrix
open Domains.Biology.Omics.PreliminaryLogLinearBias
open WantedExt.Biology.Omics.PreliminaryLogLinearBiasWanted
open scoped Topology BigOperators

/-- The `n × 1` all-ones design matrix (intercept only). -/
private noncomputable def X1 (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ := fun _ _ => 1

private theorem X1_intercept (n : ℕ) (i : Fin n) : X1 n i 0 = 1 := by simp [X1]

private theorem X1_gram_apply (n : ℕ) : ((X1 n)ᵀ * X1 n) 0 0 = (n : ℝ) := by
  simp only [Matrix.mul_apply, transpose_apply, X1]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private theorem X1_isUnit : ∀ᶠ n in atTop, IsUnit ((X1 n)ᵀ * X1 n) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, X1_gram_apply]
  have hn0 : n ≠ 0 := by omega
  exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hn0)

private theorem X1_inv_apply (n : ℕ) : ((X1 n)ᵀ * X1 n)⁻¹ 0 0 = (n : ℝ)⁻¹ := by
  by_cases hn : n = 0
  · subst hn
    have hgram0 : (X1 0)ᵀ * X1 0 = 0 := by
      ext i j
      fin_cases i; fin_cases j
      simp
    have hdet : ¬ IsUnit ((0 : Matrix (Fin 1) (Fin 1) ℝ)).det := by
      rw [Matrix.det_fin_one]
      simp only [Matrix.zero_apply]
      exact not_isUnit_zero
    have hinv : ((X1 0)ᵀ * X1 0)⁻¹ = 0 := by
      rw [hgram0]
      exact Matrix.nonsing_inv_apply_not_isUnit _ hdet
    rw [hinv]
    simp
  · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hdet : IsUnit ((X1 n)ᵀ * X1 n).det := by
      rw [Matrix.det_fin_one, X1_gram_apply]
      exact isUnit_iff_ne_zero.mpr hnR
    have hmul := Matrix.nonsing_inv_mul _ hdet
    have hentry := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) hmul
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hentry
    simp only [Fin.sum_univ_one] at hentry
    rw [X1_gram_apply] at hentry
    have h : ((X1 n)ᵀ * X1 n)⁻¹ 0 0 * (n : ℝ) = 1 := hentry
    calc ((X1 n)ᵀ * X1 n)⁻¹ 0 0
        = ((X1 n)ᵀ * X1 n)⁻¹ 0 0 * 1 := by ring
      _ = ((X1 n)ᵀ * X1 n)⁻¹ 0 0 * ((n : ℝ) * (n : ℝ)⁻¹) := by
        rw [mul_inv_cancel₀ hnR]
      _ = (((X1 n)ᵀ * X1 n)⁻¹ 0 0 * (n : ℝ)) * (n : ℝ)⁻¹ := by ring
      _ = 1 * (n : ℝ)⁻¹ := by rw [h]
      _ = (n : ℝ)⁻¹ := by ring

private theorem X1_gram_inv_tendsto (k : Fin 1) :
    Tendsto (fun n => ((X1 n)ᵀ * X1 n)⁻¹ k k) atTop (𝓝 0) := by
  have hk0 : k = 0 := by fin_cases k; rfl
  subst hk0
  simp only [X1_inv_apply]
  exact tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- Consistency on the single-column design with two taxa, focusing on taxon `1`: the
preliminary estimator minus centered coefficients and common shift tends to zero in probability.
The design is full rank for every positive sample size with Gram inverse diagonal `1 / n`.
The estimator difference is identically zero for positive sample sizes; the raw errors may be
nonzero. -/
private theorem tendstoInMeasure_X1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : (n : ℕ) → Fin n → ℝ) (c : Fin 2 → ℝ)
    (b : Fin 2 → Fin 1 → ℝ) (e : (n : ℕ) → Ω → Fin n → Fin 2 → ℝ)
    (hindep : ∀ n, iIndepFun (fun i ω => e n ω i 1) μ)
    (hL2 : ∀ n i, MemLp (fun ω => e n ω i 1) 2 μ)
    (hmean : ∀ n i, ∫ ω, e n ω i 1 ∂μ = 0) (C : ℝ)
    (hvar : ∀ n i, variance (fun ω => e n ω i 1) μ ≤ C) :
    TendstoInMeasure μ
      (fun n ω => prelimBeta (X1 n) (sampleCenter (logCount (X1 n) (s n) c b (e n ω))) 1 -
        (centeredCoef (X1 n) 0 b 1 + commonShift (X1 n) (meanCenter (s n))))
      atTop (fun _ => 0) :=
  tendstoInMeasure_prelimBeta_sub X1 0 X1_intercept X1_isUnit X1_gram_inv_tendsto s c b e 1
    hindep hL2 hmean C hvar

private def X2 (n : ℕ) : Matrix (Fin n) (Fin 2) ℝ :=
  fun i k => if k = 0 then 1 else
    (if i.val = 0 then (n : ℝ) else 0) - (if i.val = 1 then (n : ℝ) else 0)

private theorem X2_intercept (n : ℕ) (i : Fin n) : X2 n i 0 = 1 := by
  simp [X2]

private theorem X2_gram (n : ℕ) (hn : 2 ≤ n) :
    (X2 n)ᵀ * X2 n =
      diagonal (fun k : Fin 2 => if k = 0 then (n : ℝ) else 2 * (n : ℝ) ^ 2) := by
  have h0 : ∀ i : Fin n, i.val = 0 ↔ i = ⟨0, by omega⟩ := by
    intro i
    simp only [Fin.ext_iff]
  have h1 : ∀ i : Fin n, i.val = 1 ↔ i = ⟨1, by omega⟩ := by
    intro i
    simp only [Fin.ext_iff]
  ext k l
  fin_cases k <;> fin_cases l
  all_goals simp only [Matrix.mul_apply, transpose_apply, X2, Matrix.diagonal_apply]
  · simp
  · simp [h0, h1, Finset.sum_sub_distrib]
  · simp [h0, h1, Finset.sum_sub_distrib]
  · change (∑ i : Fin n,
        ((if i.val = 0 then (n : ℝ) else 0) -
          (if i.val = 1 then (n : ℝ) else 0)) *
        ((if i.val = 0 then (n : ℝ) else 0) -
          (if i.val = 1 then (n : ℝ) else 0))) = 2 * (n : ℝ) ^ 2
    have hsq : ∀ i : Fin n,
        ((if i.val = 0 then (n : ℝ) else 0) -
          (if i.val = 1 then (n : ℝ) else 0)) *
        ((if i.val = 0 then (n : ℝ) else 0) -
          (if i.val = 1 then (n : ℝ) else 0)) =
        (if i.val = 0 then (n : ℝ) ^ 2 else 0) +
          (if i.val = 1 then (n : ℝ) ^ 2 else 0) := by
      intro i
      split_ifs <;> simp_all <;> ring
    simp only [hsq, Finset.sum_add_distrib]
    simp [h0, h1]
    ring

private theorem X2_isUnit : ∀ᶠ n in atTop, IsUnit ((X2 n)ᵀ * X2 n) := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [X2_gram n hn, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp [diagonal, isUnit_iff_ne_zero, hnR]

private theorem X2_inv_matrix (n : ℕ) (hn : 2 ≤ n) :
    ((X2 n)ᵀ * X2 n)⁻¹ =
      diagonal (fun k : Fin 2 => if k = 0 then (n : ℝ)⁻¹ else (2 * (n : ℝ) ^ 2)⁻¹) := by
  rw [X2_gram n hn]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext k l
  fin_cases k <;> fin_cases l <;> simp [hnR]
  field_simp

private theorem X2_inv (n : ℕ) (hn : 2 ≤ n) (k : Fin 2) :
    ((X2 n)ᵀ * X2 n)⁻¹ k k = if k = 0 then (n : ℝ)⁻¹ else (2 * (n : ℝ) ^ 2)⁻¹ := by
  rw [X2_inv_matrix n hn, Matrix.diagonal_apply_eq]

private theorem X2_gram_inv_tendsto (k : Fin 2) :
    Tendsto (fun n => ((X2 n)ᵀ * X2 n)⁻¹ k k) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have heq : (fun n => ((X2 n)ᵀ * X2 n)⁻¹ k k) =ᶠ[atTop]
      (fun n => if k = 0 then (n : ℝ)⁻¹ else (2 * (n : ℝ) ^ 2)⁻¹) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact X2_inv n hn k
  apply Tendsto.congr' heq.symm
  fin_cases k
  · simpa using h
  · simpa [_root_.mul_inv_rev, inv_pow] using (h.pow 2).mul_const (2 : ℝ)⁻¹


private theorem X2_centered_slope (n : ℕ) (hn : 2 ≤ n) (v : Fin n → ℝ) :
    ((((X2 n)ᵀ * X2 n)⁻¹ * (X2 n)ᵀ) *ᵥ
      (fun i => v i - 𝔼 i', v i')) 1 =
        (v ⟨0, by omega⟩ - v ⟨1, by omega⟩) / (2 * (n : ℝ)) := by
  rw [X2_inv_matrix n hn, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, transpose_apply, X2]
  have h0 : ∀ i : Fin n, i.val = 0 ↔ i = ⟨0, by omega⟩ := by
    intro i
    simp only [Fin.ext_iff]
  have h1 : ∀ i : Fin n, i.val = 1 ↔ i = ⟨1, by omega⟩ := by
    intro i
    simp only [Fin.ext_iff]
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, sub_mul,
    Finset.sum_sub_distrib, ite_mul, zero_mul]
  simp only [h0, h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp
  ring

private theorem X2_centered_nonzero :
    ((((X2 2)ᵀ * X2 2)⁻¹ * (X2 2)ᵀ) *ᵥ
      (fun i => (if i = 0 then (1 : ℝ) else -1) -
        𝔼 i' : Fin 2, if i' = 0 then (1 : ℝ) else -1)) 1 ≠ 0 := by
  rw [X2_centered_slope 2 (by omega)]
  norm_num

/-- Consistency with two taxa on an intercept-plus-covariate design, assuming independence,
square-integrability, zero mean and a uniform variance bound for the errors of taxon `1`.
The centered slope error need not vanish. -/
private theorem tendstoInMeasure_X2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : (n : ℕ) → Fin n → ℝ) (c : Fin 2 → ℝ)
    (b : Fin 2 → Fin 2 → ℝ) (e : (n : ℕ) → Ω → Fin n → Fin 2 → ℝ)
    (hindep : ∀ n, iIndepFun (fun i ω => e n ω i 1) μ)
    (hL2 : ∀ n i, MemLp (fun ω => e n ω i 1) 2 μ)
    (hmean : ∀ n i, ∫ ω, e n ω i 1 ∂μ = 0) (C : ℝ)
    (hvar : ∀ n i, variance (fun ω => e n ω i 1) μ ≤ C) :
    TendstoInMeasure μ
      (fun n ω => prelimBeta (X2 n) (sampleCenter (logCount (X2 n) (s n) c b (e n ω))) 1 -
        (centeredCoef (X2 n) 0 b 1 + commonShift (X2 n) (meanCenter (s n))))
      atTop (fun _ => 0) :=
  tendstoInMeasure_prelimBeta_sub X2 0 X2_intercept X2_isUnit X2_gram_inv_tendsto s c b e 1
    hindep hL2 hmean C hvar

end DomainsTest.Biology.Omics.PreliminaryLogLinearBiasTendstoInMeasurePrelimBetaSub
