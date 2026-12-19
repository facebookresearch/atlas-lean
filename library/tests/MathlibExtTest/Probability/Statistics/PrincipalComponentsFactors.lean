/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.PrincipalComponentsFactors
public import MathlibExt.Analysis.InnerProductSpace.WeylEigenvalueSum
import Mathlib.Tactic

/-!
# Tests for the principal-components estimator of the factors

* The matrix `F̄'F̄ / T` under the square root is positive semidefinite, and the rescaled
  estimator satisfies `F̂'F̂ / T = (F̄'F̄ / T)²`.
* With `X = (2 0; 0 1)`, so that `X'X = diag(4, 1)`, the loadings `√2 e₀` are principal-components
  loadings for `k = 1`, the estimator is `F̂ = (√2, 0)'`, and `V(1, F̂) = 1/4`.
* With the rank-one matrix `X = (1 0; 1 0)`, so that `X'X = diag(2, 0)`, the loadings `√2 e₀` are
  principal-components loadings for `k = 1`, the estimator is `F̂ = (1/2, 1/2)'`, with the square
  root `√(1/2)` of `F̄'F̄ / T = 1/2`, and `V(1, F̂) = 0`.
* Principal-components loadings with one column exist for every real `3 × 2` matrix.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder

namespace MathlibExtTest.Probability.Statistics.PrincipalComponentsFactors

open MathlibExt.Probability.Statistics.PrincipalComponentsFactors

variable {T N k : ℕ}

/-- The matrix under the square root is positive semidefinite. -/
theorem posSemidef_gram (X : Matrix (Fin T) (Fin N) ℝ) (Λ : Matrix (Fin N) (Fin k) ℝ) :
    ((T : ℝ)⁻¹ • ((pcFactorBar X Λ)ᵀ * pcFactorBar X Λ)).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (pcFactorBar X Λ)
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.smul (inv_nonneg.mpr (Nat.cast_nonneg T))

/-- The rescaled estimator satisfies `F̂'F̂ / T = (F̄'F̄ / T)²`. -/
theorem gram_pcFactorEstimator (X : Matrix (Fin T) (Fin N) ℝ) (Λ : Matrix (Fin N) (Fin k) ℝ) :
    (T : ℝ)⁻¹ • ((pcFactorEstimator X Λ)ᵀ * pcFactorEstimator X Λ) =
      ((T : ℝ)⁻¹ • ((pcFactorBar X Λ)ᵀ * pcFactorBar X Λ)) ^ 2 := by
  set M := (T : ℝ)⁻¹ • ((pcFactorBar X Λ)ᵀ * pcFactorBar X Λ) with hM
  have hpsd : M.PosSemidef := posSemidef_gram X Λ
  have hS : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hpsd.nonneg
  have hSt : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    have h := (CFC.sqrt_nonneg M).posSemidef.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  unfold pcFactorEstimator
  rw [← hM, transpose_mul, hSt]
  calc (T : ℝ)⁻¹ • (CFC.sqrt M * (pcFactorBar X Λ)ᵀ * (pcFactorBar X Λ * CFC.sqrt M))
      = (T : ℝ)⁻¹ • (CFC.sqrt M * ((pcFactorBar X Λ)ᵀ * pcFactorBar X Λ) * CFC.sqrt M) := by
        simp only [Matrix.mul_assoc]
    _ = CFC.sqrt M * M * CFC.sqrt M := by
        rw [hM, Matrix.mul_smul, Matrix.smul_mul]
    _ = CFC.sqrt M * (CFC.sqrt M * CFC.sqrt M) * CFC.sqrt M := by
        rw [hS]
    _ = (CFC.sqrt M * CFC.sqrt M) * (CFC.sqrt M * CFC.sqrt M) := by
        simp only [Matrix.mul_assoc]
    _ = M ^ 2 := by
        rw [hS, sq]

/-! ### `X'X = diag(4, 1)` -/

/-- The data matrix `X = (2 0; 0 1)`, for `T = N = 2`. -/
noncomputable def X₁ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]

/-- The loadings `√2 e₀`. -/
noncomputable def Λ₁ : Matrix (Fin 2) (Fin 1) ℝ := !![√2; 0]

theorem gram_X₁ : X₁ᵀ * X₁ = Matrix.diagonal (fun i => ((![4, 1] : Fin 2 → ℝ) i : ℝ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [X₁, Matrix.mul_apply, Fin.sum_univ_two]

theorem eigenvalues₀_X₁ :
    (isHermitian_transpose_mul_self X₁).eigenvalues₀ 0 = 4 := by
  have hd : Antitone (![4, 1] : Fin 2 → ℝ) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  rw [Matrix.IsHermitian.eigenvalues₀_congr gram_X₁ _
      (Matrix.isHermitian_diagonal_of_self_adjoint _ (by funext j; simp)),
    Matrix.IsHermitian.eigenvalues₀_diagonal_of_antitone (𝕜 := ℝ) hd]
  rfl

/-- `√2 e₀` is a matrix of principal-components loadings of `X₁` with one column. -/
theorem isPCLoadings_X₁ : IsPCLoadings X₁ Λ₁ := by
  refine ⟨by norm_num, ?_, fun j => ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [Λ₁, Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases j
    have h0 : (Fin.cast (Fintype.card_fin 2).symm (Fin.castLE (by norm_num : 1 ≤ 2) (0 : Fin 1))) =
        (0 : Fin (Fintype.card (Fin 2))) := rfl
    simp only [Fin.zero_eta, h0, eigenvalues₀_X₁]
    ext i
    fin_cases i <;> simp [X₁, Λ₁, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    ring

theorem pcFactorEstimator_X₁ : pcFactorEstimator X₁ Λ₁ = !![√2; 0] := by
  have hbar : pcFactorBar X₁ Λ₁ = !![√2; 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pcFactorBar, X₁, Λ₁]
  have hone : ((2 : ℕ) : ℝ)⁻¹ • ((pcFactorBar X₁ Λ₁)ᵀ * pcFactorBar X₁ Λ₁) = 1 := by
    rw [hbar]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  unfold pcFactorEstimator
  rw [hone, CFC.sqrt_one, Matrix.mul_one, hbar]

/-- With `F̂ = (√2, 0)'`, the average squared residual of `X₁` is `1/4`: the first column of `X₁`
is fitted exactly, and the second leaves the residual `1` at the second date. -/
theorem avgSqResidual_X₁ : avgSqResidual X₁ (pcFactorEstimator X₁ Λ₁) = 1 / 4 := by
  rw [pcFactorEstimator_X₁]
  refine (isLeast_avgSqResidual X₁ !![√2; 0]).unique ⟨⟨!![√2; 0], ?_⟩, ?_⟩
  · simp [X₁, Fin.sum_univ_two]
    norm_num
  · rintro _ ⟨Λ, rfl⟩
    simp only [X₁, Fin.sum_univ_two, Fin.sum_univ_one]
    simp
    nlinarith [sq_nonneg (2 - Λ 0 0 * √2), sq_nonneg (Λ 1 0 * √2)]

/-! ### The rank-one matrix `X = (1 0; 1 0)` -/

/-- The rank-one data matrix `X = (1 0; 1 0)`, for `T = N = 2`. -/
noncomputable def X₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 0]

theorem gram_X₂ : X₂ᵀ * X₂ = Matrix.diagonal (fun i => ((![2, 0] : Fin 2 → ℝ) i : ℝ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [X₂, Matrix.mul_apply, Fin.sum_univ_two]

theorem eigenvalues₀_X₂ :
    (isHermitian_transpose_mul_self X₂).eigenvalues₀ 0 = 2 := by
  have hd : Antitone (![2, 0] : Fin 2 → ℝ) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  rw [Matrix.IsHermitian.eigenvalues₀_congr gram_X₂ _
      (Matrix.isHermitian_diagonal_of_self_adjoint _ (by funext j; simp)),
    Matrix.IsHermitian.eigenvalues₀_diagonal_of_antitone (𝕜 := ℝ) hd]
  rfl

/-- `√2 e₀` is a matrix of principal-components loadings of the rank-one matrix `X₂`. -/
theorem isPCLoadings_X₂ : IsPCLoadings X₂ Λ₁ := by
  refine ⟨by norm_num, ?_, fun j => ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [Λ₁, Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases j
    have h0 : (Fin.cast (Fintype.card_fin 2).symm (Fin.castLE (by norm_num : 1 ≤ 2) (0 : Fin 1))) =
        (0 : Fin (Fintype.card (Fin 2))) := rfl
    simp only [Fin.zero_eta, h0, eigenvalues₀_X₂]
    ext i
    fin_cases i <;> simp [X₂, Λ₁, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    ring

theorem pcFactorEstimator_X₂ : pcFactorEstimator X₂ Λ₁ = !![1 / 2; 1 / 2] := by
  have hbar : pcFactorBar X₂ Λ₁ = !![√2 / 2; √2 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pcFactorBar, X₂, Λ₁] <;> ring
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hhalf : ((2 : ℕ) : ℝ)⁻¹ • ((pcFactorBar X₂ Λ₁)ᵀ * pcFactorBar X₂ Λ₁) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hbar]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    nlinarith [h2]
  have hsqrt : CFC.sqrt ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      √(1 / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have h0 : (0 : Matrix (Fin 1) (Fin 1) ℝ) ≤ (1 / 2 : ℝ) • 1 :=
      (PosSemidef.one.smul (by norm_num)).nonneg
    have h1 : (0 : Matrix (Fin 1) (Fin 1) ℝ) ≤ √(1 / 2) • 1 :=
      (PosSemidef.one.smul (Real.sqrt_nonneg _)).nonneg
    rw [CFC.sqrt_eq_iff _ _ h0 h1, smul_mul_smul_comm, Matrix.mul_one,
      Real.mul_self_sqrt (by norm_num)]
  have hs : (√2 : ℝ) ≠ 0 := by positivity
  unfold pcFactorEstimator
  rw [hhalf, hsqrt, Matrix.mul_smul, Matrix.mul_one, hbar]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

/-- With `F̂ = (1/2, 1/2)'`, the rank-one matrix `X₂` is fitted exactly: `V(1, F̂) = 0`. -/
theorem avgSqResidual_X₂ : avgSqResidual X₂ (pcFactorEstimator X₂ Λ₁) = 0 := by
  rw [pcFactorEstimator_X₂]
  refine (isLeast_avgSqResidual X₂ !![1 / 2; 1 / 2]).unique ⟨⟨!![2; 0], ?_⟩, ?_⟩
  · simp [X₂, Fin.sum_univ_two]
  · rintro _ ⟨Λ, rfl⟩
    positivity

/-! ### Existence -/

/-- Principal-components loadings with one column exist for every real `3 × 2` matrix. -/
example (X : Matrix (Fin 3) (Fin 2) ℝ) : ∃ Λ : Matrix (Fin 2) (Fin 1) ℝ, IsPCLoadings X Λ :=
  exists_isPCLoadings X (by norm_num)

#print axioms exists_isPCLoadings
#print axioms isLeast_avgSqResidual

end MathlibExtTest.Probability.Statistics.PrincipalComponentsFactors
