/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.Algebraic.StrassenSpectralDuality
import Mathlib.Tactic.NormNum

/-! # Tests for the matrix multiplication finite tensor, the entanglement polytope and the
quantum functionals -/

open scoped NNReal
open Cslib.Complexity.Algebraic.AsymptoticSpectrum
open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent

-- The finite tensor `⟨2, 2, 2⟩` over `ℚ` has three factors of dimension `4`.
example : (matrixMultiplicationFiniteTensor ℚ 2 2 2).leftDim = 4 ∧
    (matrixMultiplicationFiniteTensor ℚ 2 2 2).middleDim = 4 ∧
    (matrixMultiplicationFiniteTensor ℚ 2 2 2).rightDim = 4 := by
  simp [matrixMultiplicationFiniteTensor_def]

-- The entanglement polytope of the diagonal tensor `⟨0⟩` over `ℂ` is empty.
example : entanglementPolytope (diagonalTensor ℂ 0) = ∅ := by
  ext r
  rw [mem_entanglementPolytope_iff]
  simp [diagonalTensor]
  exact Set.notMem_empty r

-- For all weights `θ`, the quantum functional vanishes at the diagonal tensor `⟨0⟩` over `ℂ`.
example (θ : Fin 3 → ℝ) : quantumFunctional θ (diagonalTensor ℂ 0) = 0 := by
  simp [quantumFunctional_def, diagonalTensor]

-- The eigenvalue of a Hermitian `1 × 1` complex matrix is the real part of its entry.
private theorem eig1 (A : Matrix (Fin 1) (Fin 1) ℂ) (hA : A.IsHermitian)
    (j : Fin (Fintype.card (Fin 1))) :
    hA.eigenvalues₀ j = (A 0 0).re := by
  have h := hA.trace_eq_sum_eigenvalues
  simp only [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply] at h
  have hj : j = (Fintype.equivOfCardEq (Fintype.card_fin _)).symm (0 : Fin 1) := by
    apply Fin.ext
    have h1 := j.isLt
    have h2 := ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 1)))).symm
      (0 : Fin 1)).isLt
    simp only [Fintype.card_fin] at h1 h2
    omega
  rw [h, hj]
  simp [Matrix.IsHermitian.eigenvalues]

-- The eigenvalue of `M Mᴴ` for a one-row complex matrix `M` of squared norm `1` is `1`.
private theorem gram1 {m : Type} [Fintype m] (M : Matrix (Fin 1) m ℂ) (hM : ∑ x, ‖M 0 x‖ ^ 2 = 1)
    (j : Fin (Fintype.card (Fin 1))) :
    (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues₀ j = 1 := by
  rw [eig1, Matrix.mul_apply, ← hM, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

-- The three marginal spectra of a `1 × 1 × 1` complex array of squared norm `1` are `(1)`.
private theorem key1 (ψ : Fin 1 → Fin 1 → Fin 1 → ℂ) (hnorm : ∑ i, ∑ j, ∑ k, ‖ψ i j k‖ ^ 2 = 1) :
    ((Matrix.isHermitian_mul_conjTranspose_self
        (Matrix.of fun i (jk : Fin 1 × Fin 1) ↦ ψ i jk.1 jk.2)).eigenvalues₀,
      (Matrix.isHermitian_mul_conjTranspose_self
        (Matrix.of fun j (ik : Fin 1 × Fin 1) ↦ ψ ik.1 j ik.2)).eigenvalues₀,
      (Matrix.isHermitian_mul_conjTranspose_self
        (Matrix.of fun k (ij : Fin 1 × Fin 1) ↦ ψ ij.1 ij.2 k)).eigenvalues₀) =
      ((fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1)) := by
  simp only [Fin.sum_univ_one] at hnorm
  refine Prod.ext (funext fun j => gram1 _ ?_ j) (Prod.ext (funext fun j => gram1 _ ?_ j)
    (funext fun j => gram1 _ ?_ j)) <;>
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Matrix.of_apply]
    exact hnorm

-- For all weights `θ`, the quantum functional takes the value `1` at the diagonal tensor `⟨1⟩`
-- over `ℂ`.
example (θ : Fin 3 → ℝ) : quantumFunctional θ (diagonalTensor ℂ 1) = 1 := by
  have hval : (diagonalTensor ℂ 1).value ≠ 0 := by
    intro h
    have h1 := diagonalTensor_coeff ℂ 1 0 0 0
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have key : ∀ r ∈ entanglementPolytope (diagonalTensor ℂ 1),
      r = (fun _ => 1, fun _ => 1, fun _ => 1) := by
    intro r hr
    obtain ⟨ψ, -, hnorm, rfl⟩ := (mem_entanglementPolytope_iff _ r).1 hr
    exact key1 ψ hnorm
  have hne : ∃ r, r ∈ entanglementPolytope (diagonalTensor ℂ 1) := by
    refine ⟨_, (mem_entanglementPolytope_iff _ _).2
      ⟨trilinearTensorCoefficients ℂ _ _ _ (diagonalTensor ℂ 1).value,
        subset_closure ⟨LinearEquiv.refl ℂ _, LinearEquiv.refl ℂ _, LinearEquiv.refl ℂ _,
          by simp⟩, ?_, rfl⟩⟩
    change ∑ i : Fin 1, ∑ j : Fin 1, ∑ k : Fin 1,
      ‖trilinearTensorCoefficients ℂ _ _ _ (diagonalTensor ℂ 1).value i j k‖ ^ 2 = 1
    simp [diagonalTensor_coeff]
  obtain ⟨r0, hr0⟩ := hne
  have himg : (fun μ ↦ θ 0 * ((∑ i, Real.negMulLog (μ.1 i)) / Real.log 2) +
      θ 1 * ((∑ i, Real.negMulLog (μ.2.1 i)) / Real.log 2) +
      θ 2 * ((∑ i, Real.negMulLog (μ.2.2 i)) / Real.log 2)) ''
        entanglementPolytope (diagonalTensor ℂ 1) = {0} := by
    ext x
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      rw [key μ hμ]
      simp
    · rintro rfl
      exact ⟨r0, hr0, by rw [key r0 hr0]; simp⟩
  rw [quantumFunctional_def]
  simp only [hval, ite_false]
  rw [himg, csSup_singleton]
  simp
