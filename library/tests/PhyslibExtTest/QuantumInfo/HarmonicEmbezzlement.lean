/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.HarmonicEmbezzlement
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

noncomputable section

open HarmonicEmbezzlement Matrix Complex Finset
open scoped Matrix Kronecker ComplexConjugate

namespace HarmonicEmbezzlementExamples

/-- A rank-two target with a relative phase, not a real Schmidt-diagonal matrix. -/
private def target : Matrix (Fin 2) (Fin 2) ℂ := !![0, 3/5; 4*I/5, 0]

private lemma normalized_target : innerAmplitude target target = 1 := by
  norm_num [innerAmplitude, target, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Complex.star_def, Complex.ext_iff, map_ofNat]

-- A zero diagonal does not prevent the uniform guarantee from applying. With n=4, m=2
-- the unsquared bound is H₂/H₄ = 18/25; it is not the squared-fidelity bound.
example : ∃ U V : Matrix.unitaryGroup (Fin 4 × Fin 2) ℂ,
    18/25 ≤ ‖innerAmplitude (harmonicCatalyst 4 ⊗ₖ target)
      (localAction U V (blankInput 4 2))‖ := by
  have h := universal_bound 4 2 target normalized_target
  have he : (harmonic (4 / 2) : ℝ) / (harmonic 4 : ℝ) = 18/25 := by
    norm_num [harmonic, Finset.sum_range_succ]
  rw [he] at h; exact h

-- For two catalyst labels the two Schmidt probabilities are 2/3 and 1/3, rather than equal.
example : (harmonicCatalyst 2 0 0)^2 = (2/3 : ℂ) ∧
    (harmonicCatalyst 2 1 1)^2 = (1/3 : ℂ) := by
  have hh : (harmonic 2 : ℝ) = 3/2 := by norm_num [harmonic, Finset.sum_range_succ]
  have key (i : Fin 2) : (harmonicCatalyst 2 i i)^2 =
      (((i.val : ℝ)+1)⁻¹ / (3/2) : ℝ) := by
    simp only [harmonicCatalyst, Matrix.diagonal_apply_eq, hh, ← Complex.ofReal_pow]
    rw [Real.sq_sqrt (by positivity)]
  rw [key, key]; norm_num

/-- Local phase on the first target label. -/
private def phase : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![Complex.I, 1], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i; fin_cases i <;>
      norm_num [Complex.star_def]⟩

-- A physical phase on Bob's side multiplies the off-diagonal amplitude by +i, not −i.
example : localAction 1 phase target 1 0 = -(4/5 : ℂ) := by
  norm_num [localAction, phase, target, Matrix.mul_apply, Matrix.diagonal_apply,
    Fin.sum_univ_two, Complex.ext_iff]

-- Padded Schmidt lists can have a zero coefficient. The same permutation on both sides works.
example : ∃ π : Equiv.Perm (Fin 2 × Fin 2), let P := π.permMatrix ℂ
    2/3 ≤ ‖innerAmplitude (harmonicCatalyst 2 ⊗ₖ Matrix.diagonal ![(1 : ℂ), 0])
      (P * blankInput 2 2 * Pᵀ)‖ := by
  have hn : (∑ i : Fin 2, (![1,0] i : ℝ)^2) = 1 := by norm_num [Fin.sum_univ_two]
  have h := schmidt_permutation 2 2 ![1,0] (by intro i; fin_cases i <;> norm_num) hn
  have he : (harmonic (2 / 2) : ℝ) / (harmonic 2 : ℝ) = 2/3 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hv : (fun i : Fin 2 ↦ ((![1,0] i : ℝ) : ℂ)) = ![(1 : ℂ), 0] := by
    funext i; fin_cases i <;> norm_num
  rw [he, hv] at h; exact h

-- Swapping catalyst and target labels on both sides of a two-by-two blank input moves
-- the second nonzero Schmidt coefficient to (0,1), not to (1,0).
example : let P := Equiv.Perm.permMatrix ℂ (Equiv.prodComm (Fin 2) (Fin 2))
    let B := P * blankInput 2 2 * Pᵀ
    B (0,1) (0,1) = harmonicCatalyst 2 1 1 ∧ B (1,0) (1,0) = 0 := by
  intro P B
  have he (i j : Fin 2 × Fin 2) : B i j = blankInput 2 2 i.swap j.swap := by
    change (P * blankInput 2 2 * Pᵀ) i j = _
    rw [Matrix.mul_apply, Finset.sum_eq_single j.swap]
    · simp [P, Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, ite_mul]
    · intro k _ hk; simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Ne.symm hk]
    · simp
  rw [he, he]; simp [blankInput]

end HarmonicEmbezzlementExamples
