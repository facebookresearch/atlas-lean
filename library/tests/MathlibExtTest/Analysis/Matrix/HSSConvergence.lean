/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.HSSConvergence
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Finset
open scoped ComplexOrder ENNReal

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private abbrev H : M := diagonal ![1, 4]
private abbrev S : M := !![0, 1; -1, 0]

private lemma pos : H.PosDef := by
  apply PosDef.diagonal; intro i; fin_cases i <;> norm_num

private lemma skew : Sᴴ = -S := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [S]

-- For this noncommuting split the bound is minimized at 2, but the actual spectral radius
-- is smaller at 1: the first shift yields a nilpotent error matrix, the second does not.
example :
    let B := pos.isHermitian.hssBound
    (∀ a > 0, spectralRadius ℂ (hssIterationMatrix H S a) ≤ ENNReal.ofReal (B a) ∧ B a < 1) ∧
    (B 2 = 1 / 3 ∧ ∀ a > 0, B 2 ≤ B a) ∧
    spectralRadius ℂ (hssIterationMatrix H S 1) = 0 ∧
      0 < spectralRadius ℂ (hssIterationMatrix H S 2) := by
  intro B
  have spec (x : ℝ) : x ∈ Set.range pos.isHermitian.eigenvalues ↔ x = 1 ∨ x = 4 := by
    rw [← pos.isHermitian.spectrum_real_eq_range_eigenvalues, ← spectrum.algebraMap_mem_iff ℂ,
      spectrum_diagonal]
    constructor
    · rintro ⟨i, eq⟩; fin_cases i <;> norm_num [Complex.ext_iff] at eq <;> tauto
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
  let v := pos.isHermitian.eigenvalues
  have cases (i) : v i = 1 ∨ v i = 4 := (spec _).mp ⟨i, rfl⟩
  obtain ⟨p, hp⟩ := (spec 1).mpr (Or.inl rfl)
  obtain ⟨q, hq⟩ := (spec 4).mpr (Or.inr rfl)
  have lo : univ.inf' univ_nonempty v = 1 := by
    apply le_antisymm ((inf'_le _ (mem_univ p)).trans_eq hp)
    apply le_inf'; intro i _; change 1 ≤ v i; rcases cases i with e | e <;> norm_num [e]
  have hi : univ.sup' univ_nonempty v = 4 := by
    apply le_antisymm _ (hq.symm.trans_le (le_sup' v (mem_univ q)))
    apply sup'_le; intro i _; change v i ≤ 4; rcases cases i with e | e <;> norm_num [e]
  have opt := pos.hssBound_minimum
  dsimp only at opt
  simp only [show univ.inf' univ_nonempty pos.isHermitian.eigenvalues = 1 from lo,
    show univ.sup' univ_nonempty pos.isHermitian.eigenvalues = 4 from hi, one_mul] at opt
  have root : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [root] at opt
  norm_num at opt
  refine ⟨fun a ha ↦ pos.spectralRadius_hss_le S skew ha, opt, ?_, ?_⟩
  · let T : M := !![3 / 10, 3 / 10; -3 / 10, -3 / 10]
    have p : ((1 : M) + S)⁻¹ = !![1 / 2, -1 / 2; 1 / 2, 1 / 2] := by
      apply inv_eq_right_inv; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [S, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    have h : ((1 : M) + H)⁻¹ = diagonal ![1 / 2, 1 / 5] := by
      apply inv_eq_right_inv; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [H, Matrix.mul_apply, diagonal_apply, Matrix.one_apply, Fin.sum_univ_two]
    have eq : hssIterationMatrix H S 1 = T := by
      simp only [hssIterationMatrix, Complex.ofReal_one, one_smul, p, h]; ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        norm_num [T, H, S, Matrix.mul_apply, diagonal_apply, Matrix.one_apply, Fin.sum_univ_two]
    have z : T ^ 2 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [T, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
    have r := spectrum.spectralRadius_pow_le (𝕜 := ℂ) T 2 (by decide)
    rw [z, spectrum.spectralRadius_zero, nonpos_iff_eq_zero, pow_eq_zero_iff (by decide)] at r
    rwa [eq]
  · let D : M := diagonal ![1 / 3, -1 / 3]
    let A : M := (2 : ℂ) • 1
    have p : (A + S)⁻¹ = !![2 / 5, -1 / 5; 1 / 5, 2 / 5] := by
      apply inv_eq_right_inv; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [S, A, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two]
    have h : (A + H)⁻¹ = diagonal ![1 / 3, 1 / 6] := by
      apply inv_eq_right_inv; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [H, A, Matrix.mul_apply, Matrix.smul_apply, diagonal_apply, Matrix.one_apply,
          Fin.sum_univ_two]
    have eq : hssIterationMatrix H S 2 = D := by
      change (A + S)⁻¹ * (A - H) * (A + H)⁻¹ * (A - S) = D; rw [p, h]; ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        norm_num [D, A, H, S, Matrix.mul_apply, Matrix.smul_apply, diagonal_apply, Matrix.one_apply,
          Fin.sum_univ_two]
    have mem : (1 / 3 : ℂ) ∈ spectrum ℂ D := by rw [spectrum_diagonal]; exact ⟨0, rfl⟩
    rw [eq, spectralRadius_eq_of_unital]
    apply lt_of_lt_of_le _ (le_iSup₂ (α := ℝ≥0∞) (1 / 3 : ℂ) mem)
    exact ENNReal.coe_pos.mpr (nnNorm_pos.mpr (by norm_num))
