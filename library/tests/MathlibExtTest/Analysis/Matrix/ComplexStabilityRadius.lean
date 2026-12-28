/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.ComplexStabilityRadius
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Complex
open scoped Matrix.Norms.L2Operator

private abbrev M₁ := Matrix (Fin 1) (Fin 1) ℂ

private lemma scalar_eq (A : M₁) : A = diagonal (fun _ ↦ A 0 0) := by
  ext i j; fin_cases i; fin_cases j; simp

private lemma scalar_spec (A : M₁) {z : ℂ} : z ∈ spectrum ℂ A ↔ z = A 0 0 := by
  conv_lhs => rw [scalar_eq A, spectrum_diagonal]
  simp

private lemma scalar_norm (A : M₁) : ‖A‖ = ‖A 0 0‖ := by
  conv_lhs => rw [scalar_eq A, l2_opNorm_diagonal]
  simp

-- The minimizing frequency need not be zero: for the scalar -2+3i it is 3, and the
-- optimal complex perturbation has norm 2. Force the theorem's own witness to give these values.
example :
    let A : M₁ := diagonal (fun _ ↦ -2 + 3 * I)
    ∃ E : M₁, E.rank = 1 ∧ 3 * I ∈ spectrum ℂ (A + E) ∧ ‖E‖ = 2 ∧
      ((3 * I) • 1 - A).toEuclideanLin.singularValues 0 = 2 := by
  intro A
  have hs (z : ℂ) (hz : z ∈ spectrum ℂ A) : z.re < 0 := by
    rw [(scalar_spec A).mp hz]; norm_num [A]
  obtain ⟨t, E, rank, mem, eq, _, best⟩ := exists_rank_one_complex_stability_radius (n := 0) A hs
  let D : M₁ := diagonal (fun _ ↦ 2)
  have hit : 3 * I ∈ spectrum ℂ (A + D) := (scalar_spec _).mpr (by simp [A, D])
  have ub := best D ⟨3 * I, hit, by norm_num⟩
  rw [scalar_norm E, scalar_norm D] at ub
  have val : E 0 0 = (t : ℂ) * I - (-2 + 3 * I) := by
    have e := (scalar_spec _).mp mem; simp [A, Matrix.add_apply] at e; linear_combination -e
  have re : (E 0 0).re = 2 := by rw [val]; norm_num
  have im : (E 0 0).im = t - 3 := by rw [val]; norm_num
  have sn := Complex.sq_norm_sub_sq_re (E 0 0); rw [re, im] at sn
  have bound : ‖E 0 0‖ ≤ 2 := by simpa [D] using ub
  have t3 : t = 3 := by nlinarith [sq_nonneg (t - 3), norm_nonneg (E 0 0)]
  have en : ‖E‖ = 2 := by
    rw [scalar_norm]; apply le_antisymm bound
    simpa [re] using Complex.re_le_norm (E 0 0)
  subst t; exact ⟨E, rank, by simpa using mem, en, by simpa using eq.symm.trans en⟩

-- A defective matrix with spectral abscissa -1 can be destabilized for at most 1/4.
-- This checks the operator norm (not an entrywise surrogate) and a nondiagonal perturbation.
example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![-1, 4; 0, -1]
    ∃ (t : ℝ) (E : Matrix (Fin 2) (Fin 2) ℂ), E.rank = 1 ∧
      (t : ℂ) * I ∈ spectrum ℂ (A + E) ∧ ‖E‖ ≤ 1 / 4 := by
  intro A
  have hs (z : ℂ) (hz : z ∈ spectrum ℂ A) : z.re < 0 := by
    rw [mem_spectrum_iff_not_isUnit_eval_charpoly, eval_charpoly] at hz
    simp [A, det_fin_two, scalar_apply] at hz
    have e : z = -1 := by linear_combination hz
    rw [e]; norm_num
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1 / 4, 0]
  have hit : 0 ∈ spectrum ℂ (A + D) := by
    rw [mem_spectrum_iff_not_isUnit_eval_charpoly, eval_charpoly]
    norm_num [A, D, det_fin_two, scalar_apply, Matrix.add_apply]
  have gram : Dᴴ * D = diagonal (![1 / 16, 0] : Fin 2 → ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [D, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, map_ofNat]
  have bound : ‖D‖ * ‖D‖ ≤ 1 / 16 := by
    rw [← l2_opNorm_conjTranspose_mul_self, gram, l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr; intro i
    fin_cases i <;> norm_num [norm_div]
  obtain ⟨t, E, rank, mem, _, _, best⟩ := exists_rank_one_complex_stability_radius (n := 1) A hs
  exact ⟨t, E, rank, mem,(best D ⟨0, hit, by simp⟩).trans (by nlinarith [norm_nonneg D])⟩
