/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.SchurContractionSingularValues
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Sharp sorted-diagonal bounds for a weighted swap

For the Gram matrix of the row $(1,4,2)$, swapping the first two coordinates gives an
entrywise product equal to four times that swap. Its third singular value attains the
bound for two different index pairs. Using the original diagonal order gives a false bound.
-/

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Matrix.SchurContraction.Examples

private abbrev F := Fin 3
private abbrev M := Matrix F F ℂ
private def X : Matrix (Fin 1) F ℂ := !![1, 4, 2]
private noncomputable def S : M := Xᴴ * X
private def A : M := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
private noncomputable abbrev T := S.hadamard A
private noncomputable abbrev d (i : F) := (S i i).re

private lemma diag_values : d = ![1, 16, 4] := by
  funext i; fin_cases i <;> norm_num [d, S, X, Matrix.mul_apply, conjTranspose_apply]

private lemma sorted_values : d ∘ Tuple.sortDesc d = ![16, 4, 1] := by
  let ρ := (Equiv.swap (0 : F) 1).trans (Equiv.swap 0 2)
  have e : d ∘ ρ = ![16, 4, 1] := by
    funext i; fin_cases i <;> norm_num [diag_values, ρ, Equiv.swap_apply_def, Function.comp_def]
  have h : Antitone (d ∘ ρ) := by
    rw [e]; intro i j ij; fin_cases i <;> fin_cases j <;> norm_num at *
  exact (Tuple.unique_antitone (Tuple.antitone_sortDesc d) h).trans e

private lemma swap_unitary : A ∈ unitaryGroup F ℂ := by
  apply mem_unitaryGroup_iff'.mpr
  ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
    norm_num [A, star_eq_conjTranspose, conjTranspose_apply, Fin.sum_univ_succ, Matrix.one_apply]

private lemma schur_eq : T = (4 : ℂ) • A := by
  ext i j; rw [T, hadamard_apply, Matrix.smul_apply]; fin_cases i <;> fin_cases j <;>
    norm_num [S, X, A, Matrix.mul_apply, conjTranspose_apply]

private lemma third : T.toEuclideanLin.singularValues 2 = 4 := by
  let L := T.toEuclideanLin
  have gram : Tᴴ * T = (16 : ℂ) • (1 : M) := by
    rw [schur_eq, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h : Aᴴ * A = 1 := swap_unitary.1
    rw [h]; norm_num
  have op : LinearMap.adjoint L ∘ₗ L = (16 : ℂ) • LinearMap.id := by
    have e := congrArg (fun D : M ↦ D.toEuclideanLin) gram
    change T.toEuclideanLin.adjoint ∘ₗ T.toEuclideanLin = _
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    simpa only [toEuclideanLin, toLpLin_mul_same, map_smul, toLpLin_one] using e
  have dimE : Module.finrank ℂ (EuclideanSpace ℂ F) = 3 := finrank_euclideanSpace_fin
  obtain ⟨v, hv⟩ := (L.hasEigenvalue_adjoint_comp_self_sq_singularValues
    (show 2 < Module.finrank ℂ (EuclideanSpace ℂ F) by rw [dimE]; norm_num)).exists_hasEigenvector
  have e := hv.apply_eq_smul
  rw [op] at e
  change (16 : ℂ) • v = ((L.singularValues 2 : ℂ) ^ 2) • v at e
  have coef := (smul_eq_zero.mp (show ((16 : ℂ) - (L.singularValues 2 : ℂ) ^ 2) • v = 0 by
    rw [sub_smul, e, sub_self])).resolve_right hv.2
  have sq : (16 : ℝ) = (L.singularValues 2) ^ 2 := by exact_mod_cast sub_eq_zero.mp coef
  change L.singularValues 2 = 4; nlinarith [L.singularValues_nonneg 2]

example : T = (4 : ℂ) • A ∧ T.toEuclideanLin.singularValues 2 = 4 ∧
    (Real.sqrt ((d ∘ Tuple.sortDesc d) 1 * (d ∘ Tuple.sortDesc d) 1) = 4) ∧
    (Real.sqrt ((d ∘ Tuple.sortDesc d) 0 * (d ∘ Tuple.sortDesc d) 2) = 4) ∧
    ¬(T.toEuclideanLin.singularValues 2 ≤ Real.sqrt (d 0 * d 2)) := by
  rw [third, sorted_values, diag_values]; refine ⟨schur_eq, rfl, ?_, ?_, ?_⟩ <;> norm_num

example : T.toEuclideanLin.singularValues (1 + 1) ≤ Real.sqrt ((d ∘ Tuple.sortDesc d) 1 ^ 2) ∧
    T.toEuclideanLin.singularValues (0 + 2) ≤ Real.sqrt ((d ∘ Tuple.sortDesc d) 0 *
      (d ∘ Tuple.sortDesc d) 2) := by
  have hS : S.PosSemidef := posSemidef_conjTranspose_mul_self X
  have hA : ‖A‖ ≤ 1 := (CStarRing.norm_of_mem_unitary swap_unitary).le
  constructor
  · rw [sq]; exact singularValues_le_sorted_diagonal S A hS hA 1 1 (by norm_num)
  · exact singularValues_le_sorted_diagonal S A hS hA 0 2 (by norm_num)

end Matrix.SchurContraction.Examples
