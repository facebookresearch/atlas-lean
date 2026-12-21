/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PositiveDefiniteMaxVolumeCross
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A non-diagonal SPD matrix attaining the harmonic-mean bound -/

open Matrix Polynomial

namespace PositiveCrossTests

private abbrev A : Matrix (Fin 3) (Fin 3) ℝ := !![3, 1, 0; 1, 3, 0; 0, 0, 1]
private abbrev e : Fin 1 ↪ Fin 3 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
@[simp] private lemma e_apply (i : Fin 1) : e i = 0 := rfl

private lemma pd : A.PosDef := by
  let v : Fin 3 → ℝ := ![1, 1, 0]
  have e : A = diagonal ![2, 2, 1] + vecMulVec v v := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, v, diagonal, vecMulVec]
  have d : (diagonal (![2, 2, 1] : Fin 3 → ℝ)).PosDef :=
    PosDef.diagonal (by intro i; fin_cases i <;> norm_num)
  have p : (vecMulVec v v).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star v
  rw [e]; exact d.add_posSemidef p

private lemma eigs : (isSymmetric_toEuclideanLin_iff.mpr pd.isHermitian).eigenvalues
    finrank_euclideanSpace_fin = ![4, 2, 1] := by
  have cp : A.charpoly = (X - C 4) * (X - C 2) * (X - C 1) := by
    change A.charmatrix.det = _; rw [det_fin_three]
    simp [charmatrix, scalar_apply, A, C_ofNat]; ring
  have tr : A.charpoly = A.toEuclideanLin.charpoly := by
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    simpa only [b, toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin] using
      A.toEuclideanLin.charpoly_toMatrix b
  have roots : A.toEuclideanLin.charpoly.roots = ([4, 2, 1] : List ℝ) := by
    rw [← tr, cp, roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
      (X_sub_C_ne_zero _)), roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))]
    simp only [roots_X_sub_C]; rfl
  apply List.ofFn_inj.mp
  rw [← LinearMap.IsSymmetric.sort_roots_charpoly_eq_eigenvalues, roots]
  norm_num [List.ofFn_succ, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise; norm_num [List.pairwise_cons]

-- The eigenvalues are 4, 2, 1. The pivot 3 is tied for largest principal entry. The other
-- diagonal entry in the leading block has residual 3−1/3=8/3, the harmonic mean of 4 and 2.
example : let U := A.submatrix e e
    let D := A - A.submatrix id e * U⁻¹ * A.submatrix e id
    (∀ i j, |D i j| ≤ 8 / 3) ∧ D 1 1 = 8 / 3 ∧ (8 / 3 : ℝ) < 2 * 2 := by
  intro U D
  have mx (f : Fin 1 ↪ Fin 3) : (A.submatrix f f).det ≤ U.det := by
    simp only [det_fin_one, submatrix_apply, U, e_apply]; generalize f 0 = a
    fin_cases a <;> norm_num [A]
  have inv : U⁻¹ = (1 / 3 : ℝ) • 1 := by
    apply inv_eq_right_inv; ext i j; fin_cases i; fin_cases j
    norm_num [U, A, submatrix_apply, Matrix.mul_apply]
  refine ⟨fun i j ↦ ?_, ?_, by norm_num⟩
  · have b := abs_principal_cross_error_le_harmonic pd (by decide : 1 < 3) e mx i j
    change |D i j| ≤ _ at b
    rw [eigs] at b
    have den : (∑ t : Fin 2, ((![4, 2, 1] : Fin 3 → ℝ) (Fin.castLE (by decide) t))⁻¹) = 3 / 4 := by
      rw [Fin.sum_univ_two]; change (4 : ℝ)⁻¹ + 2⁻¹ = 3 / 4; norm_num
    rw [den] at b; norm_num at b; exact b
  · dsimp only [D]; rw [inv]; norm_num [A, Matrix.mul_apply, submatrix_apply]

end PositiveCrossTests
