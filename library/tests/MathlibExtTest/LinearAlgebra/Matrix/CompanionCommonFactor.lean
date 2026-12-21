/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.CompanionCommonFactor
import Mathlib.Tactic

noncomputable section
namespace CompanionCommonFactorTest
open Matrix Polynomial Finset
open scoped Polynomial Matrix BigOperators

private abbrev companion (p : ℤ[X]) : Matrix (Fin p.natDegree) (Fin p.natDegree) ℤ :=
  (MetaMathlibExt.LinearRecurrence.companionMatrix (⟨p.natDegree,
    fun j ↦ -p.coeff j.val⟩ : LinearRecurrence ℤ)).submatrix Fin.rev Fin.rev

private def onFin (p : ℤ[X]) {n} (h : p.natDegree = n) : Matrix (Fin n) (Fin n) ℤ :=
  (companion p).submatrix (finCongr h.symm) (finCongr h.symm)

private lemma onFin_apply (p : ℤ[X]) {n} (h : p.natDegree = n) (i j : Fin n) :
    onFin p h i j = if i.val = 0 then - p.coeff (n - (j.val + 1)) else if i.val =
      j.val + 1 then 1 else 0 := by
  let E : LinearRecurrence ℤ := ⟨p.natDegree, fun j ↦ -p.coeff j.val⟩
  let a := (finCongr h.symm i).rev; let b := (finCongr h.symm j).rev
  change MetaMathlibExt.LinearRecurrence.companionMatrix E a b = _
  rw [MetaMathlibExt.LinearRecurrence.companionMatrix_apply]
  change (if a.val + 1 < p.natDegree then (if b.val =
    a.val + 1 then 1 else 0) else - p.coeff b.val) = _
  have ha : a.val = n - (i.val + 1) := by simp [a, Fin.val_rev, h]
  have hb : b.val = n - (j.val + 1) := by simp [b, Fin.val_rev, h]
  rw [ha, hb, h]; split_ifs <;> first | rfl | omega

-- Removing X from X² and X gives a nilpotent shift on the left but an idempotent on the right.
-- Swapping rows gives equivalence, not similarity.
private lemma nilpotent_companion : onFin (X ^ 2) (natDegree_X_pow 2) = !![0, 0; 1, 0] := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> norm_num [onFin_apply, coeff_X_pow]

example : let A := onFin (X ^ 2) (natDegree_X_pow 2)
    let U : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
    IsUnit U.det ∧ A ^ 2 = 0 ∧ U * A = !![1, 0; 0, 0] := by
  dsimp only; rw [nilpotent_companion]; refine ⟨by norm_num [det_fin_two], ?_, ?_⟩ <;>
    apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;> norm_num [pow_two,
      Matrix.mul_apply, Fin.sum_univ_two]

-- F=2X and G=X(X−2) still have X in common after z=X has been removed.
private abbrev G : ℤ[X] := X * (X - C 2)

private abbrev F : ℤ[X] := C 2 * X

private lemma monicG : G.Monic := monic_X.mul (monic_X_sub_C _)

private lemma degG : G.natDegree = 2 := by
  rw [show G = X * (X - C 2) by rfl, monic_X.natDegree_mul (monic_X_sub_C _), natDegree_X,
    natDegree_X_sub_C]

private lemma degWhole : (G * X).natDegree = 3 := by
  rw [monicG.natDegree_mul monic_X, degG, natDegree_X]

private lemma smallC : onFin G degG = !![2, 0; 1, 0] := by
  have p : G = X ^ 2 - 2 * X := by unfold G; rw [map_ofNat]; ring
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rw [onFin_apply, p] <;>
    norm_num [coeff_X_pow, coeff_sub, coeff_X]

private lemma bigC : onFin (G * X) degWhole = !![2, 0, 0; 1, 0, 0; 0, 1, 0] := by
  have p : G * X = X ^ 3 - 2 * X ^ 2 := by unfold G; rw [map_ofNat]; ring
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rw [onFin_apply, p] <;>
    norm_num [coeff_X_pow, coeff_sub, coeff_X]

private lemma residual : aeval (onFin G degG) F = !![4, 0; 2, 0] := by
  rw [smallC]; simp only [F, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul, Matrix.one_mul]
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> norm_num

private lemma original :
    aeval (onFin (G * X) degWhole) (F * X) = !![8, 0, 0; 4, 0, 0; 2, 0, 0] := by
  rw [bigC]; simp only [F, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul, Matrix.one_mul]
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,
    Fin.sum_univ_succ]

example : let U : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 0, 0, 1; 1, -2, 0]
    IsUnit U.det ∧ aeval (onFin G degG) F = !![4, 0; 2, 0] ∧
      U * aeval (onFin (G * X) degWhole) (F * X) = !![4, 0, 0; 2, 0, 0; 0, 0, 0] := by
  dsimp only; rw [original]; refine ⟨by norm_num [det_fin_three], residual, ?_⟩
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,
    Fin.sum_univ_succ]

example : let e : (Fin G.natDegree ⊕ Fin (X : ℤ[X]).natDegree) ≃ Fin (G * X).natDegree :=
      finSumFinEquiv.trans (finCongr (monicG.natDegree_mul monic_X).symm)
    ∃ U V : Matrix _ _ ℤ, IsUnit U.det ∧ IsUnit V.det ∧
      U * (aeval (companion (G * X)) (F * X)).submatrix e e * V =
        fromBlocks (aeval (companion G) F) 0 0
          (0 : Matrix (Fin (X : ℤ[X]).natDegree) (Fin (X : ℤ[X]).natDegree) ℤ) :=
  Matrix.CompanionCommonFactor.common_factor monicG monic_X F

-- Over a ring with zero divisors the same change of rows still works; the nonzero
-- surviving entry is not a unit. Here G = z = X and F = 2 over ℤ/4ℤ.
example :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 4) := !![0, 0; 1, 0]
    let U : Matrix (Fin 2) (Fin 2) (ZMod 4) := !![0, 1; 1, 0]
    IsUnit U.det ∧ U * aeval A (C (2 : ZMod 4) * X) = !![2, 0; 0, 0] ∧
      (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ^ 2 = 0 := by
  dsimp only; simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul, Matrix.one_mul]
  refine ⟨?_, ?_, by decide, by decide⟩
  · simp [det_fin_two]
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> decide

end CompanionCommonFactorTest
end
