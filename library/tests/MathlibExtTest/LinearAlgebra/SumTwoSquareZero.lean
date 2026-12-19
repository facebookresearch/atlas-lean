/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.SumTwoSquareZero
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin

open Module LinearMap Matrix

namespace Module.End

-- In characteristic two every map is similar to its negative. On a line, however,
-- the only square-zero map is zero, so the identity is a counterexample to the converse.
example : (∃ P : ZMod 2 ≃ₗ[ZMod 2] ZMod 2, P.conj (1 : End (ZMod 2) (ZMod 2)) = -1) ∧
    ¬ ∃ A B : End (ZMod 2) (ZMod 2), A ^ 2 = 0 ∧ B ^ 2 = 0 ∧ 1 = A + B := by
  constructor
  · exact ⟨LinearEquiv.refl _ _, LinearMap.ext fun x => (ZMod.neg_eq_self_mod_two x).symm⟩
  · have vanish (A : End (ZMod 2) (ZMod 2)) (hA : A ^ 2 = 0) : A 1 = 0 := by
      have h (x : ZMod 2) : A x = x * A 1 := by
        simpa using A.map_smul x (1 : ZMod 2)
      have hsq : A (A 1) = 0 := LinearMap.congr_fun hA 1
      rw [h (A 1)] at hsq
      exact mul_self_eq_zero.mp hsq
    rintro ⟨A, B, hA, hB, he⟩
    have ht : (1 : ZMod 2) = A 1 + B 1 := LinearMap.congr_fun he 1
    simp [vanish A hA, vanish B hB] at ht

-- The rational quarter-turn splits into its two square-zero off-diagonal entries. The forward
-- theorem applies without requiring the eigenvalues to lie in the ground field.
example : let M : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, 0]
    ∃ P : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ), P.conj M.mulVecLin = -M.mulVecLin := by
  intro M
  let A : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]
  apply exists_conj_eq_neg_of_add_squareZero M.mulVecLin A.mulVecLin B.mulVecLin
  · have h : M = A + B := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, A, B]
    change Matrix.toLin' M = Matrix.toLin' A + Matrix.toLin' B
    rw [h, map_add]
  · change Matrix.toLin' A ^ 2 = 0
    have h : A ^ 2 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, sq, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← Matrix.toLin'_pow, h, map_zero]
  · change Matrix.toLin' B ^ 2 = 0
    have h : B ^ 2 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, sq, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← Matrix.toLin'_pow, h, map_zero]

open Module Polynomial

noncomputable section

private abbrev V := Fin 4 → ℚ

private def jordanMatrix : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

private abbrev T : End ℚ V := jordanMatrix.toLin'

private theorem jordan_apply (v : V) : T v = ![v 0 + v 1, v 1, -v 2, -v 3] := by
  funext i
  fin_cases i <;> simp [T, jordanMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ]

private theorem jordan_charpoly : T.charpoly = (X - 1) ^ 2 * (X + 1) ^ 2 := by
  have hu : jordanMatrix.IsUpperTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [jordanMatrix, Fin.lt_def] at *
  rw [Matrix.charpoly_toLin', jordanMatrix.charpoly_of_isUpperTriangular hu]
  simp [Fin.prod_univ_succ, jordanMatrix]
  ring

private theorem plus_coords (v : V) : v ∈ T.eigenspace 1 ↔ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
  rw [Module.End.mem_eigenspace_iff, one_smul, jordan_apply]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    change v 0 + v 1 = v 0 at h0
    change -v 2 = v 2 at h2
    change -v 3 = v 3 at h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    funext i
    fin_cases i <;> simp [h1, h2, h3]

private theorem minus_coords (v : V) : v ∈ T.eigenspace (-1) ↔ v 0 = 0 ∧ v 1 = 0 := by
  rw [Module.End.mem_eigenspace_iff, neg_one_smul, jordan_apply]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    change v 0 + v 1 = -v 0 at h0
    change v 1 = -v 1 at h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i <;> simp [h0, h1]

private theorem plus_dim : finrank ℚ (T.eigenspace 1) = 1 := by
  let f : T.eigenspace 1 →ₗ[ℚ] ℚ := (LinearMap.proj 0).comp (T.eigenspace 1).subtype
  have hf : Function.Bijective f := by
    constructor
    · intro v w h
      change v.val 0 = w.val 0 at h
      obtain ⟨h1, h2, h3⟩ := (plus_coords _).1 v.property
      obtain ⟨h1', h2', h3'⟩ := (plus_coords _).1 w.property
      apply Subtype.ext
      funext i
      fin_cases i <;> simp_all
    · intro a
      exact ⟨⟨![a, 0, 0, 0], (plus_coords _).2 ⟨rfl, rfl, rfl⟩⟩, rfl⟩
  simpa using (LinearEquiv.ofBijective f hf).finrank_eq

private theorem minus_dim : finrank ℚ (T.eigenspace (-1)) = 2 := by
  let ix : Fin 2 → Fin 4 := ![2, 3]
  let f : T.eigenspace (-1) →ₗ[ℚ] (Fin 2 → ℚ) :=
    (LinearMap.funLeft ℚ ℚ ix).comp (T.eigenspace (-1)).subtype
  have hf : Function.Bijective f := by
    constructor
    · intro v w h
      have h2 : v.val 2 = w.val 2 := congrFun h 0
      have h3 : v.val 3 = w.val 3 := congrFun h 1
      obtain ⟨h0, h1⟩ := (minus_coords _).1 v.property
      obtain ⟨h0', h1'⟩ := (minus_coords _).1 w.property
      apply Subtype.ext
      funext i
      fin_cases i <;> simp_all
    · intro a
      refine ⟨⟨![0, 0, a 0, a 1], (minus_coords _).2 ⟨rfl, rfl⟩⟩, ?_⟩
      funext i
      fin_cases i <;> rfl
  simpa using (LinearEquiv.ofBijective f hf).finrank_eq

-- Trace and characteristic polynomial do not detect the mismatch of the two Jordan partitions.
example :
    LinearMap.trace ℚ V T = 0 ∧ T.charpoly.comp (-X) = T.charpoly ∧
    ¬ ∃ A B : End ℚ V, A ^ 2 = 0 ∧ B ^ 2 = 0 ∧ T = A + B := by
  refine ⟨?_, ?_, ?_⟩
  · simp [T, Matrix.trace, Fin.sum_univ_succ, jordanMatrix]
  · rw [jordan_charpoly]
    simp [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.add_comp]
    ring
  · have hs : T.charpoly.Splits := by
      rw [jordan_charpoly]
      simpa using ((Splits.X_sub_C (1 : ℚ)).pow 2).mul ((Splits.X_add_C (1 : ℚ)).pow 2)
    intro hsum
    obtain ⟨P, hP⟩ := (exists_add_squareZero_iff_similar_neg T hs).1 hsum
    have hm (v : T.eigenspace (-1)) : P v.val ∈ T.eigenspace 1 := by
      rw [Module.End.mem_eigenspace_iff, one_smul]
      have hv := Module.End.mem_eigenspace_iff.mp v.property
      have he := LinearMap.congr_fun hP (P v.val)
      simpa [LinearEquiv.conj_apply, hv] using he.symm
    let f : T.eigenspace (-1) →ₗ[ℚ] T.eigenspace 1 :=
      (P.toLinearMap.comp (T.eigenspace (-1)).subtype).codRestrict _ hm
    have hi : Function.Injective f := fun _ _ h ↦ Subtype.ext (P.injective (congrArg Subtype.val h))
    have hle := LinearMap.finrank_le_finrank_of_injective hi
    rw [minus_dim, plus_dim] at hle
    omega

private def weights : Fin 4 → ℚ := ![1, 2, -2, -1]

-- Reversing coordinates exchanges the two opposite eigenvalue pairs.
example :
    ∃ A B : End ℚ V, A ^ 2 = 0 ∧ B ^ 2 = 0 ∧ (Matrix.diagonal weights).toLin' = A + B := by
  let S : End ℚ V := (Matrix.diagonal weights).toLin'
  have hs : S.charpoly.Splits := by
    rw [show S.charpoly = _ from Matrix.charpoly_toLin' _, Matrix.charpoly_diagonal]
    exact Splits.prod fun i _ ↦ Splits.X_sub_C _
  apply (exists_add_squareZero_iff_similar_neg S hs).2
  let P := LinearEquiv.funCongrLeft ℚ ℚ (Fin.revPerm (n := 4))
  refine ⟨P, LinearMap.ext fun v ↦ ?_⟩
  obtain ⟨w, rfl⟩ := P.surjective v
  have hweights (i : Fin 4) : weights i.rev = -weights i := by
    fin_cases i <;> norm_num [weights, Fin.rev]
  funext i
  simp [LinearEquiv.conj_apply, P, S, Matrix.toLin'_apply, Matrix.mulVec_diagonal,
    LinearEquiv.funCongrLeft_apply, LinearMap.funLeft, hweights]

end

end Module.End
