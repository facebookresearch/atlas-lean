/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.OptimalPlaneRotations
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Rank

open Module Submodule LinearIsometryEquiv
open scoped InnerProductSpace

-- In standard coordinates the product is the given special orthogonal matrix itself,
-- and the sharp count uses Mathlib's matrix rank of I - Q.
example {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q ∈ Matrix.specialOrthogonalGroup _ ℝ) :
    let V := EuclideanSpace ℝ (Fin n)
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    ∃ l : List (V ≃ₗᵢ[ℝ] V), (l.map fun R => LinearMap.toMatrix b b R.toLinearMap).prod = Q ∧
      (∀ R ∈ l, R.IsPlanarRotationOn (1 - R.toLinearMap).range) ∧ l.Pairwise Commute ∧
      2 * l.length = (1 - Q).rank := by
  dsimp only
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  obtain ⟨horth, hdet⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hQ
  let T := Unitary.linearIsometryEquiv
    ⟨Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q, Unitary.map_mem _ horth⟩
  have ht : T.toLinearMap = Matrix.toLin b b Q := rfl
  have hd : LinearMap.det T.toLinearMap = 1 := by rw [ht, LinearMap.det_toLin]; exact hdet
  let m : (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) →* Matrix (Fin n) (Fin n) ℝ :=
    { toFun R := LinearMap.toMatrix b b R.toLinearMap
      map_one' := LinearMap.toMatrix_one b
      map_mul' R S := LinearMap.toMatrix_mul b R.toLinearMap S.toLinearMap }
  obtain ⟨l, hp, hplanes, _, hcomm, hlen, _, _⟩ := T.exists_optimal_commuting_plane_rotations hd
  refine ⟨l, ?_, hplanes, hcomm, hlen.trans ?_⟩
  · change (l.map m).prod = Q
    rw [← map_list_prod, hp]
    change LinearMap.toMatrix b b T.toLinearMap = Q
    rw [ht, LinearMap.toMatrix_toLin]
  · rw [Matrix.rank_eq_finrank_range_toLin (1 - Q) b b, _root_.map_sub, Matrix.toLin_one, ht]
    rfl

private abbrev Four := EuclideanSpace ℝ (Fin 4)

-- Negating all four coordinates has no fixed directions. Two rotations (half-turns) suffice,
-- but no one-plane rotation works, even if its plane is chosen arbitrarily.
example : let Q : Four ≃ₗᵢ[ℝ] Four := .neg ℝ
    (∃ l : List (Four ≃ₗᵢ[ℝ] Four), l.prod = Q ∧ l.length = 2 ∧ l.Pairwise Commute ∧
      l.Pairwise (fun R S => (1 - R.toLinearMap).range.IsOrtho (1 - S.toLinearMap).range)) ∧
    ¬ ∃ P, Q.IsPlanarRotationOn P := by
  intro Q
  have hdet : LinearMap.det Q.toLinearMap = 1 := by
    have hneg : Q.toLinearMap = (-1 : ℝ) • (1 : End ℝ Four) := by
      apply LinearMap.ext; intro x; change -x = (-1 : ℝ) • x; simp
    rw [hneg, LinearMap.det_smul, finrank_euclideanSpace_fin]; norm_num
  have hr : (1 - Q.toLinearMap).range = ⊤ := LinearMap.range_eq_top.mpr (fun x => by
    refine ⟨(2 : ℝ)⁻¹ • x, ?_⟩
    change (2 : ℝ)⁻¹ • x - -((2 : ℝ)⁻¹ • x) = x
    module)
  obtain ⟨l, hprod, _, horth, hcomm, hlen, _, hmin⟩ :=
    Q.exists_optimal_commuting_plane_rotations hdet
  rw [hr, finrank_top, finrank_euclideanSpace_fin] at hlen
  refine ⟨⟨l, hprod, by omega, hcomm, horth⟩, ?_⟩
  rintro ⟨P, hP⟩
  have h := hmin [Q] (by simp) (fun R hR => by
    obtain rfl := List.mem_singleton.mp hR
    exact ⟨P, hP⟩)
  simp only [List.length_singleton] at h
  omega

-- A genuine rotation on the real plane, not just a sign change: outside the identity, complex
-- multiplication by a unit scalar needs exactly one factor and moves the whole plane.
example (z : Circle) (hz : (z : ℂ) ≠ 1) :
    let Q := rotation z
    ∃ l : List (ℂ ≃ₗᵢ[ℝ] ℂ), l.prod = Q ∧ l.length = 1 ∧ ∀ R ∈ l,
      R.IsPlanarRotationOn (1 - R.toLinearMap).range := by
  intro Q
  have hr : (1 - Q.toLinearMap).range = ⊤ := LinearMap.range_eq_top.mpr (fun x => by
    refine ⟨x / (1 - (z : ℂ)), ?_⟩
    change x / (1 - (z : ℂ)) - z * (x / (1 - (z : ℂ))) = x
    field_simp [sub_ne_zero.mpr hz.symm])
  obtain ⟨l, hprod, hplanes, _, _, hlen, _, _⟩ :=
    Q.exists_optimal_commuting_plane_rotations (det_rotation z)
  rw [hr, finrank_top, Complex.finrank_real_complex] at hlen
  exact ⟨l, hprod, by omega, hplanes⟩

-- A half-turn on just one plane in four dimensions needs one factor, not the ambient bound two.
example (P : Submodule ℝ Four) (hP : finrank ℝ P = 2) :
    ∃ l : List (Four ≃ₗᵢ[ℝ] Four), l.prod = Pᗮ.reflection ∧ l.length = 1 := by
  have hdet : LinearMap.det Pᗮ.reflection.toLinearMap = 1 := by
    rw [Submodule.det_reflection, P.orthogonal_orthogonal, hP]; norm_num
  have hr : (1 - Pᗮ.reflection.toLinearMap).range = P := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change x - Pᗮ.reflection x ∈ P
      rw [P.reflection_orthogonal_apply, P.reflection_apply, sub_neg_eq_add, add_sub_cancel]
      exact P.nsmul_mem (P.orthogonalProjectionOnto x).property 2
    · intro x hx
      have hy : (2 : ℝ)⁻¹ • x ∈ Pᗮᗮ := by rw [P.orthogonal_orthogonal]; exact P.smul_mem _ hx
      refine ⟨(2 : ℝ)⁻¹ • x, ?_⟩
      change (2 : ℝ)⁻¹ • x - Pᗮ.reflection ((2 : ℝ)⁻¹ • x) = x
      rw [Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hy]; module
  obtain ⟨l, hprod, _, _, _, hlen, _, _⟩ :=
    Pᗮ.reflection.exists_optimal_commuting_plane_rotations hdet
  rw [hr, hP] at hlen
  exact ⟨l, hprod, by omega⟩

-- The zero-dimensional case needs no fictitious rotation plane.
example (Q : EuclideanSpace ℝ (Fin 0) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0))
    (hQ : LinearMap.det Q.toLinearMap = 1) :
    ∃ l : List (EuclideanSpace ℝ (Fin 0) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0)), l.prod = Q ∧ l = [] := by
  obtain ⟨l, hprod, _, _, _, _, hlen, _⟩ := Q.exists_optimal_commuting_plane_rotations hQ
  exact ⟨l, hprod, List.length_eq_zero_iff.mp (by simpa using hlen)⟩
