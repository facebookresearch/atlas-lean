/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SimsonLineBisectsSegmentToOrthocenter
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.NormNum

open scoped RealInnerProductSpace

namespace MathlibExtTest.Geometry.SimsonLineBisectsSegmentToOrthocenter

private abbrev E := EuclideanSpace ℝ (Fin 2)

private noncomputable def e (i : Fin 2) : E := EuclideanSpace.basisFun (Fin 2) ℝ i

private theorem inner_e_ne {i j : Fin 2} (h : i ≠ j) : ⟪e i, e j⟫ = 0 := by
  rw [e, EuclideanSpace.basisFun_inner, e, EuclideanSpace.basisFun_apply]
  simp [h]

private theorem norm_e (i : Fin 2) : ‖e i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one i

private theorem hee00 : ⟪e 0, e 0⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e]
  norm_num

private theorem hee11 : ⟪e 1, e 1⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e]
  norm_num

private theorem hee01 : ⟪e 0, e 1⟫ = 0 := inner_e_ne (by decide)

private theorem hee10 : ⟪e 1, e 0⟫ = 0 := inner_e_ne (by decide)

private noncomputable def triPoints : Fin 3 → E := Fin.cons 0 e

private theorem triIndependent : AffineIndependent ℝ triPoints := by
  apply (affineIndependent_iff_linearIndependent_vsub ℝ triPoints 0).2
  let f : {i : Fin 3 // i ≠ 0} → Fin 2 := fun i => (0 : Fin 2).predAbove i.val
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    exact (Fin.succ_predAbove_zero i.property).symm.trans
      ((congrArg Fin.succ h).trans (Fin.succ_predAbove_zero j.property))
  have he : LinearIndependent ℝ e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
  convert he.comp f hf using 1
  ext i : 1
  change triPoints i.val - triPoints 0 = e (f i)
  simp only [triPoints, Fin.cons_zero, sub_zero]
  have hi : (f i).succ = i.val := Fin.succ_predAbove_zero i.property
  rw [← hi, Fin.cons_succ]

private noncomputable def tri : Affine.Triangle ℝ E := ⟨triPoints, triIndependent⟩

private theorem hdim : Module.finrank ℝ E = 2 := finrank_euclideanSpace_fin

private theorem triPoints_zero : triPoints 0 = 0 := by simp only [triPoints, Fin.cons_zero]

private theorem triPoints_one : triPoints 1 = e 0 := by simp only [triPoints, Fin.cons_one]

private theorem triPoints_two : triPoints 2 = e 1 := by
  have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  simp only [triPoints, h2, Fin.cons_succ]

/-- Both conclusions instantiated at the vertex `tri.points 0`. -/
example : Collinear ℝ ({((tri.faceOpposite 0).orthogonalProjectionSpan (tri.points 0) : E),
    ((tri.faceOpposite 1).orthogonalProjectionSpan (tri.points 0) : E),
    ((tri.faceOpposite 2).orthogonalProjectionSpan (tri.points 0) : E),
    midpoint ℝ (tri.points 0) tri.orthocenter} : Set E) ∧
    midpoint ℝ (tri.points 0) tri.orthocenter ∈ tri.ninePointCircle :=
  Affine.Triangle.simson_line_bisects_segment_to_orthocenter hdim tri _
    (tri.mem_circumsphere 0)

/-- Both conclusions instantiated at the vertex `tri.points 1`. -/
example : Collinear ℝ ({((tri.faceOpposite 0).orthogonalProjectionSpan (tri.points 1) : E),
    ((tri.faceOpposite 1).orthogonalProjectionSpan (tri.points 1) : E),
    ((tri.faceOpposite 2).orthogonalProjectionSpan (tri.points 1) : E),
    midpoint ℝ (tri.points 1) tri.orthocenter} : Set E) ∧
    midpoint ℝ (tri.points 1) tri.orthocenter ∈ tri.ninePointCircle :=
  Affine.Triangle.simson_line_bisects_segment_to_orthocenter hdim tri _
    (tri.mem_circumsphere 1)

private noncomputable def midBC : E := midpoint ℝ (e 0) (e 1)

private noncomputable def pAnti : E := e 0 + e 1

private theorem hmidBC : midBC = (⅟2 : ℝ) • (e 0 + e 1) := midpoint_eq_smul_add ℝ _ _

private theorem hI : (⅟2 : ℝ) = 1 / 2 := by
  rw [invOf_eq_inv]
  norm_num

private theorem hBmem : e 0 ∈ affineSpan ℝ (Set.range triPoints) := by
  rw [← triPoints_one]
  exact subset_affineSpan ℝ _ (Set.mem_range_self 1)

private theorem hCmem : e 1 ∈ affineSpan ℝ (Set.range triPoints) := by
  rw [← triPoints_two]
  exact subset_affineSpan ℝ _ (Set.mem_range_self 2)

private theorem hmidmem : midBC ∈ affineSpan ℝ (Set.range triPoints) := by
  have hdir : (e 1 -ᵥ e 0 : E) ∈ (affineSpan ℝ (Set.range triPoints)).direction :=
    AffineSubspace.vsub_mem_direction hCmem hBmem
  have hmid : (midBC -ᵥ e 0 : E) = (⅟2 : ℝ) • (e 1 -ᵥ e 0 : E) := midpoint_vsub_left _ _
  have hsub : (midBC -ᵥ e 0 : E) ∈ (affineSpan ℝ (Set.range triPoints)).direction := by
    rw [hmid]
    apply Submodule.smul_mem
    exact hdir
  have heq : midBC = (midBC -ᵥ e 0 : E) +ᵥ e 0 := (vsub_vadd _ _).symm
  rw [heq]
  exact AffineSubspace.vadd_mem_of_mem_direction hsub hBmem

private theorem hnormB : ‖(e 0 -ᵥ midBC : E)‖ ^ 2 = 1 / 2 := by
  rw [hmidBC, vsub_eq_sub, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hee00, hee01, hee10, hee11, hI]
  norm_num

private theorem hnormC : ‖(e 1 -ᵥ midBC : E)‖ ^ 2 = 1 / 2 := by
  rw [hmidBC, vsub_eq_sub, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hee00, hee01, hee10, hee11, hI]
  norm_num

private theorem hnormA : ‖(0 -ᵥ midBC : E)‖ ^ 2 = 1 / 2 := by
  rw [hmidBC, vsub_eq_sub, zero_sub, norm_neg, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hee00, hee01, hee10, hee11, hI]
  norm_num

private theorem hnormP : ‖(pAnti -ᵥ midBC : E)‖ ^ 2 = 1 / 2 := by
  simp only [pAnti]
  rw [hmidBC, vsub_eq_sub, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hee00, hee01, hee10, hee11, hI]
  norm_num

private theorem hr : ∀ i, dist (triPoints i) midBC = dist (triPoints 1) midBC := by
  intro i
  fin_cases i
  · change dist (triPoints 0) midBC = dist (triPoints 1) midBC
    rw [triPoints_zero, triPoints_one, dist_eq_norm_vsub E, dist_eq_norm_vsub E]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hnormA, hnormB])
  · rfl
  · change dist (triPoints 2) midBC = dist (triPoints 1) midBC
    rw [triPoints_two, triPoints_one, dist_eq_norm_vsub E, dist_eq_norm_vsub E]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hnormC, hnormB])

private theorem hOeq : midBC = tri.circumcenter := tri.eq_circumcenter_of_dist_eq hmidmem hr

private theorem hReq : dist (triPoints 1) midBC = tri.circumradius :=
  tri.eq_circumradius_of_dist_eq hmidmem hr

private theorem hpAnti : pAnti ∈ tri.circumsphere := by
  rw [EuclideanGeometry.mem_sphere, Affine.Simplex.circumsphere_center,
    Affine.Simplex.circumsphere_radius,
    ← hOeq, ← hReq, dist_eq_norm_vsub E, dist_eq_norm_vsub E, triPoints_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hnormP, hnormB])

/-- Both conclusions at `pAnti`, a point of the circumcircle that is not a vertex. -/
example : Collinear ℝ ({((tri.faceOpposite 0).orthogonalProjectionSpan pAnti : E),
    ((tri.faceOpposite 1).orthogonalProjectionSpan pAnti : E),
    ((tri.faceOpposite 2).orthogonalProjectionSpan pAnti : E),
    midpoint ℝ pAnti tri.orthocenter} : Set E) ∧
    midpoint ℝ pAnti tri.orthocenter ∈ tri.ninePointCircle :=
  Affine.Triangle.simson_line_bisects_segment_to_orthocenter hdim tri _ hpAnti

private noncomputable def A2 : E := 0

private noncomputable def B2 : E := (2 : ℝ) • e 0

private noncomputable def C2 : E := e 0 + (2 : ℝ) • e 1

private noncomputable def e2 : Fin 2 → E := Fin.cons B2 (fun _ => C2)

private noncomputable def triPoints2 : Fin 3 → E := Fin.cons A2 e2

private theorem triPoints2_zero : triPoints2 0 = A2 := by
  simp only [triPoints2, Fin.cons_zero]

private theorem triPoints2_one : triPoints2 1 = B2 := by
  simp only [triPoints2, e2, Fin.cons_one, Fin.cons_zero]

private theorem triPoints2_two : triPoints2 2 = C2 := by
  have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
  simp only [triPoints2, e2, h2, h1, Fin.cons_succ]

private theorem triIndependent2 : AffineIndependent ℝ triPoints2 := by
  apply (affineIndependent_iff_linearIndependent_vsub ℝ triPoints2 0).2
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 : (1 : Fin 3) ≠ 0 := by decide
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  have hne : (⟨1, h1⟩ : {i : Fin 3 // i ≠ 0}) ≠ ⟨2, h2⟩ := by
    intro h
    have hcon : (1 : Fin 3) = 2 := congrArg Subtype.val h
    exact absurd hcon (by decide)
  have huniv : (Finset.univ : Finset {i : Fin 3 // i ≠ 0}) = {⟨1, h1⟩, ⟨2, h2⟩} := by
    ext ⟨v, hv⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    revert hv
    fin_cases v
    · intro hv
      exact (hv rfl).elim
    · intro hv
      exact Or.inl (Subtype.ext rfl)
    · intro hv
      exact Or.inr (Subtype.ext rfl)
  have hBv : (B2 -ᵥ A2 : E) = (2 : ℝ) • e 0 := by simp [B2, A2, vsub_eq_sub]
  have hCv : (C2 -ᵥ A2 : E) = e 0 + (2 : ℝ) • e 1 := by simp [C2, A2, vsub_eq_sub]
  simp only [huniv, Finset.sum_pair hne, triPoints2_zero, triPoints2_one,
    triPoints2_two, hBv, hCv] at hg
  have e0eq : g ⟨1, h1⟩ * 2 + g ⟨2, h2⟩ = 0 := by
    have h := congrArg (fun w : E => ⟪w, e 0⟫) hg
    simp only [inner_zero_left, inner_add_left, real_inner_smul_left, hee00, hee10] at h
    linarith
  have hg2 : g ⟨2, h2⟩ = 0 := by
    have h := congrArg (fun w : E => ⟪w, e 1⟫) hg
    simp only [inner_zero_left, inner_add_left, real_inner_smul_left, hee01, hee11] at h
    linarith
  have hg1 : g ⟨1, h1⟩ = 0 := by linarith
  have h0 := i.property
  have h12 : i.val = 1 ∨ i.val = 2 := by omega
  rcases h12 with h | h
  · have hi : i = ⟨1, h1⟩ := Subtype.ext h
    rw [hi]
    exact hg1
  · have hi : i = ⟨2, h2⟩ := Subtype.ext h
    rw [hi]
    exact hg2

private noncomputable def tri2 : Affine.Triangle ℝ E := ⟨triPoints2, triIndependent2⟩

private noncomputable def O2 : E := e 0 + (3 / 4 : ℝ) • e 1

private noncomputable def P2 : E := (3 / 2 : ℝ) • e 1

private theorem hO2v : (O2 -ᵥ A2 : E)
    = (5 / 16 : ℝ) • (B2 -ᵥ A2 : E) + (3 / 8 : ℝ) • (C2 -ᵥ A2 : E) := by
  simp only [O2, A2, B2, C2, vsub_eq_sub, sub_zero]
  module

private theorem hA2mem : A2 ∈ affineSpan ℝ (Set.range triPoints2) := by
  rw [← triPoints2_zero]
  exact subset_affineSpan ℝ _ (Set.mem_range_self 0)

private theorem hB2mem : B2 ∈ affineSpan ℝ (Set.range triPoints2) := by
  rw [← triPoints2_one]
  exact subset_affineSpan ℝ _ (Set.mem_range_self 1)

private theorem hC2mem : C2 ∈ affineSpan ℝ (Set.range triPoints2) := by
  rw [← triPoints2_two]
  exact subset_affineSpan ℝ _ (Set.mem_range_self 2)

private theorem hO2mem : O2 ∈ affineSpan ℝ (Set.range triPoints2) := by
  have hdB : (B2 -ᵥ A2 : E) ∈ (affineSpan ℝ (Set.range triPoints2)).direction :=
    AffineSubspace.vsub_mem_direction hB2mem hA2mem
  have hdC : (C2 -ᵥ A2 : E) ∈ (affineSpan ℝ (Set.range triPoints2)).direction :=
    AffineSubspace.vsub_mem_direction hC2mem hA2mem
  have hsub : (O2 -ᵥ A2 : E) ∈ (affineSpan ℝ (Set.range triPoints2)).direction := by
    rw [hO2v]
    exact add_mem (Submodule.smul_mem _ _ hdB) (Submodule.smul_mem _ _ hdC)
  have heq : O2 = (O2 -ᵥ A2 : E) +ᵥ A2 := (vsub_vadd _ _).symm
  rw [heq]
  exact AffineSubspace.vadd_mem_of_mem_direction hsub hA2mem

private theorem hnormA2 : ‖(A2 -ᵥ O2 : E)‖ ^ 2 = 25 / 16 := by
  simp only [A2, O2]
  rw [vsub_eq_sub, zero_sub, norm_neg, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hee00, hee01, hee10, hee11]
  norm_num

private theorem hnormB2 : ‖(B2 -ᵥ O2 : E)‖ ^ 2 = 25 / 16 := by
  simp only [B2, O2]
  rw [vsub_eq_sub, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hee00, hee01, hee10, hee11]
  norm_num

private theorem hnormC2 : ‖(C2 -ᵥ O2 : E)‖ ^ 2 = 25 / 16 := by
  simp only [C2, O2]
  rw [vsub_eq_sub, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hee00, hee01, hee10, hee11]
  norm_num

private theorem hnormP2 : ‖(P2 -ᵥ O2 : E)‖ ^ 2 = 25 / 16 := by
  simp only [P2, O2]
  rw [vsub_eq_sub, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hee00, hee01, hee10, hee11]
  norm_num

private theorem hr2 : ∀ i, dist (triPoints2 i) O2 = dist (triPoints2 1) O2 := by
  intro i
  fin_cases i
  · change dist (triPoints2 0) O2 = dist (triPoints2 1) O2
    rw [triPoints2_zero, triPoints2_one, dist_eq_norm_vsub E, dist_eq_norm_vsub E]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hnormA2, hnormB2])
  · rfl
  · change dist (triPoints2 2) O2 = dist (triPoints2 1) O2
    rw [triPoints2_two, triPoints2_one, dist_eq_norm_vsub E, dist_eq_norm_vsub E]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hnormC2, hnormB2])

private theorem hO2eq : O2 = tri2.circumcenter := tri2.eq_circumcenter_of_dist_eq hO2mem hr2

private theorem hR2eq : dist (triPoints2 1) O2 = tri2.circumradius :=
  tri2.eq_circumradius_of_dist_eq hO2mem hr2

private theorem hP2 : P2 ∈ tri2.circumsphere := by
  rw [EuclideanGeometry.mem_sphere, Affine.Simplex.circumsphere_center,
    Affine.Simplex.circumsphere_radius,
    ← hO2eq, ← hR2eq, dist_eq_norm_vsub E, dist_eq_norm_vsub E, triPoints2_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hnormP2, hnormB2])

/-- Both conclusions on a triangle that is not right-angled (`A = (0, 0)`, `B = (2, 0)`,
`C = (1, 2)`, with circumcenter `(1, 3 / 4)` and orthocenter `(1, 1 / 2)`), at `P2`,
a point of the circumcircle that is not a vertex. -/
example : Collinear ℝ ({((tri2.faceOpposite 0).orthogonalProjectionSpan P2 : E),
    ((tri2.faceOpposite 1).orthogonalProjectionSpan P2 : E),
    ((tri2.faceOpposite 2).orthogonalProjectionSpan P2 : E),
    midpoint ℝ P2 tri2.orthocenter} : Set E) ∧
    midpoint ℝ P2 tri2.orthocenter ∈ tri2.ninePointCircle :=
  Affine.Triangle.simson_line_bisects_segment_to_orthocenter hdim tri2 _ hP2

end MathlibExtTest.Geometry.SimsonLineBisectsSegmentToOrthocenter
