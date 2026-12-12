/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.Geometry.Euclidean.IncircleTangentLengths
import MathlibExt.Geometry.Euclidean.IncircleTouchChord

open Affine AffineSubspace EuclideanGeometry
open scoped BigOperators

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [FiniteDimensional ℝ V]

-- Any point on the two whole lines is forced to be the stock projection and lies on the
-- nondegenerate sphere with diameter BI, as does the touchpoint on BC.
example (t : Triangle ℝ P) (X : P) (hCI : X ∈ line[ℝ, t.points 2, t.incenter])
    (hEF : X ∈ line[ℝ, t.touchpoint ∅ 1, t.touchpoint ∅ 2]) :
    let L := line[ℝ, t.points 2, t.incenter]
    letI : Nonempty L := ⟨⟨t.points 2, left_mem_affineSpan_pair ℝ _ _⟩⟩
    X = (orthogonalProjection L (t.points 1) : P) ∧
      ∠ (t.points 1) X (t.points 2) = Real.pi / 2 ∧
      X ∈ Sphere.ofDiameter (t.points 1) t.incenter ∧
      t.touchpoint ∅ 0 ∈ Sphere.ofDiameter (t.points 1) t.incenter ∧
      0 < (Sphere.ofDiameter (t.points 1) t.incenter).radius := by
  dsimp only
  obtain ⟨T, -, -, huniq, hproj, -, -, -, -, hBI, hangle, hsphere, -⟩ := t.touchChord_projection
  have hXT : X = T := huniq X hCI hEF
  subst X
  exact ⟨hproj, hangle, hsphere (by simp), hsphere (by simp),
    (Sphere.isDiameter_ofDiameter _ _).left_ne_right_iff_radius_pos.mp hBI⟩

-- In the isosceles case CA = BC the unique intersection can coincide with F. Derive the
-- coincidence from the tangent length and the theorem's two line memberships.
example (t : Triangle ℝ P)
    (hiso : dist (t.points 2) (t.points 0) = dist (t.points 1) (t.points 2)) :
    let L := line[ℝ, t.points 2, t.incenter]
    letI : Nonempty L := ⟨⟨t.points 2, left_mem_affineSpan_pair ℝ _ _⟩⟩
    (orthogonalProjection L (t.points 1) : P) = t.touchpoint ∅ 2 := by
  dsimp only
  let A := t.points 0
  let B := t.points 1
  let C := t.points 2
  let E := t.touchpoint ∅ 1
  let F := t.touchpoint ∅ 2
  let c := dist A B
  have hc : 0 < c := dist_pos.mpr (t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  obtain ⟨T, -, hTR, -, hproj, -, -, -, -, -, -, -, hMid⟩ := t.touchChord_projection
  rw [← hproj]
  change T = F
  have hmidpoint (p q : P) : midpoint ℝ p q = AffineMap.lineMap p q (1 / 2 : ℝ) := by
    simp [midpoint, invOf_eq_inv, one_div]
  have hFmid : F = midpoint ℝ A B := by
    have hFbtw : Sbtw ℝ A F B :=
      t.sbtw_touchpoint_empty (i₁ := 0) (i₂ := 2) (i₃ := 1) (by decide) (by decide) (by decide)
    obtain ⟨r, hr, hrF⟩ := hFbtw.mem_image_Ioo
    have hd : dist A F = r * c := by
      rw [← hrF, dist_comm A (AffineMap.lineMap A B r), dist_eq_norm_vsub V,
        AffineMap.lineMap_apply, vadd_vsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1.le,
        ← dist_eq_norm_vsub V, dist_comm B A]
    have hlen : dist A F = c / 2 := by
      have h := t.dist_touchpoint_eq_semiperimeter_sub 0 2 (by decide)
      rw [Fin.sum_univ_three] at h
      change dist A F = (dist B C + dist C A + c) / 2 - dist B C at h
      change dist C A = dist B C at hiso
      rw [hiso] at h
      linarith only [h]
    have hz : (r - 1 / 2) * c = 0 := by nlinarith only [hd, hlen]
    have hrhalf : r = 1 / 2 := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hc.ne')
    rw [hmidpoint, ← hrhalf]
    exact hrF.symm
  have hMid' : T ∈ line[ℝ, F, midpoint ℝ B C] := by rwa [hFmid]
  by_contra hne
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_rev_eq.mp hTR
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hMid'
  have hr₀ : r ≠ 0 := by
    intro h
    exact hne (by simpa only [h, AffineMap.lineMap_apply_zero] using hr.symm)
  have hv := congrArg (fun p : P ↦ (p -ᵥ F : V)) (hr.trans hs.symm)
  change (AffineMap.lineMap F E r -ᵥ F : V) = AffineMap.lineMap F (midpoint ℝ B C) s -ᵥ F at hv
  simp only [AffineMap.lineMap_apply, vadd_vsub] at hv
  have hmidDiff : midpoint ℝ B C -ᵥ F = (1 / 2 : ℝ) • (C -ᵥ A : V) := by
    rw [hFmid, midpoint_comm (R := ℝ) A B, hmidpoint B C, hmidpoint B A,
      AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_vsub_vadd_cancel_right,
      ← smul_sub, vsub_sub_vsub_cancel_right]
  let K := line[ℝ, A, C]
  have hAK : A ∈ K := left_mem_affineSpan_pair ℝ A C
  have hCK : C ∈ K := right_mem_affineSpan_pair ℝ A C
  have hEK : E ∈ K :=
    (t.sbtw_touchpoint_empty (i₁ := 0) (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by decide)).wbtw.mem_affineSpan
  have hscaled : r • (E -ᵥ F : V) ∈ K.direction := by
    rw [hv, hmidDiff]
    exact K.direction.smul_mem _
      (K.direction.smul_mem _ (AffineSubspace.vsub_mem_direction hCK hAK))
  have hdir : E -ᵥ F ∈ K.direction := by
    simpa only [smul_smul, inv_mul_cancel₀ hr₀, one_smul] using K.direction.smul_mem r⁻¹ hscaled
  have hFK : F ∈ K := (AffineSubspace.vsub_left_mem_direction_iff_mem hEK F).mp hdir
  have hhalf : F -ᵥ A ∈ K.direction :=
    (AffineSubspace.vsub_right_mem_direction_iff_mem hAK F).mpr hFK
  have hBv : B -ᵥ A ∈ K.direction := by
    have h := K.direction.smul_mem (2 : ℝ) hhalf
    rwa [hFmid, hmidpoint, AffineMap.lineMap_apply, vadd_vsub, smul_smul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h
  have hBK : B ∈ K := (AffineSubspace.vsub_right_mem_direction_iff_mem hAK B).mp hBv
  apply (affineIndependent_iff_not_collinear.mp t.independent)
  rw [collinear_iff_of_mem (Set.mem_range_self (0 : Fin 3))]
  refine ⟨(C -ᵥ A : V), ?_⟩
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ⟨0, by simp [A]⟩
  · obtain ⟨w, hw⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hBK
    refine ⟨w, ?_⟩
    change B = w • (C -ᵥ A : V) +ᵥ A
    simpa only [AffineMap.lineMap_apply] using hw.symm
  · exact ⟨1, by simp [A, C]⟩
