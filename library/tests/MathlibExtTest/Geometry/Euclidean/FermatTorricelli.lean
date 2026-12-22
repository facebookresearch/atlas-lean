/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Euclidean.FermatTorricelli
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the Fermat–Torricelli theorem

A right triangle has all angles below the threshold: its minimizer is interior and sees all
three pairs of vertices at angle 120°. In a second triangle the angle at the first vertex
has cosine `-3/5`, and that vertex wins the distance comparison strictly.
-/

open Affine Affine.Simplex EuclideanGeometry InnerProductGeometry
open scoped Affine EuclideanGeometry EuclideanSpace RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private theorem triangle_independent (x y : ℝ) (hy : y ≠ 0) :
    AffineIndependent ℝ ![pt 0 0, pt 1 0, pt x y] := by
  rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (Set.mem_insert _ _)]
  rintro ⟨v, hv⟩
  obtain ⟨r, hr⟩ := hv (pt 1 0) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨t, ht⟩ := hv (pt x y)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hr₀ : 1 = r * v 0 := by
    simpa [pt, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply] using
      congrArg (fun p : Plane ↦ p 0) hr
  have hr₁ : 0 = r * v 1 := by
    simpa [pt, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply] using
      congrArg (fun p : Plane ↦ p 1) hr
  have ht₁ : y = t * v 1 := by
    simpa [pt, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply] using
      congrArg (fun p : Plane ↦ p 1) ht
  have h : r ≠ 0 := by rintro rfl; norm_num at hr₀
  exact hy (by rw [ht₁, (mul_eq_zero.mp hr₁.symm).resolve_left h, mul_zero])

private noncomputable def rightTriangle : Triangle ℝ Plane :=
  ⟨![pt 0 0, pt 1 0, pt 0 1], triangle_independent 0 1 one_ne_zero⟩

private noncomputable def obtuseTriangle : Triangle ℝ Plane :=
  ⟨![pt 0 0, pt 1 0, pt (-3) 4], triangle_independent (-3) 4 (by norm_num)⟩

private theorem angle_lt_threshold_of_nonneg_dot (a b c : Plane)
    (h : 0 ≤ ⟪a - b, c - b⟫) : ∠ a b c < 2 * Real.pi / 3 := by
  apply lt_of_le_of_lt _ (by linarith [Real.pi_pos] : Real.pi / 2 < 2 * Real.pi / 3)
  change Real.arccos (⟪a - b, c - b⟫ / (‖a - b‖ * ‖c - b‖)) ≤ Real.pi / 2
  exact Real.arccos_le_pi_div_two.mpr (div_nonneg h (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

example : ∃! p : Plane, (∀ q, rightTriangle.vertexDistanceSum p ≤ rightTriangle.vertexDistanceSum q)
    ∧ p ∈ rightTriangle.interior ∧ ∠ (rightTriangle.points 0) p (rightTriangle.points 1) =
      2 * Real.pi / 3 ∧ ∠ (rightTriangle.points 1) p (rightTriangle.points 2) =
      2 * Real.pi / 3 ∧
    ∠ (rightTriangle.points 2) p (rightTriangle.points 0) = 2 * Real.pi / 3 := by
  apply rightTriangle.existsUnique_fermatTorricelli_of_angles_lt
  · exact angle_lt_threshold_of_nonneg_dot (pt 1 0) (pt 0 0) (pt 0 1) (by
      norm_num [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, pt, PiLp.sub_apply,
        Fin.sum_univ_two])
  · exact angle_lt_threshold_of_nonneg_dot (pt 0 1) (pt 1 0) (pt 0 0) (by
      norm_num [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, pt, PiLp.sub_apply,
        Fin.sum_univ_two])
  · exact angle_lt_threshold_of_nonneg_dot (pt 0 0) (pt 0 1) (pt 1 0) (by
      norm_num [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, pt, PiLp.sub_apply,
        Fin.sum_univ_two])

example (p : Plane) (hp : p ≠ pt 0 0) :
    obtuseTriangle.vertexDistanceSum (pt 0 0) < obtuseTriangle.vertexDistanceSum p := by
  apply (obtuseTriangle.vertexDistanceSum_first_lt_iff_angle_ge_two_pi_over_three).mpr _ p hp
  let u := pt 1 0 - pt 0 0
  let v := pt (-3) 4 - pt 0 0
  change 2 * Real.pi / 3 ≤ InnerProductGeometry.angle u v
  have hu : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [u, pt, PiLp.sub_apply, Fin.sum_univ_two]
  have hv : ‖v‖ = 5 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 5)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [v, pt, PiLp.sub_apply, Fin.sum_univ_two]
  have huv : ⟪u, v⟫ = -3 := by
    norm_num [u, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, pt, PiLp.sub_apply,
      Fin.sum_univ_two]
  have hm : InnerProductGeometry.angle u v ∈ Set.Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  have ht : 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi := by constructor <;> linarith [Real.pi_pos]
  apply (Real.strictAntiOn_cos.le_iff_ge hm ht).mp
  rw [InnerProductGeometry.cos_angle, hu, hv, huv,
    show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num
