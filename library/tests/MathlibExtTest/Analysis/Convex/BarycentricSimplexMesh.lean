/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.BarycentricSimplexMesh
import Mathlib.Tactic

/-! # Tests for iterated barycentric cells -/

open Set Affine MathlibExt.Analysis.Convex.BarycentricSimplexMesh

private noncomputable def interval : Simplex ℝ ℝ 1 :=
  ⟨![(-2 : ℝ), 6], affineIndependent_of_ne ℝ (by norm_num)⟩

private theorem endpoints (S : Simplex ℝ ℝ 1) (p : Equiv.Perm (Fin 2)) :
    (child S p).points 0 = S.points (p 0) ∧
    (child S p).points 1 = (S.points (p 0) + S.points (p 1)) / 2 := by
  constructor
  · change (Finset.Iic (0 : Fin 2)).centroid ℝ (S.points ∘ p) = _
    rw [show Finset.Iic (0 : Fin 2) = {0} by decide, Finset.centroid_singleton]
    rfl
  · change (Finset.Iic (1 : Fin 2)).centroid ℝ (S.points ∘ p) = _
    rw [show Finset.Iic (1 : Fin 2) = {0, 1} by decide, Finset.centroid_pair]
    simp only [Function.comp_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]; ring

private theorem range_segment (S : Simplex ℝ ℝ 1) : range S.points = {S.points 0, S.points 1} := by
  ext x
  simp [Fin.exists_fin_two]
  tauto

private theorem segment_diam (S : Simplex ℝ ℝ 1) :
    Metric.diam S.closedInterior = dist (S.points 0) (S.points 1) := by
  rw [← S.convexHull_eq_closedInterior, convexHull_diam, range_segment, Metric.diam_pair]

-- Reverse the order for the first cut and keep it for the second. Both shrink factors are
-- sharp: the parent has length 8 and the selected grandchild has endpoints 6 and 4.
example :
    let p : Fin 2 → Equiv.Perm (Fin 2) := ![Equiv.swap 0 1, Equiv.refl _]
    let U := descendant interval 2 p
    U.points 0 = 6 ∧ U.points 1 = 4 ∧ Metric.diam U.closedInterior = 2 := by
  intro p U
  let V := child interval (Equiv.swap 0 1)
  have h := endpoints interval (Equiv.swap 0 1)
  have hv : V.points 0 = 6 ∧ V.points 1 = 2 := by norm_num [V, interval] at h ⊢; exact h
  have hu : U.points 0 = 6 ∧ U.points 1 = 4 := by
    have h' := endpoints V (Equiv.refl _)
    change (child V (Equiv.refl _)).points 0 = 6 ∧ (child V (Equiv.refl _)).points 1 = 4
    norm_num [hv.1, hv.2] at h'; exact h'
  exact ⟨hu.1, hu.2, by norm_num [segment_diam, hu.1, hu.2, Real.dist_eq]⟩

-- At every depth the cells still cover the interior point 1/3, with the same uniform bound.
example (m : ℕ) : ∃ p, (1 / 3 : ℝ) ∈ (descendant interval m p).closedInterior ∧
    Metric.diam (descendant interval m p).closedInterior ≤ (1 / 2 : ℝ) ^ m * 8 := by
  obtain ⟨hcover, hd⟩ := (barycentric_mesh interval).1 m
  have hmem : (1 / 3 : ℝ) ∈ interval.closedInterior := by
    rw [← interval.convexHull_eq_closedInterior, range_segment, convexHull_pair]
    change (1 / 3 : ℝ) ∈ segment ℝ (-2 : ℝ) 6
    rw [segment_eq_Icc (by norm_num : (-2 : ℝ) ≤ 6)]
    constructor <;> norm_num
  obtain ⟨p, hp⟩ := mem_iUnion.mp (hcover.symm ▸ hmem)
  have hD : Metric.diam interval.closedInterior = 8 := by
    rw [segment_diam]; norm_num [interval, Real.dist_eq]
  refine ⟨p, hp, ?_⟩
  have h := hd p
  rw [hD] at h
  norm_num at h ⊢
  exact h
