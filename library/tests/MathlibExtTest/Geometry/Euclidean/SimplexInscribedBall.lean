/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.SimplexInscribedBall
import Mathlib.Analysis.Convex.Between
import Mathlib.Tactic

/-! # Sharp radii on a translated segment and the dimension-zero boundary -/

open Affine Finset Metric Set

namespace MathlibExtTest.SimplexInscribedBall

private noncomputable def seg : Simplex ℝ ℝ 1 :=
  ⟨![-2, 4], affineIndependent_of_ne ℝ (by norm_num : (-2 : ℝ) ≠ 4)⟩

private theorem full : affineSpan ℝ (Set.range seg.points) = ⊤ :=
  seg.affineSpan_eq_top (Module.finrank_self ℝ)

-- The point with barycentric weights (3/4, 1/4) gives a ball only half as large as the
-- largest one. This checks necessity as well as sufficiency at a non-incenter location.
example (r : ℝ) (hr : 0 ≤ r) :
    closedBall (univ.affineCombination ℝ seg.points ![3/4, 1/4]) r ⊆ seg.closedInterior ↔
      r ≤ 3/2 := by
  let w : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  have hw : (∑ i : Fin 2, w i) = 1 := by norm_num [w, Fin.sum_univ_two]
  rw [seg.closedBall_affineCombination_subset_iff full w hw hr]
  constructor
  · intro h; have h₁ := h 1
    norm_num [w, seg.height_eq_dist, seg, Real.dist_eq] at h₁; linarith
  · intro h i; fin_cases i <;> norm_num [w, seg.height_eq_dist, seg, Real.dist_eq] <;> linarith

-- For [-2,4], the radius-3 ball at 1 fits exactly; uniqueness identifies the library's
-- incenter. In particular the two endpoints are not competing centers of the same radius.
example : seg.inradius = 3 ∧ seg.incenter = 1 ∧ ¬ closedBall (-2 : ℝ) 3 ⊆ seg.closedInterior := by
  obtain ⟨_, _, radius, _, maxball⟩ := seg.largest_closedBall full
  have h : seg.inradius = 3 := by
    rw [radius, Fin.sum_univ_two]; norm_num [seg.height_eq_dist, seg, Real.dist_eq]
  have atOne : closedBall (1 : ℝ) 3 ⊆ seg.closedInterior := by
    intro p hp
    rw [Real.closedBall_eq_Icc] at hp
    rw [Simplex.mem_closedInterior_iff_wbtw]
    exact (wbtw_iff_of_le (by norm_num : (-2 : ℝ) ≤ 4)).2 (by norm_num at hp; exact hp)
  have center := (maxball 1 3 (by norm_num) atOne).2 h.symm
  refine ⟨h, center.symm, fun H => ?_⟩
  have := (maxball (-2) 3 (by norm_num) H).2 h.symm
  linarith

-- A full-dimensional 0-simplex is different: every radius works, not merely radius zero.
example (s : Simplex ℝ (EuclideanSpace ℝ (Fin 0)) 0) (r : ℝ) :
    closedBall (s.points 0) r ⊆ s.closedInterior ∧
      ∃ p ε, 0 < ε ∧ closedBall p ε ⊆ s.closedInterior := by
  refine ⟨fun q _ => ?_, s.exists_pos_closedBall_subset⟩
  rw [Subsingleton.elim q (s.points 0)]; exact s.point_mem_closedInterior 0

-- Viewing the same dimension-zero simplex in the real line changes the conclusion:
-- no positive-radius ambient ball fits, regardless of center.
example (c r : ℝ) (hr : 0 < r) : ¬ closedBall c r ⊆ (Simplex.mkOfPoint ℝ (0 : ℝ)).closedInterior := by
  rw [Simplex.closedInterior_eq_singleton, Simplex.mkOfPoint_points, Real.closedBall_eq_Icc]
  intro h
  have left := h (show c - r ∈ Set.Icc (c - r) (c + r) from ⟨le_rfl, by linarith⟩)
  have right := h (show c + r ∈ Set.Icc (c - r) (c + r) from ⟨by linarith, le_rfl⟩)
  simp only [Set.mem_singleton_iff] at left right
  linarith

end MathlibExtTest.SimplexInscribedBall
