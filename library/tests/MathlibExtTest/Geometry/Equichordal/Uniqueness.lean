/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Equichordal.Uniqueness
import MathlibExt.Geometry.Equichordal.Boundary
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic

/-! # Equichordal points of the unit disk and a shift with unequal masses -/

open Metric Set
open MathlibExt.Geometry.EquichordalWanted.Geometry.Equichordal
open MathlibExt.Geometry.Equichordal

-- Existence is not a conclusion of the theorem. In the closed unit disk, the two
-- antipodal unit vectors actually satisfy every clause of the point predicate.
example : ∃! P : Plane, IsEquichordalPoint (closedBall 0 1) P := by
  have h0 : (0 : Plane) ∈ interior (closedBall 0 1) :=
    ball_subset_interior_closedBall (mem_ball_self one_pos)
  have hc : IsEquichordalPoint (closedBall 0 1) 0 := by
    refine ⟨h0, 2, by norm_num, fun u hu => ⟨1, 1, one_pos, one_pos, ?_⟩⟩
    have hn := mem_sphere_zero_iff_norm.mp hu
    have hs : -u ∈ sphere (0 : Plane) 1 := mem_sphere_zero_iff_norm.mpr (by rwa [norm_neg])
    have hd : dist u (-u) = 2 := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul_of_nonneg (by norm_num), hn, mul_one]
    have hne : -u ≠ u := by
      intro he
      rw [he, dist_self] at hd
      norm_num at hd
    rw [one_smul, zero_add, zero_sub, frontier_closedBall 0 one_ne_zero]
    exact ⟨hu, hs, (strictConvex_closedBall ℝ _ _).openSegment_subset
      (sphere_subset_closedBall hs) (sphere_subset_closedBall hu) hne, hd⟩
  refine ⟨0, hc, ?_⟩
  intro Q hQ
  by_contra hne
  exact equichordal_point_unique (isCompact_closedBall _ _) (convex_closedBall _ _)
    ⟨0, h0⟩ ⟨Q, 0, hne, hQ, hc⟩

-- The complement and shift take mass 1 to mass 2 for reference length 4.
example : ∃ G, Admissible 4 2 G ∧ ∀ z : ℂ, 0 < z.im → ‖G z‖ ≤ 16 * 4 ^ 3 := by
  have h := (admissible_seed (m := 1) (A := 4) one_pos (by norm_num)).complement (by norm_num)
  obtain ⟨G, t⟩ := h.transform (by norm_num)
  refine ⟨G, ?_, fun _ hz => t.bound h (by norm_num) (by norm_num) hz⟩
  convert t.admissible h (by norm_num) (by norm_num) using 1
  norm_num
