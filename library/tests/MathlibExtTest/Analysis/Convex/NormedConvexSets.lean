/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Convex.NormedConvexSets
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2

open Metric Set

-- Axler's setting: a complex inner product space, the open unit ball plus one boundary point.
example : Convex ℝ (ball (0 : EuclideanSpace ℂ (Fin 2)) 1 ∪
    {EuclideanSpace.single 0 (1 : ℂ)}) := by
  refine NormedConvexSets.convex_of_ball_subset_of_subset_closure (x := 0) (r := 1)
    subset_union_left ?_
  rw [closure_ball _ one_ne_zero]
  refine union_subset ball_subset_closedBall ?_
  rintro p rfl
  simp

-- For the max norm on `ℝ²` the analogous statement fails.
example : ¬ ∀ U : Set (ℝ × ℝ), ball 0 1 ⊆ U → U ⊆ closure (ball 0 1) → Convex ℝ U := by
  obtain ⟨U, h1, h2, h3⟩ := NormedConvexSets.exists_not_convex_of_ball_subset_of_subset_closure
  exact fun h ↦ h3 (h U h1 h2)

-- A closed ball is midpoint-closed, hence convex by the criterion.
example : Convex ℝ (closedBall (0 : ℝ × ℝ) 1) := by
  refine (NormedConvexSets.convex_iff_midpoint_mem isClosed_closedBall).mpr ?_
  intro f hf g hg
  rw [mem_closedBall_zero_iff] at *
  rw [norm_smul]
  calc ‖(1 / 2 : ℝ)‖ * ‖f + g‖ ≤ 1 / 2 * (‖f‖ + ‖g‖) := by
        norm_num
        exact norm_add_le f g
    _ ≤ 1 := by linarith

-- The closed set `{0, 1}` is not convex, so it must miss a midpoint.
example : ∃ f ∈ ({0, 1} : Set ℝ), ∃ g ∈ ({0, 1} : Set ℝ),
    (1 / 2 : ℝ) • (f + g) ∉ ({0, 1} : Set ℝ) := by
  by_contra h
  push Not at h
  have hc := (NormedConvexSets.convex_iff_midpoint_mem
    ((Set.finite_singleton 1).insert 0).isClosed).mpr h
  have := hc.segment_subset (by simp : (0 : ℝ) ∈ ({0, 1} : Set ℝ)) (by simp)
    (show (1 / 3 : ℝ) ∈ segment ℝ 0 1 by rw [segment_eq_Icc (by norm_num)]; norm_num)
  norm_num at this
