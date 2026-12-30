/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.InwardCover

/-!
# Inward translations for the three-dimensional unit ball

Check that one positive length works at all starting points, including points
arbitrarily close to the boundary.
-/

open Set Metric
open MathlibExt.Analysis.PDE.NeumannCylinder

local notation "X" => EuclideanSpace ℝ (Fin 3)

example : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ ball (0 : X) 1, ∃ w : X,
    ∀ t ∈ Ioc (0 : ℝ) d, ∀ v ∈ closedBall w 1, x + t • v ∈ ball (0 : X) 1 := by
  obtain ⟨ι, _, W, w, d, _, hd, _, hc, _, _, _, hi⟩ :=
    (isSmoothBoundedDomain_ball (V := X)).exists_inward_cover
  refine ⟨d, hd, fun x hx => ?_⟩
  obtain ⟨i, h⟩ := mem_iUnion.mp (hc (subset_closure hx))
  exact ⟨w i, hi i x ⟨h, hx⟩⟩
