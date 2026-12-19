/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.JordanImages

open Set MeasureTheory Bornology

-- A singleton has null boundary, and so does its image under a continuously differentiable map.
example (x : Fin 2 → ℝ) :
    frontier (id '' ({x} : Set (Fin 2 → ℝ))) ⊆
      id '' frontier {x} ∪ id '' {y ∈ interior {x} | (fderiv ℝ id y).det = 0} :=
  frontier_image_subset_image_frontier_union_critical isCompact_singleton isOpen_univ
    (subset_univ _) contDiffOn_id

-- The identity has nonzero Jacobian determinant, so boundary points come from the boundary.
example (s : Set (Fin 2 → ℝ)) (hs : IsCompact s) : frontier (id '' s) ⊆ id '' frontier s :=
  frontier_image_subset_image_frontier_of_det_ne_zero hs isOpen_univ (subset_univ _) contDiffOn_id
    (fun _ _ ↦ by simp [ContinuousLinearMap.det])

-- The image of a point under a linear map is bounded with null boundary.
example (x : Fin 2 → ℝ) :
    IsBounded (⇑((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) '' ({x} : Set (Fin 2 → ℝ))) ∧
      volume (frontier (⇑((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) '' {x})) = 0 :=
  isBounded_image_and_volume_frontier_image_eq_zero isCompact_singleton isOpen_univ (subset_univ _)
    (ContinuousLinearMap.contDiff _).contDiffOn
    (measure_mono_null frontier_subset_closure (by simp))
