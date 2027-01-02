/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ScottishBook68

/-!
# Tests for Ulam's flat-sections theorem

A missing midpoint forces a plane through the interior that fails the circle condition.
-/

namespace MathlibExtTest.Geometry.ScottishBook68

open MathlibExt.Geometry.ScottishBook68Wanted

private abbrev E := EuclideanSpace ℝ (Fin 3)

example (K : Set E) (hK : IsCompact K) (hball : Nonempty (K ≃ₜ Metric.closedBall (0 : E) 1))
    (x y : E) (hx : x ∈ interior K) (hy : y ∈ interior K)
    (hgap : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∉ K) :
    ∃ (F : E →L[ℝ] ℝ) (c : ℝ), F ≠ 0 ∧ (∃ z ∈ interior K, F z = c) ∧
      ¬ Nonempty (↥(frontier K ∩ {z | F z = c}) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  by_contra! h
  exact hgap (ulamFlatSectionsConvex K hK hball h
    (interior_subset hx) (interior_subset hy) (by norm_num) (by norm_num) (by norm_num))

end MathlibExtTest.Geometry.ScottishBook68
