/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.CohnVossen

/-!
# Tests for shortest paths and compact balls in length spaces

The examples check the hypotheses of the three results: the shortest paths in the compactness
theorem have limits at their endpoints in a complete space, and the balls in the existence of
geodesic segments are compact in a proper space.
-/

open Filter Metric Set
open scoped NNReal Topology

namespace MathlibExtTest.Topology.MetricSpace.CohnVossen

-- Paths that are almost shortest, with the distance as an extended real number.
example {X : Type*} [PseudoEMetricSpace X] (hX : IsLengthSpace X) {x y : X} (h : edist x y < 2) :
    ∃ f : ℝ → X, f 0 = x ∧ f 1 = y ∧ LipschitzOnWith 2 f (Icc 0 1) :=
  hX.exists_lipschitzOnWith h

-- Shortest paths between arbitrary points of a proper length space.
example {X : Type*} [MetricSpace X] [ProperSpace X] (hX : IsLengthSpace X) (x y : X) :
    ∃ γ, IsGeodesicSegment γ x y :=
  hX.exists_isGeodesicSegment (lt_add_one (dist x y)) (isCompact_closedBall x _)

-- In a complete space, every shortest path defined on `[0, R)` has a limit at `R`.
example {X : Type*} [MetricSpace X] [CompleteSpace X] (hX : IsLengthSpace X)
    (hloc : ∀ y : X, ∃ r, 0 < r ∧ IsCompact (closedBall y r)) (p : X) :
    IsCompact (closedBall p 100) := by
  refine hX.isCompact_closedBall hloc p (fun R hR σ _ hσ ↦ ?_) 100
  refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
  refine ⟨σ '' Ioo (max 0 (R - ε)) R, image_mem_map (Ioo_mem_nhdsLT (max_lt hR (by linarith))), ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  have hs' := max_lt_iff.1 hs.1
  have ht' := max_lt_iff.1 ht.1
  rw [hσ s ⟨hs'.1.le, hs.2⟩ t ⟨ht'.1.le, ht.2⟩, abs_lt]
  constructor <;> linarith [hs.2, ht.2]

end MathlibExtTest.Topology.MetricSpace.CohnVossen
