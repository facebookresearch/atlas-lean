/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SimplePolygonComplementComponents
import MathlibExt.Geometry.PolygonRaySeparation
import Mathlib.Order.SuccPred.ENat

/-! Tests for the complement of the union of cyclic polygon edges. -/

open EuclideanGeometry MathlibExt.Geometry.SegmentVisibilityShared Set

-- At the minimum vertex count the boundary still includes the segment from vertex 2 to 0.
example {v : Fin 3 → ℝ × ℝ} (hsimple : IsSimplePolygon v) :
    ENat.card (ConnectedComponents ↥(segment ℝ (v 0) (v 1) ∪ segment ℝ (v 1) (v 2) ∪
      segment ℝ (v 2) (v 0))ᶜ) ≤ 2 := by
  have h : (⋃ i, edge v i) = segment ℝ (v 0) (v 1) ∪ segment ℝ (v 1) (v 2) ∪
      segment ℝ (v 2) (v 0) := by
    ext p
    simp [edge, Fin.exists_fin_succ, finRotate_apply, or_assoc]
  rw [← h]
  exact simplePolygon_complement_components_le_two hsimple

-- Vertical-ray separation gives two distinct classes of the very same component quotient.
example {n : ℕ} {v : Fin n → ℝ × ℝ} (hsimple : IsSimplePolygon v) :
    ENat.card (ConnectedComponents ↥(⋃ i, edge v i)ᶜ) = 2 := by
  refine le_antisymm (simplePolygon_complement_components_le_two hsimple) ?_
  apply (ENat.add_one_le_iff ENat.one_ne_top).2
  apply (ENat.one_lt_card_iff_nontrivial _).2
  obtain ⟨p, q, hp, hq, _, hne⟩ := (simplePolygon_verticalRayParity_separation hsimple).2.2
  refine ⟨ConnectedComponents.mk ⟨p, hp.1⟩, ConnectedComponents.mk ⟨q, hq.1⟩, fun heq ↦ hne ?_⟩
  rw [connectedComponentIn_eq_image hp.1, connectedComponentIn_eq_image hq.1,
    ConnectedComponents.coe_eq_coe.mp heq]
