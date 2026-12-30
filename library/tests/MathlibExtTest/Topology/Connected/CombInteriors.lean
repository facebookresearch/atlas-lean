/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Connected.CombInteriors

/-! # Interior, connectedness, and the two maps of the horizontal retraction -/

open Set Topology ContinuousMap

namespace CombInteriorsTest

-- Lebl I v6.3, §7.2, Exercise 7.2.11(b), p. 272. The example has a nonempty interior
-- which is disconnected, not merely the empty interior of a segment.
example : ∃ W : Set (ℝ × ℝ), IsConnected W ∧ (interior W).Nonempty ∧
    ¬ IsConnected (interior W) := by
  obtain ⟨W, _, hc, hi⟩ := exists_compact_contractible_plane_set_disconnected_interior
  refine ⟨W, isConnected_iff_connectedSpace.mpr inferInstance, ?_, fun h ↦ hi h.isPreconnected⟩
  by_contra! he
  exact hi (he ▸ isPreconnected_empty)

-- Arbitrarily prescribed open horizontal cross-sections are possible for the interior.
example (U : Set ℝ) (hU : IsOpen U) :
    interior (U ×ˢ Icc (-1 : ℝ) 1 ∪ (univ : Set ℝ) ×ˢ {0}) = U ×ˢ Ioo (-1 : ℝ) 1 := by
  rw [interior_strips_union_axis, hU.interior_eq]

-- A disconnected horizontal base by itself still has empty interior.
example : interior (({-1, 1} : Set ℝ) ×ˢ ({0} : Set ℝ)) = ∅ := by
  simpa using interior_strips_union_axis (∅ : Set ℝ) ({-1, 1} : Set ℝ)

-- Projection and inclusion retain their actual coordinates; they are not arbitrary maps
-- between two spaces that happen to have the same homotopy type.
example {X : Type*} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B)
    (p : ↥(A ×ˢ Icc (-1 : ℝ) 1 ∪ B ×ˢ {0})) (x : B) :
    ((stripsAxisHomotopyEquiv h p : B) : X) = p.val.1 ∧
      ((stripsAxisHomotopyEquiv h).invFun x).val = (x.val, 0) := ⟨rfl, rfl⟩

-- The base and strip support may even be disjoint in the interior formula; only the homotopy
-- equivalence requires inclusion.
example : interior (Icc (1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1 ∪ ({0} : Set ℝ) ×ˢ {0}) =
    Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1 := by rw [interior_strips_union_axis, interior_Icc]

end CombInteriorsTest
