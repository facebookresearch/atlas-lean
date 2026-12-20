/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.PolygonComplementComponents
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Regression tests for the two-cover component bounds. -/

open EuclideanGeometry Set

-- No outside point contributes a spurious empty component.
example : ENat.card (ConnectedComponents (∅ : Set Bool)) = 0 :=
  (ENat.card_eq_zero_iff_empty _).mpr (ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance)

-- A discrete pair attains two, not one (and not three with an empty component).
example : ENat.card (ConnectedComponents (univ : Set Bool)) = 2 := by
  have hinj : Function.Injective
      (ConnectedComponents.mk : ↥(univ : Set Bool) → ConnectedComponents ↥(univ : Set Bool)) :=
    fun x y h => by simpa using ConnectedComponents.coe_eq_coe.mp h
  rw [← ENat.card_congr (Equiv.ofBijective _ ⟨hinj, ConnectedComponents.surjective_coe⟩),
    ENat.card_congr (Equiv.Set.univ Bool)]
  simp [Fintype.card_bool]

-- The two covers need not be disjoint: both can consist of the same cell.
example {X : Type*} [TopologicalSpace X] (x : X) :
    ENat.card (ConnectedComponents
      ↥((⋃ _ : Unit, ({x} : Set X)) ∪ (⋃ _ : Unit, ({x} : Set X)))) ≤ 2 :=
  connectedComponents_cells_le_two _ _ (fun _ => isPreconnected_singleton)
    (fun _ => isPreconnected_singleton) (fun _ _ => .refl) (fun _ _ => .refl)
