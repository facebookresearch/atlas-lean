/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.CofibrationRetraction

/-!
# Tests of the cylinder retraction criterion
-/

open Set Topology
open scoped unitInterval

namespace MathlibExtTest.CofibrationRetraction

universe u v

-- A singleton in an indiscrete space has the extension property, even if it is not closed:
-- at positive time, project the entire space to the distinguished point.
example {X : Type u} [TopologicalSpace X] [IndiscreteTopology X] (a : X) :
    ({a} : Set X).HasHomotopyExtensionProperty.{u, v} := by
  classical
  let g (p : I × X) : X := if p.1 = 0 then p.2 else a
  have hg (p : I × X) : (p.1, g p) ∈ ({a} : Set X).cylinderBase := by
    by_cases ht : p.1 = 0
    · exact Or.inl ht
    · exact Or.inr (by simp [g, ht])
  let r : C(I × X, ({a} : Set X).cylinderBase) := ⟨fun p ↦ ⟨(p.1, g p), hg p⟩,
    (continuous_fst.prodMk continuous_of_indiscreteTopology).subtype_mk _⟩
  apply HasHomotopyExtensionProperty.of_cylinder_retraction r
  rintro ⟨⟨t, x⟩, h⟩
  apply Subtype.ext
  change (t, if t = 0 then x else a) = (t, x)
  by_cases ht : t = 0
  · simp [ht]
  · have hx : x = a := h.resolve_left ht
    simp [ht, hx]

-- In contrast, the open positive ray is not a cofibration in the real line.
example : ¬ (Ioi (0 : ℝ)).HasHomotopyExtensionProperty.{0, 0} := by
  intro h
  have hzero : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact le_rfl
  rw [h.isClosed.closure_eq] at hzero
  exact (lt_irrefl (0 : ℝ)) hzero

-- The empty-subspace case uses just the projection onto the bottom of the cylinder.
example {X : Type u} [TopologicalSpace X] : (∅ : Set X).HasHomotopyExtensionProperty.{u, v} := by
  let r : C(I × X, (∅ : Set X).cylinderBase) := ⟨fun p ↦ ⟨(0, p.2), Or.inl rfl⟩,
    (continuous_const.prodMk continuous_snd).subtype_mk _⟩
  apply HasHomotopyExtensionProperty.of_cylinder_retraction r
  rintro ⟨⟨t, x⟩, ht | hx⟩
  · change t = 0 at ht
    subst t; rfl
  · exact hx.elim

end MathlibExtTest.CofibrationRetraction
