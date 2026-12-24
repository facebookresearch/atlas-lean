/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.NormalCovering
import Mathlib.Topology.Constructions.SumProd

open Set

namespace NormalCoveringTest

section Discrete

local instance : TopologicalSpace PUnit := ⊥
local instance : DiscreteTopology PUnit := ⟨rfl⟩
local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩

private def pointCover (_ : PUnit) : Bool := false

-- A covering can be normal even though the fibre over true is empty.
example : IsNormalCoveringMap pointCover ∧ ¬ Function.Surjective pointCover := by
  refine ⟨⟨IsCoveringMap.of_discreteTopology pointCover, ?_⟩, ?_⟩
  · intro x y _
    exact ⟨1, (one_smul (deck pointCover) x).trans (Subsingleton.elim x y)⟩
  · intro h
    obtain ⟨_, h⟩ := h true
    cases h

private def twoSheets (_ : Bool) : PUnit := PUnit.unit

-- A genuine two-point fibre is allowed; swapping its two distinct points is a deck map.
example : IsNormalCoveringMap twoSheets := by
  refine ⟨IsCoveringMap.of_discreteTopology twoSheets, ?_⟩
  intro x y _
  let h : Bool ≃ₜ Bool := (Equiv.swap x y).toHomeomorphOfDiscrete
  have hdeck : h ∈ deck twoSheets := rfl
  exact ⟨⟨h, hdeck⟩, Equiv.swap_apply_left x y⟩

end Discrete

section Failure

local instance : TopologicalSpace PUnit := ⊥
local instance : DiscreteTopology PUnit := ⟨rfl⟩
local instance : TopologicalSpace Bool := ⊤

private abbrev Mixed := PUnit ⊕ Bool
private def mixedFibre (_ : Mixed) : PUnit := PUnit.unit

-- This test isolates the fibre condition, without assuming this map is a covering.
-- A homeomorphism cannot send the isolated left point to either point of the indiscrete pair.
example : ¬ DeckTransitiveOnFibres mixedFibre := by
  intro h
  obtain ⟨g, hg⟩ := h (Sum.inl PUnit.unit) (Sum.inr false) rfl
  have hopen : IsOpen ({Sum.inl PUnit.unit} : Set Mixed) := by
    simpa only [image_singleton] using
      (isOpenMap_inl (Y := Bool) {PUnit.unit} (isOpen_discrete _))
  have heval : (g : Mixed ≃ₜ Mixed) (Sum.inl PUnit.unit) = Sum.inr false := hg
  have himage : IsOpen ({Sum.inr false} : Set Mixed) := by
    simpa only [image_singleton, heval] using (g : Mixed ≃ₜ Mixed).isOpenMap _ hopen
  have hpre : (Sum.inr : Bool → Mixed) ⁻¹' {Sum.inr false} = {false} := by
    ext b
    simp
  have hfalse := (isOpen_sum_iff.mp himage).2
  rw [hpre] at hfalse
  rcases (TopologicalSpace.isOpen_top_iff {false}).mp hfalse with hempty | huniv
  · have hmem : false ∈ ({false} : Set Bool) := by simp
    simp [hempty] at hmem
  · have hmem : true ∈ ({false} : Set Bool) := huniv.symm ▸ mem_univ _
    simp at hmem

-- The constant map from the indiscrete pair is deck-transitive but is not a covering.
example : ¬ IsNormalCoveringMap (fun _ : Bool ↦ PUnit.unit) := by
  let p : Bool → PUnit := fun _ ↦ PUnit.unit
  change ¬ IsNormalCoveringMap p
  intro hn
  have hp : IsCoveringMap p := hn.1
  let _ : DiscreteTopology (p ⁻¹' {PUnit.unit}) := (hp PUnit.unit).discreteTopology_fiber
  let j (b : Bool) : p ⁻¹' {PUnit.unit} := ⟨b, rfl⟩
  have hj : Continuous j := continuous_id.subtype_mk _
  have hpre : j ⁻¹' {j false} = {false} := by
    ext b
    change j b = j false ↔ b = false
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ congrArg j h⟩
  have hopen := (isOpen_discrete ({j false} : Set (p ⁻¹' {PUnit.unit}))).preimage hj
  rw [hpre] at hopen
  rcases (TopologicalSpace.isOpen_top_iff {false}).mp hopen with hempty | huniv
  · have hmem : false ∈ ({false} : Set Bool) := by simp
    simp [hempty] at hmem
  · have hmem : true ∈ ({false} : Set Bool) := huniv.symm ▸ mem_univ _
    simp at hmem

end Failure

end NormalCoveringTest
