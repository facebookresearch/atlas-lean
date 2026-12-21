/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CompactManifoldEmbedding
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Embeddings of compact topological manifolds: connected targets and sharp hypotheses -/

open Set Function Topology

private abbrev Line := EuclideanSpace ℝ (Fin 1)

-- Different real models of the same dimension suffice: there is no continuous injection from the
-- circle to the real line.
example (f : C(Circle, ℝ)) : ¬ Injective f := by
  intro hi
  have d : Module.finrank ℝ Line = Module.finrank ℝ ℝ := by simp [Line]
  have h := ChartedSpace.isHomeomorph_of_compact_of_preconnected Line ℝ d f.continuous hi
  exact noncompact_univ ℝ (h.surjective.range_eq ▸ isCompact_range f.continuous)

-- A whole connected component is attained even when the target is disconnected. The inclusion
-- of the left circle in two circles is not surjective, as witnessed by the right-hand point 1.
example (x : Circle) :
    connectedComponent (Sum.inl x : Circle ⊕ Circle) = range (Sum.inl : Circle → Circle ⊕ Circle) ∧
    ¬ Surjective (Sum.inl : Circle → Circle ⊕ Circle) := by
  constructor
  · have h := ChartedSpace.image_connectedComponent_of_compact_injection Line Line rfl
      (N := Circle ⊕ Circle) continuous_inl Sum.inl_injective x
    simpa only [PreconnectedSpace.connectedComponent_eq_univ x, image_univ] using h.symm
  · intro h
    obtain ⟨_, e⟩ := h (.inr 1)
    cases e

-- For an arbitrary continuous injection of the disjoint union into itself, both circles
-- must be covered; this is stronger than the connected-target statement.
example (f : C(Circle ⊕ Circle, Circle ⊕ Circle)) (hi : Injective f) :
    ∃ y, f y = Sum.inr (1 : Circle) :=
  (ChartedSpace.isHomeomorph_compact_self_injection Line f.continuous hi).surjective _

-- The empty manifold can embed into a connected circle without covering it. The component-count
-- criterion still works and detects that the counts differ.
example : Nat.card (ConnectedComponents Empty) ≠ Nat.card (ConnectedComponents Circle) := by
  let _ := ChartedSpace.empty Line Empty
  let f : Empty → Circle := Empty.elim
  have hc : Continuous f := continuous_of_discreteTopology
  have hi : Injective f := fun x => x.elim
  intro h
  have he := (ChartedSpace.isHomeomorph_iff_card_components Line Line rfl hc hi).mpr h
  obtain ⟨x, _⟩ := he.surjective 1
  exact x.elim

-- A compact manifold with boundary can embed properly into itself: t ↦ t/2 on [0,1].
example : ∃ f : C(unitInterval, unitInterval), Injective f ∧ ¬ Surjective f := by
  let f : C(unitInterval, unitInterval) :=
    ⟨fun x => ⟨(x : ℝ) / 2, ⟨by linarith [x.property.1], by linarith [x.property.2]⟩⟩, by fun_prop⟩
  refine ⟨f, fun x y h => Subtype.ext ?_, fun h => ?_⟩
  · have eq := congrArg (fun t : unitInterval => (t : ℝ)) h
    change (x : ℝ) / 2 = (y : ℝ) / 2 at eq
    linarith
  · obtain ⟨x, e⟩ := h 1
    have eq := congrArg (fun t : unitInterval => (t : ℝ)) e
    change (x : ℝ) / 2 = 1 at eq
    linarith [x.property.2]
