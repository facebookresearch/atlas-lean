/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.OrbitProjectionDeck
import MathlibExt.Topology.Covering.DeckTransformations

open Set MulAction

-- The regular left action on a discrete group has a normal orbit covering, without assuming
-- that the total space is path-connected. No finiteness assumption is needed either.
example (G : Type*) [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    let p := Quotient.mk (orbitRel G G)
    IsCoveringMap p ∧ ∀ x y : G, p x = p y → ∃ d : deck p, d • x = y := by
  apply orbitProjection_normal
  intro x
  refine ⟨{x}, isOpen_discrete _, mem_singleton _, fun g h hne ↦ ?_⟩
  simpa [Set.image_singleton, smul_eq_mul] using hne

-- The inverse identifies a deck transformation with the unique group element that agrees with
-- it at one chosen point. In particular the equivalence does not just give a cardinality.
example {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] [ContinuousConstSMul G E]
    [PathConnectedSpace E] (hU : ∀ x : E, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      Pairwise (fun g h : G ↦ Disjoint ((g • ·) '' U) ((h • ·) '' U)))
    (d : deck (Quotient.mk (orbitRel G E))) (x : E) (g : G) :
    (orbitProjectionDeckEquiv hU).symm d = g ↔ d • x = g • x := by
  rw [MulEquiv.symm_apply_eq]
  constructor
  · rintro rfl
    exact orbitProjectionDeckEquiv_smul hU g x
  · intro h
    apply (orbitProjection_normal hU).1.deck_eq_of_smul_eq (e := x)
    simpa only [orbitProjectionDeckEquiv_smul] using h
