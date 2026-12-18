/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.IntermediateFactor
import MathlibExt.Topology.Covering.Lemmas

open Set Function

-- A global section of a covering with locally connected base covers a clopen part of its
-- target. The unused sheets give empty fibres, so surjectivity cannot be built into the theorem.
example {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] [LocallyConnectedSpace Z]
    {g : Y → Z} (hg : IsCoveringMap g) (s : C(Z, Y)) (hs : g ∘ s = id) :
    IsCoveringMap s ∧ IsClopen (range s) := by
  have hcomp : IsCoveringMap (g ∘ s) := hs ▸ (Homeomorph.refl Z).isCoveringMap
  have h := hg.of_comp_of_locallyConnectedSpace hcomp s.continuous
  exact ⟨h, h.isClopen_range⟩

-- Normality applies even if the points are in different connected components. For discrete
-- spaces and a constant composite to a point, transpositions act transitively upstairs.
example {E Y : Type*} [TopologicalSpace E] [DiscreteTopology E] [TopologicalSpace Y]
    [DiscreteTopology Y] (f : E → Y) (a b : E) (h : f a = f b) : ∃ d : deck f, d • a = b := by
  classical
  let g : Y → Unit := fun _ ↦ ()
  have hg : IsCoveringMap g := .of_discreteTopology g
  apply (hg.normal_of_comp_of_locallyConnectedSpace (f := f) (.of_discreteTopology _)
    (continuous_of_discreteTopology) ?_).2 a b h
  intro u v _
  let D : E ≃ₜ E := ⟨Equiv.swap u v, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  exact ⟨⟨D, rfl⟩, Equiv.swap_apply_left u v⟩
