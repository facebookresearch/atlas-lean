/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.MeasureTheory.Measure.Count
import MathlibExt.Combinatorics.JaccardEvent
import MathlibExt.Topology.MetricSpace.OrbitDistance

/-! # Fixed and optimized distance checks -/

open Set TopologicalSpace MeasureTheory JaccardLattice

local instance : (Measure.count : Measure (Fin 2)).IsOpenPosMeasure :=
  ⟨fun _ _ hn hz => hn.ne_empty (Measure.count_eq_zero_iff.mp hz)⟩

private def atom (a : Fin 2) : Event (Measure.count : Measure (Fin 2)) :=
  ⟨⟨{a}, isClopen_discrete _⟩, singleton_nonempty _⟩

example : dist (atom 0) (atom 1) = 1 := by
  rw [Event.dist_eq]
  have h : (atom 0).carrier ∩ (atom 1).carrier = ∅ := by
    change ({0} : Set (Fin 2)) ∩ {1} = ∅
    exact Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton.mpr (by decide))
  rw [h]
  simp

-- A trivial action does not collapse distinct points.
example {X : Type*} [MetricSpace X] (x y : X) :
    IsometryEquiv.orbitDist (1 : Unit →* (X ≃ᵢ X)) x y = dist x y := by
  simp [IsometryEquiv.orbitDist]
