/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Relativity.RindlerCoordinates

/-!
# Tests of the Rindler chart

## i. Coordinate identities, observers and the common edge
-/

open WantedExt.Physics

noncomputable section

variable (c : SpeedOfLight)

-- Inverse recovery uses only the public chart interface.
example (q : RindlerEvent) (hq : q ∈ rindlerDomain) :
    rindlerInverse c (rindlerMap c q) = q := by
  let d := rindler_coordinates c
  have hs : q ∈ d.chart.source := by rwa [d.source_eq]
  have ht : d.chart q ∈ rindlerWedge c := by rw [← d.target_eq]; exact d.chart.map_source hs
  rw [← d.map_eq hq, ← d.inverse_eq ht, d.chart.left_inv hs]

-- The coordinate directions of rapidity and radius are orthogonal.
example (q : RindlerEvent) (hq : q ∈ rindlerDomain) :
    let D := fderiv ℝ (⇑(rindler_coordinates c).chart) q
    rindlerMetric c (D (1, 0, 0, 0)) (D (0, 1, 0, 0)) = 0 := by
  dsimp only
  rw [(rindler_coordinates c).pullback_metric q hq]
  simp

-- A boost by the event's own rapidity leaves zero rapidity.
example (η ρ y z : ℝ) (hq : (η, ρ, y, z) ∈ rindlerDomain) :
    rindlerBoost c η ((rindler_coordinates c).chart (η, ρ, y, z)) =
      (rindler_coordinates c).chart (0, ρ, y, z) := by
  simpa only [sub_self] using ((rindler_coordinates c).boosts η).2.2.2 _ hq

-- The observer at unit radius has proper acceleration c², even at negative proper times.
example (s y z : ℝ) :
    let Γ := fun t : ℝ => (rindler_coordinates c).chart ((c : ℝ) * t, 1, y, z)
    Real.sqrt (rindlerMetric c (deriv (deriv Γ) s) (deriv (deriv Γ) s)) = (c : ℝ) ^ 2 := by
  simpa only [div_one] using
    (((rindler_coordinates c).observers 1 one_pos y z).2.2.2.2 s).2

-- The edge lies on the frontier, but cannot send a signal to the observer.
example (η y z : ℝ) :
    (0, 0, y, z) ∈ frontier (rindlerWedge c) ∧
    ¬rindlerCausal c (0, 0, y, z) ((rindler_coordinates c).chart (η, 1, y, z)) := by
  have h := (rindler_coordinates c).causality_horizons
  refine ⟨?_, h.2.1 _ 1 one_pos η y z (by simp)⟩
  rw [h.2.2.2.1]
  simp

#print axioms WantedExt.Physics.RindlerEvent
#print axioms WantedExt.Physics.rindlerWedge
#print axioms WantedExt.Physics.rindlerDomain
#print axioms WantedExt.Physics.rindlerMap
#print axioms WantedExt.Physics.rindlerInverse
#print axioms WantedExt.Physics.rindlerMetric
#print axioms WantedExt.Physics.rindlerBoost
#print axioms WantedExt.Physics.rindlerCausal
#print axioms WantedExt.Physics.AcceleratedChartData
#print axioms WantedExt.Physics.rindler_coordinates
