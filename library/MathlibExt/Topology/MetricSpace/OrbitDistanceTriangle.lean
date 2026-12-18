/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# The triangle inequality for orbit distances

For an isometric action of a group `G` on a pseudometric space, the distance between orbits
`inf_g dist x (g • z)` satisfies the triangle inequality.

## Main declarations

* `iInf_dist_smul_le_iInf_dist_smul_add_iInf_dist_smul`
-/

@[expose] public section

/-- For an isometric group action, `⨅ g, dist x (g • z) ≤ ⨅ g, dist x (g • y) + ⨅ g, dist y (g • z)`. -/
theorem iInf_dist_smul_le_iInf_dist_smul_add_iInf_dist_smul {S : Type*} [PseudoMetricSpace S]
    {G : Type*} [Group G] [MulAction G S]
    [IsIsometricSMul G S] (x y z : S) :
    ⨅ g : G, dist x (g • z) ≤ (⨅ g : G, dist x (g • y)) + (⨅ g : G, dist y (g • z)) := by
  have hbdd1 : BddBelow (Set.range (fun g : G => dist x (g • y))) :=
    ⟨0, by rintro _ ⟨g, rfl⟩; exact dist_nonneg⟩
  have hbdd2 : BddBelow (Set.range (fun g : G => dist y (g • z))) :=
    ⟨0, by rintro _ ⟨g, rfl⟩; exact dist_nonneg⟩
  have hbdd3 : BddBelow (Set.range (fun g : G => dist x (g • z))) :=
    ⟨0, by rintro _ ⟨g, rfl⟩; exact dist_nonneg⟩
  have key : ∀ g h : G, ⨅ k : G, dist x (k • z) ≤ dist x (g • y) + dist y (h • z) := by
    intro g h
    have h1 : ⨅ k : G, dist x (k • z) ≤ dist x ((g * h) • z) := ciInf_le hbdd3 (g * h)
    have h2 : dist x ((g * h) • z) ≤ dist x (g • y) + dist (g • y) ((g * h) • z) :=
      dist_triangle _ _ _
    have h3 : dist (g • y) ((g * h) • z) = dist y (h • z) := by
      rw [mul_smul]
      exact dist_smul g y (h • z)
    linarith
  have step : ∀ g : G, (⨅ k : G, dist x (k • z)) ≤ dist x (g • y) + (⨅ h : G, dist y (h • z)) := by
    intro g
    have hle : ∀ h : G, (⨅ k : G, dist x (k • z)) - dist x (g • y) ≤ dist y (h • z) := by
      intro h
      linarith [key g h]
    have hci : (⨅ k : G, dist x (k • z)) - dist x (g • y) ≤ ⨅ h : G, dist y (h • z) :=
      le_ciInf hle
    linarith
  have final : (⨅ k : G, dist x (k • z)) - (⨅ h : G, dist y (h • z)) ≤ ⨅ g : G, dist x (g • y) := by
    apply le_ciInf
    intro g
    linarith [step g]
  linarith
