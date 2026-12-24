/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Physics.MinkowskiConformalCompactification

open WantedExt.Physics

-- Projectivizing the representatives with U = 1 does not identify distinct spacetime points.
example (x y : Minkowski) : iota x = iota y ↔ x = y := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hEmb, _⟩ := minkowski_conformal_compactification
  exact hEmb.isEmbedding.injective.eq_iff

-- No finite point lies on the light cone of the distinguished point at infinity.
example (x : Minkowski) : ¬ NullSeparated (iota x).val pointAtInfinity := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hInf, _⟩ :=
    minkowski_conformal_compactification
  intro h
  have hx : iota x ∈ (Set.range iota)ᶜ := hInf ▸ h
  exact hx (Set.mem_range_self x)

-- The negative identity is in the identity component and fixes every projective null line.
example : ∃ g : O24, g ∈ Subgroup.connectedComponentOfOne O24 ∧
    (∀ X, equivOf g.val X = -X) ∧ ∀ p, o24Act g p = p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hComponent, _⟩ :=
    minkowski_conformal_compactification
  obtain ⟨g, hneg, hg, hker, _⟩ := hComponent
  exact ⟨g, hg, hneg, (hker g hg).2 (Or.inr rfl)⟩
