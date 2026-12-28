/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ConvexHomothetThreeColoring

open MathlibExt.Geometry.ConvexHomothetThreeColoringWanted

-- The unrestricted image operation admits the degenerate ratio, but the coloring
-- problem only tests positive ratios.
example (D : Set Point) (hD : D.Nonempty) (a : Point) : homothet D a 0 = {a} := by
  simp [homothet, hD.image_const]

example (D : Set Point) : homothet D 0 1 = D := by
  simp [homothet]

-- A proposed threshold for two colors cannot work either: a third color may go unused.
example (h : ∀ D : Set Point, Convex ℝ D → ∃ m : ℕ, 0 < m ∧
    ∀ S : Finset Point, ∃ c : S → Fin 2, ∀ a r, 0 < r →
      m ≤ ((S : Set Point) ∩ homothet D a r).ncard →
        ∃ x y : S, (x : Point) ∈ homothet D a r ∧ (y : Point) ∈ homothet D a r ∧
          c x ≠ c y) : False := by
  apply conjecture_refuted
  intro D hD
  obtain ⟨m, hm, hS⟩ := h D hD
  refine ⟨m, hm, fun S ↦ ?_⟩
  obtain ⟨c, hc⟩ := hS S
  refine ⟨fun x ↦ (c x).castSucc, fun a r hr hcard ↦ ?_⟩
  obtain ⟨x, y, hx, hy, hne⟩ := hc a r hr hcard
  exact ⟨x, y, hx, hy, (Fin.castSucc_injective 2).ne hne⟩
