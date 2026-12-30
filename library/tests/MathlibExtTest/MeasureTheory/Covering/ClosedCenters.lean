/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Covering.ClosedCenters

/-! # Covers of a punctured interval by balls containing its missing point -/

open Metric Set

local notation "E" => EuclideanSpace ℝ (Fin 1)

/-- The radii may be unbounded. With zero extra radius the balls meet at a boundary point.
The origin is not a center, but the overlap bound there forces a finite cover. Disjointness
of the closed balls also forces each layer to contain at most one ball. -/
example (f : E → ℝ) :
    let A := ball (0 : E) 1 \ {0}
    let F := (fun x : E => closedBall x (dist x 0 + |f x|)) '' A
    (∃ G ⊆ F, G.Finite ∧ A ⊆ ⋃₀ G) ∧
    ∃ Q : ℕ, 0 < Q ∧ ∃ S : Fin Q → Set (Set E),
      (∀ i, S i ⊆ F ∧ (S i).Subsingleton) ∧ A ⊆ ⋃ i, ⋃₀ S i := by
  intro A F
  have hpos (x : E) (hx : x ∈ A) : 0 < dist x 0 + |f x| :=
    add_pos_of_pos_of_nonneg (dist_pos.mpr hx.2) (abs_nonneg _)
  have hzero : ∀ B ∈ F, (0 : E) ∈ B := by
    rintro _ ⟨x, _, rfl⟩
    exact mem_closedBall'.mpr (le_add_of_nonneg_right (abs_nonneg _))
  obtain ⟨P, Q, _, hQ, cover⟩ := ClosedCenters.cover 1 le_rfl
  have hA : Bornology.IsBounded A := isBounded_ball.subset fun _ h => h.1
  have hF : ∀ B ∈ F, ∃ x r, 0 < r ∧ B = closedBall x r := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, _, hpos x hx, rfl⟩
  obtain ⟨⟨G, hG, _, hcov, hov⟩, S, hS, hcovS⟩ :=
    cover A hA F hF fun x hx => ⟨_, hpos x hx, ⟨x, hx, rfl⟩⟩
  refine ⟨⟨G, hG, (hov 0).1.subset ?_, hcov⟩, Q, hQ, S, fun i => ⟨(hS i).1, ?_⟩, hcovS⟩
  · exact fun B hB => ⟨hB, hzero B (hG hB)⟩
  · intro B hB C hC
    exact (hS i).2.2.elim_set hB hC 0 (hzero B ((hS i).1 hB)) (hzero C ((hS i).1 hC))
