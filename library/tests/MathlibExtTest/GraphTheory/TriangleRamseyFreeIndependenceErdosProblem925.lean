/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.TriangleRamseyFreeIndependenceErdosProblem925

open MathlibExt.GraphTheory.TriangleRamseyFreeIndependenceErdosProblem925Wanted

/-! Any proposed constants fail above any prescribed cutoff. -/

example (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c) (N : ℕ) :
    ∃ n ≥ N, ∃ G H : SimpleGraph (Fin n), G.CliqueFree 3 ∧ H.CliqueFree 3 ∧
      ∀ s : Finset (Fin n), (G ⊔ H).IsIndepSet s → (s.card : ℝ) < c * n ^ (1 / 3 + δ) := by
  by_contra! h
  apply nonRamseyTriangleLargeIndependentSet_refuted
  refine ⟨δ, hδ, c, hc, Filter.eventually_atTop.2 ⟨N, ?_⟩⟩
  rintro n hn _ ⟨G, H, hG, hH, rfl⟩
  exact h n hn G H hG hH
