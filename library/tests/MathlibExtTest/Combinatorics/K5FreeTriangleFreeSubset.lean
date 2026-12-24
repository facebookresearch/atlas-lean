/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.K5FreeTriangleFreeSubset
import Mathlib.Tactic.NormNum

open Filter SimpleGraph MathlibExt.Combinatorics.K5FreeTriangleFreeSubsetWanted

namespace MathlibExtTest.Combinatorics.K5FreeTriangleFreeSubset

-- A fixed positive density works for arbitrarily large graphs at the one-percent threshold.
open scoped Classical in
example : ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ G : SimpleGraph (Fin n),
    G.CliqueFree 5 ∧ δ * (n : ℝ) ^ 2 ≤ G.edgeFinset.card ∧
      ∀ S : Finset (Fin n), (1 / 100 : ℝ) * n ≤ S.card →
        ¬ G.CliqueFreeOn (S : Set (Fin n)) 3 := by
  by_contra! h
  apply conjecture_refuted
  intro δ hδ
  obtain ⟨N, hN⟩ := h δ hδ
  exact ⟨1 / 100, by norm_num, eventually_atTop.mpr ⟨N, hN⟩⟩

end MathlibExtTest.Combinatorics.K5FreeTriangleFreeSubset
