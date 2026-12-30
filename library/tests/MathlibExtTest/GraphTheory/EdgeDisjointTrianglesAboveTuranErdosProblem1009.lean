/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.EdgeDisjointTrianglesAboveTuranErdosProblem1009

/-! # Tests for edge-disjoint triangles above the Turán number -/

namespace MathlibExt.GraphTheory.EdgeDisjointTrianglesAboveTuranErdosProblem1009Wanted

open Finset

-- With c = 1, a single constant works for all sufficiently large orders.
example : ∃ m : ℕ, ∀ n > m, ∀ G : SimpleGraph (Fin n),
    n ^ 2 / 4 + m ≤ G.edgeSet.ncard → ∃ s, G.IsNClique 3 s := by
  obtain ⟨f, hf⟩ := edgeDisjointTrianglesAboveTuran_holds 1 zero_lt_one
  refine ⟨f + 1, ?_⟩
  intro n hn G he
  obtain ⟨T, hT, _, hsize⟩ := hf n (f + 1) G he (by rw [one_mul]; exact_mod_cast hn)
  obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < #T)
  exact ⟨s, hT s hs⟩

-- Sharing a vertex is allowed; sharing an edge is not.
example : (({0, 1, 2} : Finset (Fin 5)) ∩ {0, 3, 4}).card ≤ 1 ∧
    ¬ (({0, 1, 2} : Finset (Fin 5)) ∩ {0, 1, 4}).card ≤ 1 := by
  decide +kernel

end MathlibExt.GraphTheory.EdgeDisjointTrianglesAboveTuranErdosProblem1009Wanted
