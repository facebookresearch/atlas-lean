/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ErdosProblem58

/-! # Tests for the odd-cycle-length bound -/

open SimpleGraph

namespace MathlibExt.GraphTheory.ErdosProblem58Wanted

-- With no odd cycles, tightness means the graph has an edge.
example {V : Type*} (G : SimpleGraph V) (h : G.oddCycleLengths = ∅) :
    G.chromaticNumber = 2 ↔ G ≠ ⊥ := by
  have hc := (conjecture_holds G 0 (by simp [h]) (by simp [h])).2
  simpa [← not_cliqueFree_iff_top_isContained, cliqueFree_two] using hc

-- The result applies to arbitrary vertex types, not just finite ones.
example (G : SimpleGraph ℕ) (h : G.oddCycleLengths ⊆ {3}) : G.Colorable 4 := by
  have hc := (conjecture_holds G 1 ((Set.finite_singleton 3).subset h)
    (by simpa using Set.ncard_le_ncard h)).1
  apply chromaticNumber_le_iff_colorable.mp
  have he : ((4 : ℕ) : ℕ∞) = 2 * ((1 : ℕ) : ℕ∞) + 2 := by
    exact_mod_cast (show 4 = 2 * 1 + 2 by decide)
  rw [he]
  exact hc

end MathlibExt.GraphTheory.ErdosProblem58Wanted
