/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.CriticalBipartiteDistanceBinomial

open MathlibExt.GraphTheory.CriticalGraphBipartiteDistanceErdosProblem744Wanted

-- At the smallest admissible chromatic number, three internal edges give six ordered pairs.
example : ∀ᶠ n : ℕ in Filter.atTop, ∃ G : SimpleGraph (Fin n), IsCritical G 4 ∧
    ∃ c : Fin n → Bool, monochromaticPairs G c = 6 := by
  filter_upwards [criticalBipartiteDistanceEventuallyBinomial_holds 4 (by decide)] with n h
  obtain ⟨⟨G, hG, c, hc⟩, lower⟩ := h
  exact ⟨G, hG, c, le_antisymm hc (lower G hG c)⟩
