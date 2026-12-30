/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Online.ForestColoring

/-!
# Tests for the online coloring of forests

* First-Fit colors the path of two vertices, revealed in order, with the colors $0$ and $1$.
* First-Fit on its own adversary: for $k = 3$ there is a forest with $4$ vertices, revealed in some
  order, on which First-Fit uses exactly $3 = \log_2 4 + 1$ colors, so the two bounds meet.
* With no vertex, First-Fit uses no color.

Every hypothesis of the statements is proved.
-/

open Cslib.Algorithms.Lean.Online.ForestColoring

namespace CSLibExtTest.Algorithms.Lean.Online.ForestColoring

-- The path of two vertices.
example : colors firstFit [∅, {0}] = [0, 1] := by
  simp [colors, history, firstFit, usedColors, Nat.find_eq_iff]

-- The lower bound against First-Fit meets the upper bound.
example : ∃ G : List (Finset ℕ), G.length = 4 ∧ IsArrival G ∧ (graph G).IsAcyclic ∧
    (colors firstFit G).toFinset.card = 3 := by
  obtain ⟨G, hlen, hG, hF, hk⟩ :=
    exists_le_card_colors firstFit firstFit_isProper (k := 3) (by decide)
  refine ⟨G, by simpa using hlen, hG, hF, le_antisymm ?_ hk⟩
  have := card_colors_firstFit_le hG hF
  rwa [hlen, Nat.log_pow (by decide)] at this

-- No vertex, no color.
example : (colors firstFit []).toFinset.card = 0 := by
  simp [colors, history]

end CSLibExtTest.Algorithms.Lean.Online.ForestColoring
