/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Online.OnlineVertexCover

/-!
# Tests for covering edges online

* On the path $0 - 1 - 2$, taking both ends gives the cover $\{0, 1\}$, twice the vertex cover
  $\{1\}$.
* Taking both ends, like every valid deterministic rule, takes at least $6$ vertices on some edges
  with a vertex cover of $3$ vertices.

Every hypothesis of the statements is proved.
-/

open Cslib.Algorithms.Lean.Online.OnlineVertexCover

namespace CSLibExtTest.Algorithms.Lean.Online.OnlineVertexCover

-- The path `0 - 1 - 2`.
example : cover bothEnds [((0 : ℕ), 1), (1, 2)] = {0, 1} := by
  rw [cover_bothEnds]
  decide

example : (cover bothEnds [((0 : ℕ), 1), (1, 2)]).card ≤ 2 * ({1} : Finset ℕ).card :=
  card_cover_bothEnds_le (by decide) (by decide)

-- Three gadgets.
example : ∃ E : List (ℕ × ℕ), (∀ e ∈ E, e.1 ≠ e.2) ∧
    (∃ D : Finset ℕ, D.card = 3 ∧ ∀ e ∈ E, e.1 ∈ D ∨ e.2 ∈ D) ∧
    2 * 3 ≤ (cover bothEnds E).card :=
  exists_two_mul_le_card_cover bothEnds bothEnds_isValid 3

end CSLibExtTest.Algorithms.Lean.Online.OnlineVertexCover
