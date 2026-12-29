/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SuccinctRank

/-!
# Tests for succinct rank structures

* On the array `1 0 1 1`, `Rank` takes the values `0, 1, 1, 2, 3`, and `Select(2) = 3`.
* With one-bit cells and `n` probes the optimal redundancy is `0` (`optimalRedundancy_one_self`),
  and so is every larger budget (`HasSuccinctRankStructure.mono`).
* A succinct rank structure for arrays of length `8` in two-bit cells needs at least four cells
  (`IsSuccinctRankStructure.le_mul`).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.CellProbe.SuccinctRankTests

open Cslib.Algorithms.Lean.CellProbe Cslib.Algorithms.Lean.CellProbe.SuccinctRank

/-- The array `1 0 1 1`: only the second bit is `0`. -/
def A₀ : Fin 4 → Bool := fun i => decide (i.val ≠ 1)

example : rank A₀ 1 = 1 ∧ rank A₀ 2 = 1 ∧ rank A₀ 3 = 2 ∧ rank A₀ 4 = 3 := by
  simp [rank, Finset.sum_range_succ, A₀]

example : IsSelectAnswer A₀ 2 3 := by
  simp [IsSelectAnswer, rank, Finset.sum_range_succ, A₀]

example : optimalRedundancy 5 1 5 = 0 := optimalRedundancy_one_self 5

example : optimalRedundancy 5 1 7 = 0 :=
  le_antisymm
    (by simpa using optimalRedundancy_le ((hasSuccinctRankStructure_plain 5).mono le_rfl
      (by decide : 5 ≤ 7)))
    bot_le

example {r t S : ℕ} {enc : (Fin 8 → Bool) → Memory S 2} {query : ℕ → Program S 2 ℕ}
    (h : IsSuccinctRankStructure 8 2 r t S enc query) : 4 ≤ S := by
  have := h.le_mul
  omega

end Cslib.Algorithms.Lean.CellProbe.SuccinctRankTests
