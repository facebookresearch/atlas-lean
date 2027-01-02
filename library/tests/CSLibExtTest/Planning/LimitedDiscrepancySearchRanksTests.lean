/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.LimitedDiscrepancySearchRanks

/-!
# Tests for the leaves visited by depth-first and improved limited discrepancy search

* At depth $30$, depth-first search visits $805306369$ leaves up to the leaf with discrepancies at
  the first two levels and $4$ up to the leaf with discrepancies at the last two levels; improved
  limited discrepancy search visits $466$ and $32$.
* At depth $0$, depth-first search visits $1$ leaf up to the single leaf.
* At depth $3$, improved limited discrepancy search visits between $2$ and $4$ leaves up to the
  leaf with a discrepancy at the middle level only.

The examples have no hypothesis.
-/

open Finset Cslib.Planning.LimitedDiscrepancy

namespace CSLibExtTest.Planning.LimitedDiscrepancySearchRanks

-- Depth-first search at depth 30, discrepancies at the first two levels.
example : (dfsOrder 30).idxOf (fun j : Fin 30 => decide ((j : ℕ) < 2)) + 1 = 805306369 := by
  rw [idxOf_dfsOrder]
  simp [Fin.sum_univ_succ]

-- Depth-first search at depth 30, discrepancies at the last two levels.
example : (dfsOrder 30).idxOf (fun j : Fin 30 => decide (28 ≤ (j : ℕ))) + 1 = 4 := by
  rw [idxOf_dfsOrder]
  simp [Fin.sum_univ_succ]

-- Improved limited discrepancy search at depth 30, discrepancies at the first two levels.
example : (ildsOrder 30).idxOf (fun j : Fin 30 => decide ((j : ℕ) < 2)) + 1 = 466 := by
  rw [(idxOf_ildsOrder_attained (d := 30) (k := 2) (by norm_num)).1]
  simp [sum_range_succ, Nat.choose_two_right]

-- Improved limited discrepancy search at depth 30, discrepancies at the last two levels.
example : (ildsOrder 30).idxOf (fun j : Fin 30 => decide (28 ≤ (j : ℕ))) + 1 = 32 := by
  have h := (idxOf_ildsOrder_attained (d := 30) (k := 2) (by norm_num)).2
  rw [show (30 : ℕ) - 2 = 28 by norm_num] at h
  rw [h]
  simp [sum_range_succ]

-- Depth 0: the single leaf is the first one visited.
example (w : Fin 0 → Bool) : (dfsOrder 0).idxOf w + 1 = 1 := by
  rw [idxOf_dfsOrder]
  simp

-- Depth 3, a discrepancy at the middle level only.
example : 2 ≤ (ildsOrder 3).idxOf ![false, true, false] + 1 ∧
    (ildsOrder 3).idxOf ![false, true, false] + 1 ≤ 4 := by
  have hk : discrepancies ![false, true, false] = 1 := by decide
  have h := idxOf_ildsOrder_bounds ![false, true, false]
  rw [hk] at h
  simpa [sum_range_succ] using h

end CSLibExtTest.Planning.LimitedDiscrepancySearchRanks
