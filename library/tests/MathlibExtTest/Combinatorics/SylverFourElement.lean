/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SylverFourElement

/-! # Losing odd-pair positions and a legal move in the layer with even generator 14 -/

open MetaMathlibExt

-- 6 is a genuine further move on the board {4,9,15,14}, not a redundant generator.
-- Its addition to this P-position must leave an N-position.
example : IsSylverNPosition (insert 6 ({4, 9, 15, 14} : Set ℕ)) := by
  have p := (isSylverPPosition_four_odd_pair_even (x := 9) (by decide)).2.2.2 (by decide)
  have bound {n : ℕ} (h : n ∈ AddSubmonoid.closure ({4, 9, 15, 14} : Set ℕ)) :
      9 ≤ n ∨ n % 4 = 0 := by
    induction h using AddSubmonoid.closure_induction with
    | mem x hx => simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; omega
    | zero => decide
    | add x y _ _ hx hy => omega
  cases p with
  | intro _ next =>
    exact next 6 (fun h => by have := bound h; omega)

-- The two residue classes in the layer with 10 select different odd separations.
example (k : ℕ) : IsSylverPPosition {4, 8*k+7, 8*k+9, 10} ∧
    IsSylverPPosition {4, 8*k+5, 8*k+11, 10} := by
  constructor
  · exact (isSylverPPosition_four_odd_pair_even (x := 8*k+7) (by omega)).2.1 (by omega)
  · exact (isSylverPPosition_four_odd_pair_even (x := 8*k+5) (by omega)).2.2.1 (by omega)

-- Adding first `2` and then `3` to the empty set generates everything but `1`.
example (n : ℕ) : n ∈ AddSubmonoid.closure (insert 3 (insert 2 ∅) : Set ℕ) ↔ n ≠ 1 := by
  have h2 := SylverCoinage.mem_closure_insert_iff_of_forall_iff (M := ∅) (q := 2)
    (P := fun n => n % 2 = 0) (by decide) fun n => by
      simp only [AddSubmonoid.closure_empty, AddSubmonoid.mem_bot]
      omega
  exact SylverCoinage.mem_closure_insert_iff_of_forall_iff (P := fun n => n ≠ 1) (by decide)
    (fun n => by rw [h2]; omega) n

-- Once `2` and `3` are named, further elements other than `1` change nothing, `0` included.
example : IsSylverPPosition {2, 5, 3} ∧ IsSylverPPosition {2, 0, 3} := by
  constructor <;>
    exact isSylverPPosition_of_two_three_mem_closure (by simp)
      (AddSubmonoid.subset_closure (by simp)) (AddSubmonoid.subset_closure (by simp))
