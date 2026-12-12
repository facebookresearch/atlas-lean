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
