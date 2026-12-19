/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.ExactNim
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

open Finset MathlibExt.GameTheory.ExactNim MetaMathlibExt.SpragueGrundy

namespace MathlibExtTest.GameTheory.ExactNim

private abbrev start : Fin 5 → ℕ := ![10, 4, 3, 1, 0]
private abbrev reduced : Fin 5 → ℕ := ![7, 2, 0, 1, 0]

-- At four turns the twelve available selections suffice exactly. At five there are thirteen,
-- not fifteen: the large pile cannot compensate for the short piles.
example : capped start 4 = 12 ∧ capped start 5 = 13 ∧ CanPlay 3 4 start ∧ ¬ CanPlay 3 5 start := by
  rw [canPlay_iff, canPlay_iff]; decide

-- An unequal positive removal on exactly three heaps is permitted, not just a unit step;
-- reducing only two (or as many as four) is not a move.
example : reduced ∈ moves 3 start ∧ ![7, 2, 3, 1, 0] ∉ moves 3 start ∧
    ![7, 2, 0, 0, 0] ∉ moves 3 start := by
  simp only [moves, mem_filter, Fintype.mem_piFinset, mem_Iic]; decide

example : Equiv (game 3 (by decide) start) (nimHeap 4) ∧
    Equiv (game 3 (by decide) reduced) (nimHeap 1) := by
  constructor
  · have hv : tetris 3 start = 4 := (tetris_eq_iff (by decide) start 4).mpr (by decide)
    rw [← hv]; exact equiv_nimHeap_tetris (by decide) (by decide) _
  · have hv : tetris 3 reduced = 1 := (tetris_eq_iff (by decide) reduced 1).mpr (by decide)
    rw [← hv]; exact equiv_nimHeap_tetris (by decide) (by decide) _

-- Every smaller target is attainable, including zero; no option has value four.
example : (moves 3 start).image (tetris 3) = {0, 1, 2, 3} := by
  rw [follower_values (by decide) (by decide),
    (tetris_eq_iff (by decide) start 4).mpr (by decide)]; decide

-- All heaps required and fewer than k nonempty: the two endpoints of the legal-play rule.
example : tetris 3 (![6, 2, 8] : Fin 3 → ℕ) = 2 ∧ tetris 3 (![9, 0, 0, 4, 0] : Fin 5 → ℕ) = 0 := by
  constructor <;> apply (tetris_eq_iff (by decide) _ _).mpr <;> decide

-- At n = 2k the theorem does not extend: both legal moves leave a heap of size one,
-- so there is no follower with Tetris value zero despite a possible two-move play.
example : tetris 1 (![1, 1] : Fin 2 → ℕ) = 2 ∧
    ¬ ∃ y ∈ moves 1 (![1, 1] : Fin 2 → ℕ), tetris 1 y = 0 := by
  refine ⟨(tetris_eq_iff (by decide) _ _).mpr (by decide), ?_⟩
  rintro ⟨y, hy, he⟩
  obtain ⟨hle, hcard⟩ := mem_filter.mp hy
  have h := (tetris_eq_iff (by decide) y 0).mp he
  simp [capped, Fin.sum_univ_two] at h
  rw [Finset.card_filter, Fin.sum_univ_two] at hcard
  change (if y 0 < 1 then 1 else 0) + (if y 1 < 1 then 1 else 0) = 1 at hcard
  split_ifs at hcard <;> omega

#print axioms MathlibExt.GameTheory.ExactNim.equiv_nimHeap_tetris
#print axioms MathlibExt.GameTheory.ExactNim.canPlay_iff

end MathlibExtTest.GameTheory.ExactNim
