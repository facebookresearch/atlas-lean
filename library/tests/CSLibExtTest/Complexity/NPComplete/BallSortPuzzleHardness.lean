/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BallSortPuzzleHardness
import CSLibExt.Complexity.NPComplete.BallSortPuzzleMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# BALL SORT PUZZLE hardness tests

The reduction from SAT transfers NP-hardness to BALL SORT PUZZLE, and with membership in NP it
gives NP-completeness. The puzzle of a 3-PARTITION instance has a solution for a yes-instance, and
none for a wrong target or for a number of items that is not a multiple of three.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BallSortPuzzle

open Cslib.Complexity

-- Transfer hardness for arbitrary NP languages through binary SAT.
example : NPHard ballSortPuzzleDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_ballSortPuzzle

-- Membership in NP and hardness.
example : NPComplete ballSortPuzzleDec :=
  NPComplete.mk ballSortPuzzle_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_ballSortPuzzle)

-- One full bin per item: the capacity is `2 + 3 * 3`, and an item `a` has `a + 3` balls on top.
example : puzzle 3 ([1, 0, 1], 2) =
    (11, 1, [[0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
      [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]]) := by decide

-- A yes-instance: `1 + 0 + 1 = 2`.
example : BallSortPuzzleFeasible (puzzle 3 ([1, 0, 1], 2)) :=
  ((puzzle_iff (L := 3) (B := 2) (l := [1, 0, 1]) (by decide) (by decide)).1
    ⟨rfl, [0, 0, 0], rfl, by decide, by decide⟩).2

-- A wrong target: `1 + 0 + 0` is not `2`.
example : ¬ BallSortPuzzleFeasible (puzzle 3 ([1, 0, 0], 2)) := by
  intro h
  have hw : WellFormed (puzzle 3 ([1, 0, 0], 2)) := by unfold WellFormed; decide
  obtain ⟨-, assign, -, hlt, h3⟩ := (puzzle_iff (by decide) (by decide)).2 ⟨hw, h⟩
  have h0 := hlt 0 (by decide)
  have h1 := hlt 1 (by decide)
  have h2 := hlt 2 (by decide)
  have hs := (h3 0 (by decide)).2
  simp at h0 h1 h2 hs
  simp [Finset.sum_range_succ, h0, h1, h2] at hs

-- Two items cannot form triples.
example : ¬ BallSortPuzzleFeasible (puzzle 1 ([0, 0], 0)) := by
  intro h
  have hw : WellFormed (puzzle 1 ([0, 0], 0)) := by unfold WellFormed; decide
  exact absurd ((puzzle_iff (by decide) (by decide)).2 ⟨hw, h⟩).1 (by
    unfold ThreePartition.WellFormed; decide)

-- Without items, the puzzle is one empty bin, which is already sorted.
example : BallSortPuzzleFeasible (puzzle 1 ([], 0)) :=
  ⟨[[]], .refl, by simp [Sorted]⟩

-- Numbers above the bound are cut to it.
example : build ([true, true, true], ([5, 1], 7)) = puzzle 3 ([3, 1], 3) := by decide

-- Bit strings that do not decode go to a malformed instance, which is a no-instance.
example : ballSortPuzzleDec (BitstringEncoding.bitEncode
    ((1, 0, [[]]) : BallSortPuzzleInstance)) = false := by
  have : ¬ WellFormed (1, 0, [[]]) := by unfold WellFormed; decide
  simp [ballSortPuzzleDec, this]

end MetaMathlibExt.Complexity.NPComplete.BallSortPuzzle
