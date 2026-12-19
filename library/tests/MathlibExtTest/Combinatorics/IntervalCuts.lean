/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.IntervalCuts
import Mathlib.Tactic

/-! Tests for the interval partitions cut out by a set of cuts:

* the blocks of the points `0, 1, 2` with no cut, one cut and both cuts, and of `0, …, 4` cut at
  `1` and `2`, with their inner cuts, computed by `decide`;
* the blocks into which a cut divides a set of points that is not a run;
* the refinement lemma and cutting at one cut, applied;
* the blocks within a set of points as the parts of Mathlib's `Finpartition.ofSetSetoid`.
-/

open Finset

namespace MathlibExtTest.Combinatorics.IntervalCuts

open MathlibExt.Combinatorics.IntervalCuts

example : blocks (∅ : Finset (Fin 2)) = {univ} := by decide

example : blocks ({0} : Finset (Fin 2)) = {{0}, {1, 2}} := by decide

example : blocks ({1} : Finset (Fin 2)) = {{0, 1}, {2}} := by decide

example : blocks (univ : Finset (Fin 2)) = {{0}, {1}, {2}} := by decide

example : blocks ({1, 2} : Finset (Fin 4)) = {{0, 1}, {2}, {3, 4}} := by decide

example : (blocks ({1, 2} : Finset (Fin 4))).image innerCuts = {{0}, ∅, {3}} := by decide

example : innerCuts ({1, 2, 3} : Finset (Fin 5)) = {1, 2} := by decide

example : innerCuts ({0, 2} : Finset (Fin 3)) = ∅ := by decide

example : Separates (1 : Fin 3) 0 3 ∧ ¬ Separates (1 : Fin 3) 2 3 := by decide

example : Uncut ({0, 2} : Finset (Fin 3)) 1 2 ∧ ¬ Uncut ({0, 2} : Finset (Fin 3)) 0 1 := by
  decide

-- A set of points that is not a run: `{0, 2, 3}` cut at `1` gives `{0}` and `{2, 3}`.
example : blocksIn ({0, 2, 3} : Finset (Fin 4)) {1} = {{0}, {2, 3}} := by decide

example : lowerPart (1 : Fin 3) univ = {0, 1} ∧ upperPart (1 : Fin 3) univ = {2, 3} := by decide

-- Cutting at one cut, applied.
example : blocksIn ({1, 2, 3} : Finset (Fin 5)) {2} =
    {lowerPart 2 {1, 2, 3}, upperPart 2 {1, 2, 3}} :=
  blocksIn_singleton (by decide)

-- Products over refined blocks: the blocks of `{0, 2}` grouped by the blocks of `{0}`.
example (f : Finset (Fin 4) → ℕ) :
    ∏ C ∈ blocks ({0, 2} : Finset (Fin 3)), f C =
      ∏ B ∈ blocks ({0} : Finset (Fin 3)), ∏ C ∈ blocksIn B {0, 2}, f C :=
  prod_blocks_eq_prod_prod (by decide) f

-- The cuts not in `{1}` are the cuts inside its blocks.
example : (blocks ({1} : Finset (Fin 3))).biUnion innerCuts = {0, 2} := by
  rw [biUnion_innerCuts_blocks]
  decide

-- The blocks within `B` are the parts of a finpartition of `B`.
example (B : Finset (Fin 4)) (G : Finset (Fin 3)) :
    blocksIn B G = (Finpartition.ofSetSetoid (uncutSetoid G) B).parts := rfl

example : (Finpartition.ofSetSetoid (uncutSetoid ({1} : Finset (Fin 3))) {0, 2, 3}).parts =
    {{0}, {2, 3}} := by
  decide

end MathlibExtTest.Combinatorics.IntervalCuts
