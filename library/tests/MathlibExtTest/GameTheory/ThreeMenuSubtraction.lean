/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ThreeMenuSubtraction
import MathlibExt.GameTheory.SpragueGrundyZero
import Mathlib.Tactic

/-!
**Checks at a period boundary and at a nonterminal losing sum.**
The first heap's values at six and seven are two and zero. The triple $(4,4,0)$ loses
although it permits moves: the first two nimbers cancel. With step three and cap two, a
heap of eight has value two, while a heap of two is too small for any move.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.4, p. 32, supplies the three-heap problem;
these boundary positions, step sizes and outcomes are independently checked here. -/

namespace MathlibExtTest.GameTheory.ThreeMenuSubtraction

open MathlibExt.GameTheory.ThreeMenuSubtraction MetaMathlibExt MetaMathlibExt.SpragueGrundy

example : firstValue 6 = 2 ∧ firstValue 7 = 0 := by decide

example : let G := threeGame 4 4 0
    IsP G G.start ∧ (1, 4, 0) ∈ G.moves G.start := by
  refine ⟨(isP_start_iff_of_equiv_nimHeap _ _ (three_nimber 4 4 0)).mpr (by decide), ?_⟩
  exact (mem_gameSum_moves_iff ..).mpr (Or.inl ⟨1, SubtractionGame.mem_game_moves.mpr
    ⟨3, by decide, by decide, by decide, rfl⟩, rfl⟩)

example : SpragueGrundy.Equiv (SubtractionGame.game {3, 6} 8) (nimHeap 2) ∧
    (SubtractionGame.game {3, 6} 2).moves 2 = ∅ := by
  have h := scaled_nimber 3 2 8 (by decide)
  rw [show (Finset.Icc 1 2).image (3 * ·) = ({3, 6} : Finset ℕ) by decide] at h
  exact ⟨h, by decide⟩

example : SpragueGrundy.Equiv (threeGame 100 100 100) (nimHeap 18) := three_nimber 100 100 100

end MathlibExtTest.GameTheory.ThreeMenuSubtraction
