/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Encoding

open MetaMathlibExt.Complexity.NPComplete.Tatamibari

-- Enumerating in row order keeps only the marked cells and labels them horizontal.
example : (puzzle 2 2 (fun y x => x == y)).2.2 = [(0, 0, 1), (1, 1, 1)] := by decide

-- The last column is present even when there is no tile on its right.
example (g : ℕ → ℕ → Shape) : Marked (render 1 1 g) 0 26 := by
  rw [render, puzzle_marked, Shape.mark_iff]
  exact ⟨by decide, by decide, [], _, rfl, rfl⟩

-- An interior seam has a clue, and well-formedness precludes duplication.
example (g : ℕ → ℕ → Shape) :
    WellFormed (render 1 2 g) ∧ Marked (render 1 2 g) 0 26 := by
  refine ⟨(render_layout (by decide) (by decide) g).wellFormed, ?_⟩
  rw [render, puzzle_marked, Shape.mark_iff]
  exact ⟨by decide, by decide, [], _, rfl, rfl⟩
