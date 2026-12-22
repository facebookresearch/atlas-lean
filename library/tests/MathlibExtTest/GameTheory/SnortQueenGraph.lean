/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SnortQueenGraph

open MetaMathlibExt

-- The odd-by-odd deletion must remove rows, columns, and diagonals through the centre.
example : (queenGraph 3 5).Adj (1, 2) (1, 0) := by decide
example : (queenGraph 3 5).Adj (1, 2) (0, 2) := by decide
example : (queenGraph 3 5).Adj (1, 2) (0, 1) := by decide
example : (queenGraph 3 5).Adj (0, 1) (2, 3) := by decide
example : ¬ (queenGraph 3 5).Adj (1, 2) (1, 2) := by decide

-- A pair outside that deletion, and a mixed-parity pair in each orientation.
example : ¬ (queenGraph 3 5).Adj (1, 2) (0, 0) := by decide
example : (queenGraph 3 5)ᶜ.Adj (0, 0) (2, 4) := by decide
example : (queenGraph 3 4)ᶜ.Adj (0, 0) (2, 3) := by decide
example : (queenGraph 4 3)ᶜ.Adj (0, 0) (3, 2) := by decide

example : SnortFirstPlayerWins (queenGraph 3 4) :=
  snortFirstPlayerWins_queenGraph 3 4 (by decide) (by decide) (Or.inl ⟨1, rfl⟩)

example : SnortFirstPlayerWins (queenGraph 4 3) :=
  snortFirstPlayerWins_queenGraph 4 3 (by decide) (by decide) (Or.inr ⟨1, rfl⟩)

example : SnortFirstPlayerWins (queenGraph 3 5) :=
  snortFirstPlayerWins_queenGraph 3 5 (by decide) (by decide) (Or.inl ⟨1, rfl⟩)

-- The full closed neighbourhood also exhausts the board in the odd-by-odd case here.
example : ∀ x : Fin 3 × Fin 3, x = (1, 1) ∨ (queenGraph 3 3).Adj (1, 1) x := by decide

example : SnortFirstPlayerWins (queenGraph 3 3) :=
  snortFirstPlayerWins_queenGraph 3 3 (by decide) (by decide) (Or.inl ⟨1, rfl⟩)

-- A one-cell-wide board leaves no residual squares; check the result by computation.
example : SnortFirstPlayerWins (queenGraph 1 1) := by
  unfold SnortFirstPlayerWins
  decide

example : SnortFirstPlayerWins (queenGraph 1 4) := by
  unfold SnortFirstPlayerWins
  decide

example : SnortFirstPlayerWins (queenGraph 4 1) := by
  unfold SnortFirstPlayerWins
  decide

example : SnortFirstPlayerWins (queenGraph 1 3) :=
  snortFirstPlayerWins_queenGraph 1 3 (by decide) (by decide) (Or.inl ⟨0, rfl⟩)

example : SnortFirstPlayerWins (queenGraph 3 1) :=
  snortFirstPlayerWins_queenGraph 3 1 (by decide) (by decide) (Or.inr ⟨0, rfl⟩)
