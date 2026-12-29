/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SnortKingGraph

open MetaMathlibExt

-- A king attacks one square away along a row, a column or a diagonal.
example : (kingGraph 1 2).Adj (0, 0) (0, 1) := by decide

example : (kingGraph 2 1).Adj (0, 0) (1, 0) := by decide

example : (kingGraph 2 2).Adj (0, 1) (1, 0) := by decide

-- Squares two rows apart are not adjacent.
example : ¬ (kingGraph 3 3).Adj (0, 0) (2, 1) := by decide

-- The theorem covers the single square and boards of unequal sides.
example : SnortFirstPlayerWins (kingGraph 1 1) :=
  snortFirstPlayerWins_kingGraph 1 1 le_rfl le_rfl

example : SnortFirstPlayerWins (kingGraph 3 5) :=
  snortFirstPlayerWins_kingGraph 3 5 (by decide) (by decide)

-- Evaluating the game on the 2 × 2 board gives the same outcome.
example : SnortFirstPlayerWins (kingGraph 2 2) := by
  unfold SnortFirstPlayerWins
  decide

-- On a board with no rows the first player has no move, so the side bounds are needed.
example : ¬ SnortFirstPlayerWins (kingGraph 0 1) := by
  unfold SnortFirstPlayerWins
  decide
