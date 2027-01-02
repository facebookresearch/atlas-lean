/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.ClosedKnightTour

/-!
# Tests for closed knight's tours on boards with 4 rows

The examples give an open knight's tour of the board with $4$ rows and $3$ columns, a walk that
visits every square exactly once, checked by `decide`, and apply the theorem to the same board,
which has no closed tour. No example assumes a hypothesis.
-/

namespace Cslib.Planning.ClosedKnightTour

open SimpleGraph

-- An open knight's tour of the board with 4 rows and 3 columns, as a list of 12 squares.
private def openTour : (MetaMathlibExt.knightGraph 4 3).Walk (0, 0) (0, 1) :=
  .cons (by decide : (MetaMathlibExt.knightGraph 4 3).Adj (0, 0) (2, 1)) <|
  .cons (by decide : (MetaMathlibExt.knightGraph 4 3).Adj (2, 1) (0, 2)) <|
  .cons (by decide : (MetaMathlibExt.knightGraph 4 3).Adj (0, 2) (1, 0)) <|
  .cons (by decide : (MetaMathlibExt.knightGraph 4 3).Adj (1, 0) (3, 1)) <|
  .cons (by decide : (MetaMathlibExt.knightGraph 4 3).Adj (3, 1) (1, 2)) <|
  .cons (by decide : (MetaMathlibExt.knightGraph 4 3).Adj (1, 2) (2, 0)) <|
  .cons (by decide : (MetaMathlibExt.knightGraph 4 3).Adj (2, 0) (3, 2)) <|
  .cons (by decide : (MetaMathlibExt.knightGraph 4 3).Adj (3, 2) (1, 1)) <|
  .cons (by decide : (MetaMathlibExt.knightGraph 4 3).Adj (1, 1) (3, 0)) <|
  .cons (by decide : (MetaMathlibExt.knightGraph 4 3).Adj (3, 0) (2, 2)) <|
  .cons (by decide : (MetaMathlibExt.knightGraph 4 3).Adj (2, 2) (0, 1)) .nil

/-- The board with $4$ rows and $3$ columns has an open knight's tour: a walk along knight's moves
that visits every square exactly once. -/
example : openTour.IsHamiltonian := by
  unfold Walk.IsHamiltonian
  decide

/-- The board with $4$ rows and $3$ columns has no closed knight's tour. -/
example (u : Fin 4 × Fin 3) (p : (MetaMathlibExt.knightGraph 4 3).Walk u u) :
    ¬ p.IsHamiltonianCycle :=
  not_isHamiltonianCycle p

end Cslib.Planning.ClosedKnightTour
