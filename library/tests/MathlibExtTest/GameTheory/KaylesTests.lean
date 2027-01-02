/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Kayles

/-!
# Tests for Kayles

The examples apply the theorems to the rows of $1$ to $4$ pins, to the position $\{0, 1, 5, 6\}$
of a row of $7$ pins, symmetric with no standing pin next to its mirror image, which is lost for
the player to move, and to the row of $3$ pins, where knocking down the middle pin leaves the lost
position $\{0, 2\}$. No example assumes a hypothesis.
-/

namespace MetaMathlibExt.SpragueGrundy.Kayles

open Finset

/-- The first player wins Kayles on rows of $1$, $2$, $3$ and $4$ pins. -/
example : ¬ IsP (game 1) (game 1).start ∧ ¬ IsP (game 2) (game 2).start ∧
    ¬ IsP (game 3) (game 3).start ∧ ¬ IsP (game 4) (game 4).start :=
  ⟨not_isP_start (by decide), not_isP_start (by decide), not_isP_start (by decide),
    not_isP_start (by decide)⟩

/-- On a row of $7$ pins, the position $\{0, 1, 5, 6\}$ is lost for the player to move. -/
example : IsP (game 7) {0, 1, 5, 6} :=
  isP_of_symmetric _ (by decide) (by decide)

/-- On a row of $3$ pins, knocking down the middle pin is a move to the lost position
$\{0, 2\}$. -/
example : ({0, 2} : Finset (Fin 3)) ∈ (game 3).moves (game 3).start ∧ IsP (game 3) {0, 2} :=
  ⟨by decide, isP_of_symmetric _ (by decide) (by decide)⟩

end MetaMathlibExt.SpragueGrundy.Kayles
