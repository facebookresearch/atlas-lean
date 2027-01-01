/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Cram

/-!
# Tests for Cram

The examples check that the second player wins on the $2 \times 2$ board, that the first player
wins on the $2 \times 3$ board, and that on the board with no row and $3$ columns the first player
cannot move and loses. No example assumes a hypothesis.
-/

namespace MetaMathlibExt.SpragueGrundy.Cram

/-- The second player wins on the $2 \times 2$ board. -/
example : IsP (game 2 2) (game 2 2).start :=
  isP_start (by decide) (by decide)

/-- The first player wins on the $2 \times 3$ board. -/
example : ¬ IsP (game 2 3) (game 2 3).start :=
  not_isP_start (by decide) (by decide) (by decide)

/-- On the board with no row and $3$ columns the first player cannot move and loses. -/
example : IsP (game 0 3) (game 0 3).start := by
  rw [isP_iff]
  intro q hq
  simp [moves] at hq

end MetaMathlibExt.SpragueGrundy.Cram
