/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TriangleRamseyMinimal.Incidences
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

namespace MathlibExt.Combinatorics.TriangleRamseyMinimal

-- A star with four leaves and an isolated vertex. Accepting the
-- center-to-isolate pair destroys all four mixed entries.
private def testBoard : Board (Fin 6) :=
  ⟨{s(0, 2), s(0, 3), s(0, 4), s(0, 5)}, {s(1, 0), s(1, 2), s(1, 3), s(1, 4), s(1, 5)}⟩

example : (testBoard.mixed 1 0).card = 4 := by decide

example : ((testBoard.play (some (.inl s(1, 0)))).mixed 1 0).card = 0 := by decide

example : testBoard.loss ((nbr testBoard.kept 0).image (Sym2.mk 1))
    (some (.inl s(1, 0))) = 4 := by
  rw [Board.loss]
  exact_mod_cast (by decide : ((testBoard.free ∩ (nbr testBoard.kept 0).image (Sym2.mk 1)) ∩
    testBoard.removed (some (.inl s(1, 0)))).card = 4)

example : ∑ z, ((({2, 3, 4, 5} ∩ nbr testBoard.kept z).card : ℝ) ^ 2) ≤
    (4 : ℝ) * (4 + 4 * 1) := by
  have h := testBoard.sum_squares {2, 3, 4, 5} (g := 4) (t := 1)
    (by exact_mod_cast (by decide : ∀ z, (nbr testBoard.kept z).card ≤ 4))
    (by exact_mod_cast (by decide : ∀ x y, x ≠ y → (testBoard.common x y).card ≤ 1))
    zero_le_one
  simpa using h

end MathlibExt.Combinatorics.TriangleRamseyMinimal
