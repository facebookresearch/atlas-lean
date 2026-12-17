/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ErdosSzekeresGame
import Mathlib.Algebra.Order.Field.Rat

/-! # Fresh ranks, nonconsecutive patterns and the last safe move -/

open MathlibExt.GameTheory.ErdosSzekeresGame

namespace MathlibExtTest.ErdosSzekeresGame

-- The history is newest first: the intervening 9 does not break the rising 0,1,2,3.
example : ¬ Safe 4 [2, 1, 9, 0] 3 ∧ ¬ Safe 7 [1, 8, 3] 0 ∧ ¬ Safe 7 [2, 0] 0 := by decide

-- Concrete play, in chronological order 0,-2,2,4,3. The final safe entry realizes
-- a cut inside a gap rather than a record high. Any fresh reply then creates a pattern.
example : Safe 4 [] 0 ∧ Safe 4 [0] (-2) ∧ Safe 4 [-2, 0] 2 ∧ Safe 4 [2, -2, 0] 4 ∧
    Safe 4 [4, 2, -2, 0] 3 := by decide

example (x : ℚ) : ¬ Safe 4 [3, 4, 2, -2, 0] x := by
  intro h
  have fresh := h.1
  rcases lt_trichotomy x 3 with lt | eq | gt
  · have chain : Run (· > ·) [3, 4, 2, -2, 0] x 2 :=
      .take lt (.take (by decide) .empty)
    exact h.2.2 chain
  · exact fresh (eq ▸ List.mem_cons_self ..)
  · have chain : Run (· < ·) [3, 4, 2, -2, 0] x 3 :=
      .take gt (.skip (.take (by decide) (.take (by decide) .empty)))
    exact h.2.1 chain

-- At a=3 both possible types of second move have an actual safe response.
example : Safe 3 [2, 0] 1 ∧ Safe 3 [-2, 0] (-1) := by decide

example : ∃ x ∉ ([2, 0, -1] : List ℚ), (([2, 0, -1] : List ℚ).filter (· < x)).length = 2 :=
  exists_rational_at_rank _ (by decide) 2 (by decide)

example (a : ℕ) : Winning (a + 3) [] := firstPlayer_wins_three _ (by omega)

end MathlibExtTest.ErdosSzekeresGame
