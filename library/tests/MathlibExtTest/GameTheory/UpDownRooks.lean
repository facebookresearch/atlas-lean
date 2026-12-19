/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.UpDownRooks
import Mathlib.Tactic

/-!
**A legal cycle and a winning advance.**
One column of height five admits a four-move cycle. On a board whose three gaps are two,
five and six, moving forward in the second column to leave a gap of four gives the opponent
a zero-xor position. These are checks of the partizan rules, not impartial Nim moves alone.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.7, p. 33, specifies the standard rules. These
particular positions, cycle and winning advance on other board sizes are verified here.
-/

namespace MathlibExtTest.GameTheory.UpDownRooks

open MathlibExt.GameTheory.UpDownRooks

private abbrev single (b g f : ℕ) : Fin 1 → Column := fun _ => ⟨b, g, f⟩

example : Move (single 1 1 1) (single 1 2 0) ∧ Move (single 1 2 0) (single 0 3 0) ∧
    Move (single 0 3 0) (single 0 2 1) ∧ Move (single 0 2 1) (single 1 1 1) := by
  refine ⟨⟨0, 2, by decide, by decide, ?_⟩, ⟨0, 3, by decide, by decide, ?_⟩,
    ⟨0, 2, by decide, by decide, ?_⟩, ⟨0, 1, by decide, by decide, ?_⟩⟩ <;>
    funext j <;> fin_cases j <;> decide

private def board (j : Fin 3) : Column := ⟨0, ![2, 5, 6] j, ![4, 1, 0] j⟩

example : Wins board ∧ Move board (step board 1 4) ∧ ¬ Wins (step board 1 4) := by
  refine ⟨(winning_iff _).1.mpr (by decide), ⟨1, 4, by decide, by decide, rfl⟩, ?_⟩
  rw [(winning_iff _).1]; decide

end MathlibExtTest.GameTheory.UpDownRooks
