/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Domineering
import Mathlib.Tactic.FinCases

/-! # Tests of Domineering moves, terminal positions and opening play -/

open MathlibExt.GameTheory.Domineering Finset

namespace MathlibExtTest.Domineering

-- On an ordinary 2-by-4 board, the two middle columns straddle the paired-square seam.
-- Placing there is horizontal and legal. End-to-end wraparound and diagonal moves are not.
example : Domino (h := 2) (w := 4) true (0, 1) (0, 2) ∧
    ¬ Domino (h := 2) (w := 4) false (0, 1) (0, 2) ∧
    ¬ Domino (h := 2) (w := 4) true (0, 3) (0, 0) ∧
    ¬ Domino (h := 2) (w := 4) false (0, 1) (1, 2) := by
  unfold Domino
  decide

-- Normal play: with no free cells the player on turn loses.
example (h w : ℕ) : HorizontalWins false (∅ : Finset (Fin h × Fin w)) ∧
    ¬ HorizontalWins true (∅ : Finset (Fin h × Fin w)) := by
  constructor
  · apply HorizontalWins.reply
    simp
  · intro win
    cases win with | place hu => exact notMem_empty _ hu

-- On the square (not in the theorem's family), the first player wins. Placing in the top
-- row prevents every vertical reply, while opening in the left column blocks Horizontal.
example : HorizontalWins true (univ : Finset (Fin 2 × Fin 2)) ∧
    ¬ HorizontalWins false (univ : Finset (Fin 2 × Fin 2)) := by
  constructor
  · apply HorizontalWins.place (mem_univ (0, 0)) (mem_univ (0, 1)) (by unfold Domino; decide)
    apply HorizontalWins.reply
    rintro ⟨r, c⟩ hu ⟨s, d⟩ hv hd
    have bottom (x : Fin 2 × Fin 2) (hx : x ∈ (univ.erase (0, 0)).erase (0, 1)) : x.1 = 1 := by
      obtain ⟨i, j⟩ := x
      fin_cases i <;> fin_cases j <;> simp_all
    have hr : r = 1 := bottom _ hu
    have hs : s = 1 := bottom _ hv
    obtain ⟨_, e⟩ := hd
    simp [hr, hs] at e
  · intro win
    cases win with
    | reply all =>
      have next := all (0, 0) (mem_univ _) (1, 0) (mem_univ _) (by unfold Domino; decide)
      cases next with
      | @place _ u v hu hv hd _ =>
        have rightCol (x : Fin 2 × Fin 2) (hx : x ∈ (univ.erase (0, 0)).erase (1, 0)) : x.2 = 1 := by
          obtain ⟨i, j⟩ := x
          fin_cases i <;> fin_cases j <;> simp_all
        obtain ⟨_, e⟩ := hd
        simp [rightCol u hu, rightCol v hv] at e

example : HorizontalWins true (univ : Finset (Fin 3 × Fin 12)) ∧
    HorizontalWins false (univ : Finset (Fin 3 × Fin 12)) :=
  horizontalWins_even_multiple 3 2 (by decide) (by decide)

end MathlibExtTest.Domineering
