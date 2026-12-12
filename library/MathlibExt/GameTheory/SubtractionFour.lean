/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SubtractionGame

public section

namespace MetaMathlibExt.SpragueGrundy.SubtractionGame

/-- **Losing heaps in the one-to-four subtraction game.** Two players alternate removing between
one and four chips from a single heap, never more than remain; whoever cannot move loses.
A heap of size $n$, including the empty heap, is losing for the next player exactly when
$5\mid n$. Otherwise removing $n\bmod 5$ chips is a winning move.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §1.1, Example 1.1.1, pp. 13–14. -/
theorem subtractionFour_outcome (n : ℕ) :
    let G := game (Finset.Icc 1 4) n
    (IsP G n ↔ 5 ∣ n) ∧ (¬ 5 ∣ n → n - n % 5 ∈ G.moves n ∧ IsP G (n - n % 5)) := by
  intro G
  have h (k : ℕ) : IsP G k ↔ 5 ∣ k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rw [isP_game_iff]
      constructor
      · intro hk
        by_contra hn
        have hr : k % 5 ∈ Finset.Icc 1 4 := Finset.mem_Icc.mpr (by omega)
        exact hk _ hr (by omega) (Nat.mod_le _ _) ((ih _ (by omega)).mpr (by omega))
      · intro hk s hs hpos hle
        have := Finset.mem_Icc.mp hs
        exact fun hp ↦ (show ¬ 5 ∣ k - s by omega) ((ih _ (by omega)).mp hp)
  refine ⟨h n, fun hn ↦ ⟨?_, (h _).mpr (by omega)⟩⟩
  exact mem_game_moves.mpr ⟨n % 5, Finset.mem_Icc.mpr (by omega), by omega, Nat.mod_le _ _, rfl⟩

end MetaMathlibExt.SpragueGrundy.SubtractionGame
