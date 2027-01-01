/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Search.CoinWeighing

/-!
# Tests for the coin-weighing bound

The examples check that a strategy of $3$ weighings, each of $4$ coins against $4$, finds the
false coin among $12$ coins and whether it is heavier or lighter, so that the bound
$2N + 3 \le 3^n$ holds with equality there, and apply the theorem to show that $3$ weighings do
not suffice for $13$ coins. No example assumes a hypothesis.
-/

namespace Cslib.Algorithms.Lean.CoinWeighing

open Finset

-- The three weighings of 12 coins, chosen by the number of outcomes so far.
private def twelve (l : List Ordering) : Finset (Fin 12) × Finset (Fin 12) :=
  match l.length with
  | 0 => ({3, 4, 5, 7}, {0, 1, 2, 6})
  | 1 => ({6, 8, 9, 10}, {0, 1, 5, 7})
  | _ => ({1, 5, 8, 11}, {2, 4, 7, 10})

-- Search for a matching possibility, defaulting to (0, true) if none exists.
private def twelveGuess (l : List Ordering) : Fin 12 × Bool :=
  (((List.finRange 12).flatMap fun k => [(k, true), (k, false)]).find?
    fun c => decide (history twelve c 3 = l)).getD (0, true)

/-- Every weighing puts $4$ coins against $4$ others. -/
example : ∀ l, Disjoint (twelve l).1 (twelve l).2 ∧ #(twelve l).1 = #(twelve l).2 := by
  intro l
  unfold twelve
  split <;> decide

/-- After the $3$ weighings, the answer is right for each of the $24$ possibilities. -/
example : ∀ c, twelveGuess (history twelve c 3) = c := by
  decide

/-- Three weighings do not suffice for $13$ coins. -/
example : ¬ ∃ (σ : List Ordering → Finset (Fin 13) × Finset (Fin 13))
    (guess : List Ordering → Fin 13 × Bool),
    (∀ l, Disjoint (σ l).1 (σ l).2 ∧ #(σ l).1 = #(σ l).2) ∧
      ∀ c, guess (history σ c 3) = c := by
  rintro ⟨σ, guess, hσ, hguess⟩
  exact absurd (two_mul_add_three_le (by decide) σ hσ guess hguess) (by decide)

end Cslib.Algorithms.Lean.CoinWeighing
