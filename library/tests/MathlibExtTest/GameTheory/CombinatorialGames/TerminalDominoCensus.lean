/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CombinatorialGames.TerminalDominoCensus
import Mathlib.Tactic

open MathlibExt.GameTheory.TerminalDominoCensus

example : ¬ ∃ g, Terminal 12 3 g := by rw [census]; decide

/-- When `2 * k ≤ n`, `boards` yields the binomial count `Nat.choose (k + 1) (n - 2 * k)`. -/
example : ∃ T : Finset (Fin 3 → ℕ), (∀ g, g ∈ T ↔ Terminal 5 2 g) ∧ T.card = 3 := by
  simpa using boards 5 2

/-- When `n < 2 * k`, `boards` yields an empty set of terminal gap vectors. -/
example : ∃ T : Finset (Fin 3 → ℕ), (∀ g, g ∈ T ↔ Terminal 3 2 g) ∧ T.card = 0 := by
  simpa using boards 3 2
