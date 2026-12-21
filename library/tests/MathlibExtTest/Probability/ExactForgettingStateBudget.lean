/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ExactForgettingStateBudget
import Mathlib.Tactic

/-! # State budget for exact finite-time forgetting

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan gives a
contraction estimate for powers of a regular walk. The exact first horizon and its realization by
positive transition probabilities are established here. -/

namespace ExactForgettingStateBudgetTest
open MathlibExt.Probability.ExactForgettingStateBudget

example : ∃ P : Fin 3 → Fin 3 → ℝ,
    (∀ i j, 0 < P i j) ∧ (∀ f i j, readAt P f 2 i = readAt P f 2 j) ∧
    let bit := fun i : Fin 3 ↦ if i = Fin.last 2 then (1 : ℝ) else 0
    readAt P bit 1 0 ≠ readAt P bit 1 (Fin.last 2) := by
  obtain ⟨P, pos, _, _, flat, early⟩ := attain 2
  exact ⟨P, pos, flat, early 1 (by decide)⟩

end ExactForgettingStateBudgetTest
