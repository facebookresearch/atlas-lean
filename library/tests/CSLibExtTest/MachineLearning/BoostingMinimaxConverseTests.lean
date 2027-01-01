/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.BoostingMinimaxConverse

/-!
# Tests for the characterization of weak learnability by a margin

* A mixed hypothesis with margin at least `2 γ` everywhere gives γ-weak learnability.
* Two complementary hypotheses on one instance: one of them is the target, so the margin `1` is
  reached and every distribution on the instance has a hypothesis of error `0`.
-/

namespace CSLibExtTest.MachineLearning.BoostingMinimaxConverse

open Convexity Cslib.MachineLearning.BoostingMinimax

-- A margin of at least `2 γ` everywhere gives γ-weak learnability.
example {n k : ℕ} (hn : 0 < n) (H : Fin k → Fin n → Bool) (c : Fin n → Bool) (γ : ℝ)
    (h : ∃ P : StdSimplex ℝ (Fin k),
      ∀ x, 2 * γ ≤ ∑ j, P.weights j * (if H j x = c x then 1 else -1)) :
    ∀ Q : StdSimplex ℝ (Fin n),
      ∃ j, ∑ x, Q.weights x * (if H j x = c x then 0 else 1) ≤ 1 / 2 - γ :=
  ((weakLearnability_tfae hn H c γ).out 1 3).2 h

/-- The two constant hypotheses on one instance. -/
def constants : Fin 2 → Fin 1 → Bool := fun j _ => decide (j = 1)

-- With the target `true`, the second hypothesis has error `0` under every distribution, so the
-- characterization gives a mixed hypothesis of margin at least `1` at the instance.
example : ∃ P : StdSimplex ℝ (Fin 2),
    ∀ x, 2 * (1 / 2 : ℝ) ≤ ∑ j, P.weights j * (if constants j x = true then 1 else -1) := by
  refine ((weakLearnability_tfae (by norm_num) constants (fun _ => true) (1 / 2)).out 1 3).1 ?_
  intro Q
  exact ⟨1, by simp [constants]⟩

end CSLibExtTest.MachineLearning.BoostingMinimaxConverse
