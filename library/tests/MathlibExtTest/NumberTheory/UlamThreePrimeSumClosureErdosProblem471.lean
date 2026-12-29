/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.UlamThreePrimeSumClosureErdosProblem471

open MathlibExt.NumberTheory.UlamThreePrimeSumClosureErdosProblem471Wanted

example : ∃ Q : Finset ℕ, (∀ q ∈ Q, q.Prime) ∧ ∀ M : ℕ, ∃ i : ℕ, M < (ulamStep^[i] Q).card := by
  obtain ⟨Q, hQ, h⟩ := threePrimeSumClosureUnbounded_holds
  refine ⟨Q, hQ, fun M => ?_⟩
  obtain ⟨i, hi⟩ := h (M + 1)
  exact ⟨i, hi⟩

example : 19 ∈ ulamStep {3, 5, 11} := by decide
example : 11 ∉ ulamStep {3, 5} := by decide
