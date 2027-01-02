/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.FactorWeights

open MathlibExt.NumberTheory.SquarefreeBinomial

open scoped ArithmeticFunction

example (U n : ℕ) (hn : U < n) :
    ∃ A B C D : ℕ → ℝ, C U = 0 ∧ D U = 0 ∧
      Λ n = ∑ m ∈ n.divisors, (A m * Real.log (n / m : ℕ) - B m + C m * D (n / m)) := by
  obtain ⟨A, B, C, D, _, _, _, h, e⟩ := vaughan_weights U
  exact ⟨A, B, C, D, (h U le_rfl).1, (h U le_rfl).2, e n hn⟩
