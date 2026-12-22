/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareOfSparsePolynomial

open MathlibExt.NumberTheory.SquareOfSparsePolynomialErdosProblem485Wanted
open Polynomial Finset

-- The public proposition unfolds without any nonvanishing or degree hypotheses.
example : ∀ m : ℕ, ∃ k : ℕ, ∀ P : ℚ[X], k ≤ #P.support → m ≤ #(P ^ 2).support :=
  squareTermCountTendsToInfinity_holds

-- A uniform bound in the reverse direction, including the case m = 0.
example (m : ℕ) : ∃ k : ℕ, ∀ P : ℚ[X], #(P ^ 2).support ≤ m → #P.support < k := by
  obtain ⟨k, hk⟩ := squareTermCountTendsToInfinity_holds (m + 1)
  exact ⟨k, fun P h ↦ lt_of_not_ge fun he ↦ (Nat.not_succ_le_self m) ((hk P he).trans h)⟩
