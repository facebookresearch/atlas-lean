/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.PrimeRecurrence

/-!
# Both shifts at relative size one half
-/

open MathlibExt.Combinatorics.PrimeWalk Finset

example : ∃ M : ℕ, ∀ N ≥ M, ∀ A : Finset ℕ, A ⊆ range N → N ≤ 2 * A.card →
    ∃ p : ℕ, p.Prime ∧ ∃ x ∈ A, x + (p - 1) ∈ A :=
  shifted_pair (by decide) (e := 0) (.inl rfl)

example : ∃ M : ℕ, ∀ N ≥ M, ∀ A : Finset ℕ, A ⊆ range N → N ≤ 2 * A.card →
    ∃ p : ℕ, p.Prime ∧ ∃ x ∈ A, x + (p + 1) ∈ A := by
  simpa using shifted_pair (D := 2) (by decide) (e := 2) (.inr rfl)
