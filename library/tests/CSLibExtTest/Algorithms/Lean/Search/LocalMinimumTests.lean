/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Search.LocalMinimum
import Mathlib.Tactic

/-! # Tests for finding a local minimum

For the array $3, 1, 4, 1, 5, 9, 2, 6$ the search answers a local minimum with at most $3$
comparisons of adjacent entries; it answers index $1$, whose entry $1$ is below $3$ and $4$. For
every correct program some integer array of $8$ entries needs at least $3$ comparisons.

The examples on the array have no hypothesis; the last one holds for every program that is right on
all integer arrays. -/

namespace CSLibExtTest.Algorithms.Lean.LocalMinimum

open Cslib Cslib.Algorithms.Lean.LocalMinimum

-- the array `3, 1, 4, 1, 5, 9, 2, 6`, then `0`
private def a : ℕ → ℤ := fun i => [3, 1, 4, 1, 5, 9, 2, 6].getD i 0

/-- The search answers a local minimum with at most $3$ comparisons. -/
example : IsLocalMinimum a 8 ((search 8).eval (oracle a)) ∧
    (search 8).countQueries (oracle a) ≤ 3 :=
  ⟨isLocalMinimum_search a (by norm_num), (countQueries_search a 8).trans (by decide)⟩

/-- The search answers index $1$. -/
example : (search 8).eval (oracle a) = 1 := by
  simp only [search]
  rw [go.eq_def]
  simp [oracle, a]
  rw [go.eq_def]
  simp [oracle, a]
  rw [go.eq_def]
  simp [oracle, a]
  rw [go.eq_def]
  simp

/-- For every correct program, some integer array of $8$ entries needs at least $3$ comparisons. -/
example (p : FreeM Ask ℕ) (hp : ∀ a : ℕ → ℤ, IsLocalMinimum a 8 (p.eval (oracle a))) :
    ∃ a : ℕ → ℤ, 3 ≤ p.countQueries (oracle a) := by
  obtain ⟨a, ha⟩ := exists_le_countQueries (by norm_num) p hp
  exact ⟨a, le_trans (by decide) ha⟩

end CSLibExtTest.Algorithms.Lean.LocalMinimum
