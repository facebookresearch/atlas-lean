/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EqualConsecutiveDivisorCountsErdosProblem946

/-! Tests for `infinitelyManyEqualConsecutiveDivisorCounts_holds`. -/

open MathlibExt.NumberTheory.EqualConsecutiveDivisorCountsErdosProblem946Wanted

-- Beyond every bound there is `n` with `τ(n) = τ(n + 1)`, stated without the named proposition.
example (L : ℕ) : ∃ n : ℕ, L < n ∧ n.divisors.card = (n + 1).divisors.card := by
  obtain ⟨n, hn, hL⟩ := infinitelyManyEqualConsecutiveDivisorCounts_holds.exists_gt L
  exact ⟨n, hL, hn⟩

-- Above every bound there are two distinct such `n`.
example (L : ℕ) : ∃ m n : ℕ, L < m ∧ m < n ∧ m.divisors.card = (m + 1).divisors.card ∧
    n.divisors.card = (n + 1).divisors.card := by
  obtain ⟨m, hm, hLm⟩ := infinitelyManyEqualConsecutiveDivisorCounts_holds.exists_gt L
  obtain ⟨n, hn, hmn⟩ := infinitelyManyEqualConsecutiveDivisorCounts_holds.exists_gt m
  exact ⟨m, n, hLm, hmn, hm, hn⟩

-- The set is not contained in any initial segment `{0, …, L}`.
example (L : ℕ) : ¬ {n : ℕ | n.divisors.card = (n + 1).divisors.card} ⊆ Set.Iic L :=
  fun h ↦ infinitelyManyEqualConsecutiveDivisorCounts_holds ((Set.finite_Iic L).subset h)

-- Concrete members: `τ(14) = τ(15) = 4` and `τ(33) = τ(34) = 4`.
example : (14 : ℕ) ∈ {n : ℕ | n.divisors.card = (n + 1).divisors.card} := by
  decide

example : (33 : ℕ) ∈ {n : ℕ | n.divisors.card = (n + 1).divisors.card} := by
  decide

-- Not every `n` qualifies: `τ(4) = 3` while `τ(5) = 2`.
example : (4 : ℕ) ∉ {n : ℕ | n.divisors.card = (n + 1).divisors.card} := by
  decide
