/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreePowerfulSummandsErdosProblem941Wanted
import Mathlib.Order.Filter.AtTopBot.Basic

namespace MathlibExt.NumberTheory.ThreePowerfulSummandsErdosProblem941Wanted

-- Use the public theorem at the exact list-valued statement, including the bound on the length.
example : ∃ N : ℕ, ∀ n ≥ N, ∃ s : List ℕ,
    s.length ≤ 3 ∧ (∀ x ∈ s, Nat.IsKFull 2 x) ∧ s.sum = n :=
  Filter.eventually_atTop.mp sumOfAtMostThreePowerful_holds

-- A repeated nonsquare summand is allowed, as is 1.
example : ∃ s : List ℕ, s.length ≤ 3 ∧ (∀ x ∈ s, Nat.IsKFull 2 x) ∧ s.sum = 55 := by
  have h : Nat.IsKFull 2 27 := by
    simpa using Nat.isKFull_prime_pow_mul (p := 3) (e := 3) (by decide) (by decide)
      (Nat.isKFull_one 2)
  exact ⟨[1, 27, 27], by decide, by simp [Nat.isKFull_one, h], by decide⟩

-- A zero term cannot be used as padding, and a prime factor of exponent one disqualifies 12.
example : ¬ Nat.IsKFull 2 0 ∧ ¬ Nat.IsKFull 2 12 := by
  refine ⟨Nat.not_isKFull_zero 2, fun h => ?_⟩
  exact (by decide : ¬ 3 ^ 2 ∣ 12) (h.2 3 (by decide) (by decide))

#print axioms sumOfAtMostThreePowerful_holds

end MathlibExt.NumberTheory.ThreePowerfulSummandsErdosProblem941Wanted
