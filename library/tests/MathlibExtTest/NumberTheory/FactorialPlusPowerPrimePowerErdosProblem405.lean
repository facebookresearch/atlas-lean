/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FactorialPlusPowerPrimePowerErdosProblem405
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Lattice

namespace MathlibExtTest.NumberTheory.FactorialPlusPowerPrimePowerErdosProblem405

open MathlibExt.NumberTheory.FactorialPlusPowerPrimePowerErdosProblem405Wanted

private def solutions : Set (ℕ × ℕ × ℕ) :=
  {(a, k, p) | p.Prime ∧ Odd p ∧ (p - 1).factorial + a ^ (p - 1) = p ^ k}

-- The bound on primes holds uniformly in both the base and the exponent.
example : ∃ N : ℕ, ∀ a k p : ℕ, p.Prime → Odd p →
    (p - 1).factorial + a ^ (p - 1) = p ^ k → p ≤ N := by
  have h : solutions.Finite := finitelyManyFactorialPowerSolutions_holds
  obtain ⟨N, hN⟩ := (h.image fun s => s.2.2).bddAbove
  exact ⟨N, fun a k p hp ho he => hN ⟨(a, k, p), ⟨hp, ho, he⟩, rfl⟩⟩

example : (1, 1, 3) ∈ solutions := ⟨by decide, ⟨1, rfl⟩, rfl⟩
example : (5, 3, 3) ∈ solutions := ⟨by decide, ⟨1, rfl⟩, rfl⟩
example : (1, 2, 5) ∈ solutions := ⟨by decide, ⟨2, rfl⟩, rfl⟩

-- The prime 2 is excluded even though 1! + 3 = 2².
example : (3, 2, 2) ∉ solutions := fun h => h.2.1.not_two_dvd_nat (dvd_refl 2)

end MathlibExtTest.NumberTheory.FactorialPlusPowerPrimePowerErdosProblem405
