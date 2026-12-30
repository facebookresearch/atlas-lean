/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AlmostPrimeIndexPrimesOfSemiprimeIndex

open MetaMathlibExt Filter

-- The fourth prime is counted: the first semiprime index is a square, and indices start at one.
example : 7 ∈ almostPrimeIndexSet 1 [2] := by
  rw [mem_almostPrimeIndexSet_cons, almostPrimeIndexSet_nil]
  refine ⟨4, (by decide : Nat.Prime 2).sq_isAlmostPrime_two, by decide, ?_⟩
  rw [show Nat.IsAlmostPrime 1 = Nat.Prime from funext fun _ =>
    propext Nat.isAlmostPrime_one_iff]
  have h : Nat.count Nat.Prime 7 = 3 := by decide
  rw [show 4 - 1 = (3 : ℕ) by decide, ← h, Nat.nth_count (by decide : Nat.Prime 7)]

example : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
    ‖(Set.ncard {n : ℕ | n ∈ almostPrimeIndexSet 1 [2] ∧ (n : ℝ) ≤ x} : ℝ) -
        x / Real.log x ^ 2 * (Real.log (Real.log x) + meisselMertensConstant +
          ((Real.log (Real.log x) + meisselMertensConstant) * (Real.log (Real.log x) + 1) +
            (meisselMertensConstant - 1 - Real.eulerMascheroniConstant -
              ∑' p : Nat.Primes, Real.log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)))) /
            Real.log x)‖ ≤ C * ‖x * Real.log (Real.log x) ^ 3 / Real.log x ^ 4‖ :=
  Asymptotics.isBigO_iff.mp primes_of_semiprime_index_count_asymptotic
