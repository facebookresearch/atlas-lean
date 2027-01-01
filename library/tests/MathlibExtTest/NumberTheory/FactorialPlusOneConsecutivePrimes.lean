/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FactorialPlusOneConsecutivePrimes
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.NormNum.Prime

open MathlibExt.NumberTheory.FactorialPlusOneConsecutivePrimesErdosProblem1058Wanted

example : {n : ℕ | IsErdosStewartSolution n}.Finite := erdosStewartSolutionsFinite_holds

example : ¬ IsErdosStewartSolution 0 := fun h ↦ (lt_irrefl 0) h.1

-- Only the second prime occurs: `5! + 1 = 11²`, with 7 absent.
example : IsErdosStewartSolution 5 := by
  refine ⟨by decide, 3, Or.inr ?_, ?_, ?_⟩
  · exact Nat.nth_prime_two_eq_five.le
  · rw [Nat.nth_prime_three_eq_seven]; decide
  intro r hr hd
  change r ∣ 11 ^ 2 at hd
  right
  rw [Nat.nth_prime_four_eq_eleven]
  exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow hd)
