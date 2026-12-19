/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.GallagherLargerSieve
import Mathlib.Tactic.NormNum.Prime

open ArithmeticFunction Finset MathlibExt.NumberTheory

-- Repeated powers of the same prime are allowed, and the bound is sharp for this singleton.
example : (({1} : Finset ℕ).card : ℝ) ≤
    ((∑ q ∈ ({2, 4} : Finset ℕ), vonMangoldt q) - Real.log 1) /
      ((∑ q ∈ ({2, 4} : Finset ℕ), vonMangoldt q / 1) - Real.log 1) := by
  convert gallagher_larger_sieve (N := 1) le_rfl {1} {2, 4} (fun _ => 1) ?_ ?_ ?_ ?_ ?_ using 1
  · simp only [Nat.cast_one]
  · decide
  · intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact Nat.prime_two.isPrimePow
    · exact ⟨2, 2, Nat.prime_two.prime, by decide, rfl⟩
  · simp
  · simp
  · simp only [sum_insert (by decide : 2 ∉ ({4} : Finset ℕ)), sum_singleton, Nat.cast_one,
      div_one, Real.log_one, sub_zero]
    exact add_pos_of_pos_of_nonneg (vonMangoldt_pos_iff.mpr Nat.prime_two.isPrimePow)
      vonMangoldt_nonneg
