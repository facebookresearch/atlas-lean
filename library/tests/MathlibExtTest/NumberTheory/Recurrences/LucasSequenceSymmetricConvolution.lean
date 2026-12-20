/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
import Mathlib.Tactic.NormNum

/-! # Tests for the symmetric weighted sum of Lucas sequence products -/

open MetaMathlibExt
open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted

private noncomputable def weight (i j : ℕ) : ℝ := (i : ℝ) * j - 2

private noncomputable def lhs (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (n + 1), weight (n - i) i) *
    (lucasU fibonacciLucasParams (1 * n + 2 * 1) : ℝ)

private noncomputable def rhs (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), weight (n - i) i *
    (lucasV fibonacciLucasParams (1 * i + 1) : ℝ) *
    (lucasU fibonacciLucasParams (1 * (n - i) + 1) : ℝ)

-- The reflected pair has weight -2 and the fixed point has weight -1.
-- The first side is (-2 - 1 - 2) * 3 and the second is -2 * 1 * 2 - 1 * 3 * 1 - 2 * 4 * 1.
example : lhs 2 = -15 ∧ rhs 2 = -15 := by
  have h₁ : lucasNumber 1 = 1 := by
    rw [lucasNumber_add_one_eq_fib_add_fib 0]
    norm_num [Nat.fib_zero, Nat.fib_two]
  have h₂ : lucasNumber 2 = 3 := by
    rw [lucasNumber_add_one_eq_fib_add_fib 1]
    norm_num [Nat.fib_add_two, Nat.fib_one, Nat.fib_two]
  have h₃ : lucasNumber 3 = 4 := by
    rw [lucasNumber_add_one_eq_fib_add_fib 2]
    norm_num [Nat.fib_add_two, Nat.fib_one, Nat.fib_two]
  constructor <;>
    norm_num [lhs, rhs, weight, Finset.sum_range_succ, lucasU_fibonacciLucasParams,
      lucasV_fibonacciLucasParams, Nat.fib_add_two, Nat.fib_one, Nat.fib_two, h₁, h₂, h₃]

example : lhs 2 = rhs 2 :=
  sum_symm_mul_lucasU_eq_sum_mul_lucasV_mul_lucasU fibonacciLucasParams weight
    (fun i j => by simp only [weight, mul_comm]) 1 1 2
