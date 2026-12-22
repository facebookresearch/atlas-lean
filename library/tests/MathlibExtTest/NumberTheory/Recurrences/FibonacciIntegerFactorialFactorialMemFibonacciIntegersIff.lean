/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.FibonacciIntegerFactorialFactorialMemFibonacciIntegersIff

/-! # Testing the cutoff for factorials in the Fibonacci subgroup -/

open MetaMathlibExt

example : ∃ u ∈ Subgroup.closure {u : ℚˣ | ∃ m : ℕ, 0 < m ∧ (u : ℚ) = Nat.fib m},
    (u : ℚ) = Nat.factorial 36 :=
  (factorial_mem_fibonacciIntegers_iff 36).mpr le_rfl

example (u : ℚˣ)
    (hu : u ∈ Subgroup.closure {v : ℚˣ | ∃ m : ℕ, 0 < m ∧ (v : ℚ) = Nat.fib m}) :
    (u : ℚ) ≠ Nat.factorial 37 := by
  intro h
  exact (by decide : ¬ 37 ≤ (36 : ℕ)) ((factorial_mem_fibonacciIntegers_iff 37).mp ⟨u, hu, h⟩)
