/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FibonacciFiveTimesSquare
import Mathlib.Tactic

example : Nat.fib 5 = 5 * 1 ^ 2 := (Nat.fib_eq_five_mul_sq_iff 5 1).mpr (Or.inr rfl)

example (n x : ℕ) (hx : 1 < x) : Nat.fib n ≠ 5 * x ^ 2 := by
  intro h
  have H := (Nat.fib_eq_five_mul_sq_iff n x).mp h
  simp only [Prod.mk.injEq] at H
  omega
