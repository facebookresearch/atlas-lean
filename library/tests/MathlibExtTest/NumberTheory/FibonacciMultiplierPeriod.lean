/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FibonacciMultiplierPeriod

open MetaMathlibExt MathlibExt.NumberTheory.Recurrences.FibonacciSumDivisibilityWanted

example (m : ℕ) (hm : 1 < m) : fibEntryPoint m ∣ pisanoPeriod m := by
  rw [pisano_period_eq_entry_mul_order hm]; exact dvd_mul_right _ _

example : pisanoPeriod 13 = 28 := by
  change pisanoPeriod (Nat.fib 7) = 28
  rw [pisano_period_at_fibonacci (by decide),ite_eq_right (by decide : ¬ Even 7)]
