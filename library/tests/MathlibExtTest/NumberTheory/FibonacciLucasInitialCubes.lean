/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FibonacciLucasInitialCubes
import Mathlib.Tactic

open MetaMathlibExt

example : Nat.fib 0 = ∑ i ∈ Finset.range 0, (i + 1) ^ 3 :=
  (fib_eq_sum_initial_cubes_iff 0 0).mpr (by decide)

example (x n : ℕ) (hx : 2 ≤ x) : lucasNumber n ≠ ∑ i ∈ Finset.range x, (i + 1) ^ 3 := by
  intro h
  have := (lucasNumber_eq_sum_initial_cubes_iff n x).mp h
  omega
