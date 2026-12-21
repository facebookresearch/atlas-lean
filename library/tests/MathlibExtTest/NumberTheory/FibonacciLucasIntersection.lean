/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FibonacciLucasIntersection
import Mathlib.Tactic

open MetaMathlibExt

-- Index zero matters: the positive-index statement misses this common value.
example : Nat.fib 3 = lucasNumber 0 := (fib_eq_lucasNumber_iff 3 0).mpr (by decide)

example (m n : ℕ) (hn : 2 < n) : Nat.fib m ≠ lucasNumber n := by
  intro h
  have H := (fib_eq_lucasNumber_iff m n).mp h
  simp only [Prod.mk.injEq] at H
  omega
