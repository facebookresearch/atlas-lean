/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TotientSquareExactExceptions

open MetaMathlibExt

example (n : ℕ) (hn : 0 < n) (h : n.totient ^ 2 = n) : n = 1 ∨ n = 4 :=
  ((totient_square_eq_and_small_values n hn).1).mp h

example (n : ℕ) (hn : 0 < n) (h : n.totient ≤ 10) : n ≤ 30 := by
  have H := (totient_square_eq_and_small_values n hn).2.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton] at H; omega
