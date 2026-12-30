/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.RepdigitSmallPosition

open MathlibExt.NumberTheory.NearRepdigit

-- A zero exceptional digit gives a negative correction term.
example : Set.Finite {x : ℕ | ∃ m n : ℕ, 2 * n < m ∧ x ^ 3 < 10 ^ m ∧
    9 * (x : ℤ) ^ 3 + 1 + 9 * 10 ^ n = 10 ^ m} := by
  apply (finite_small_positions (l := 3) (c := 1) (d := 0) (by decide)
    (by decide) (by decide)).subset
  rintro x ⟨m, n, hn, hx, he⟩
  refine ⟨m, n, by omega, hx, ?_⟩
  push_cast
  linarith
