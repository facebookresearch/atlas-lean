/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.TupleMoment

open MathlibExt.NumberTheory.SquarefreeBinomial

example (N : ℕ) (w : Fin 2 → ℕ → ℝ) (hw : ∀ i n, |w i n| ≤ 3)
    (hs : ∀ f : Fin 16 → Fin 2, ∀ i, (∀ j, j ≠ i → f j ≠ f i) →
      ∑ n ∈ Finset.range N, ∏ j, w (f j) n ≤ 0) :
    ∑ n ∈ Finset.range N, (∑ i, w i n) ^ 16 ≤
      ((2 : ℝ) ^ 8 * (2 ^ 8 * 8 ^ 16)) * (N * (3 : ℝ) ^ 16) := by
  simpa using tuple_moment w N le_rfl hw hs
