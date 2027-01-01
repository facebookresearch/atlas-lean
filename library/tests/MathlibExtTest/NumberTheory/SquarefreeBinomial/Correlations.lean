/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.Correlations

open MathlibExt.NumberTheory.SquarefreeBinomial

open Finset

example (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (a b : ℕ)
    (hab : ((b - a : ℕ) : ℝ) ≤ 4) : ‖∑ t ∈ Ico a b, z t‖ ≤ (0 + 4) * 2 / 1 := by
  apply spaced_difference_bound a b 1 2 z hz (by norm_num) (by norm_num)
    (by norm_num at hab ⊢; exact hab) (by norm_num) (by norm_num)
  intro i hi j hj h
  omega
