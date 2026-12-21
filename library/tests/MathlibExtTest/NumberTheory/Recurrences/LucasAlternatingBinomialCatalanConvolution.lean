/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Recurrences.LucasAlternatingBinomialCatalanConvolution

/-! # Tests for the alternating binomial-Catalan convolution -/

open Finset MetaMathlibExt

-- For `n = 0` the single term has a factor `U₀`, hence the sum is zero for every `p`.
example (p : ℤ) :
    ∑ k ∈ range (2 * 0 + 1),
        (-1 : ℤ) ^ k * ((4 * 0 : ℕ).choose (2 * k) * catalan k * catalan (2 * 0 - k) : ℤ) *
          lucasU ⟨p, -1, by decide⟩ (2 * 0 - k) * lucasV ⟨p, -1, by decide⟩ k = 0 := by
  rw [lucasU_lucasV_sum_choose_catalan_alternating]
  simp [lucasU_zero]

-- For `p = 1` and `n = 1` the signed summands are `4`, `-6`, and `0`.
-- Compute the sum independently of the theorem, and check that the theorem gives the same value.
example :
    (∑ k ∈ range (2 * 1 + 1),
        (-1 : ℤ) ^ k * ((4 * 1 : ℕ).choose (2 * k) * catalan k * catalan (2 * 1 - k) : ℤ) *
          lucasU ⟨1, -1, by decide⟩ (2 * 1 - k) * lucasV ⟨1, -1, by decide⟩ k) = -2 ∧
      (-1 : ℤ) ^ 1 * (catalan 1 * catalan (2 * 1) : ℤ) *
        lucasU ⟨1, -1, by decide⟩ (2 * 1) = -2 := by
  constructor
  · norm_num [sum_range_succ, Nat.choose, catalan_zero, catalan_one, catalan_two]
    decide
  · norm_num [catalan_one, catalan_two]
    decide
