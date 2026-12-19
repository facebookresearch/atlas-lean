/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ReciprocalBinomialPolynomial
import Mathlib.Tactic.NormNum

open Finset MetaMathlibExt

-- Degree zero is not normalized to one when the lower Gamma argument is two.
example (x : ℂ) : (gammaBinom 4 2)⁻¹ = (2 : ℂ) / 3 * (gammaBinom 4 3)⁻¹ := by
  have h := sum_inv_gammaBinom_one_sub_pow 0 1 2 x (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

-- At x = 3 the degree-two polynomial with (u, v) = (1, 0) has value 11/2.
-- Evaluate both expressions independently, without the polynomial identity.
example : ∑ k ∈ range 3, (-1 : ℂ) ^ (2 - k) * (Nat.choose 2 k : ℂ) *
    (gammaBinom (k + 2) 2)⁻¹ * (1 - 3) ^ (2 - k) = 11 / 2 := by
  simp only [sum_range_succ, sum_range_zero]
  norm_num [show gammaBinom 2 2 = 1 by
      simpa only [Nat.choose_self, Nat.cast_one, Nat.cast_ofNat] using gammaBinom_natCast 2 2,
    show gammaBinom 3 2 = 3 from gammaBinom_natCast 3 2,
    show gammaBinom 4 2 = 6 from gammaBinom_natCast 4 2]

example : (2 : ℂ) * ∑ k ∈ range 3, (-1 : ℂ) ^ k * (Nat.choose 2 k : ℂ) *
    (gammaBinom (k + 2) 1)⁻¹ * 3 ^ (2 - k) = 11 / 2 := by
  simp only [sum_range_succ, sum_range_zero]
  norm_num [show gammaBinom 2 1 = 2 by simpa using gammaBinom_natCast 2 1,
    show gammaBinom 3 1 = 3 by simpa using gammaBinom_natCast 3 1,
    show gammaBinom 4 1 = 4 by simpa using gammaBinom_natCast 4 1]
