/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NearSquarePellSmallNormIsSquare

import Mathlib.Tactic.NormNum.IsSquare

open MetaMathlibExt

example (x y : ℤ) : |x ^ 2 - 26 * y ^ 2| ≠ 3 := by
  intro h
  have H := near_square_pell_small_norm_is_square 5 3 (by decide) x y
    (by norm_num at h ⊢; exact h.symm)
  exact (by norm_num : ¬ IsSquare (3 : ℕ)) H

-- The zero norm is allowed: for `t = 1` and `x = y = 0` the norm `0 < 2` is a square.
example : IsSquare (0 : ℕ) :=
  near_square_pell_small_norm_is_square 1 0 (by decide) 0 0 (by norm_num)
