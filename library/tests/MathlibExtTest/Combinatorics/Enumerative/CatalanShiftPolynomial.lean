/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.CatalanShiftPolynomial

open Finset MetaMathlibExt

-- Compute the degree-two polynomial on each side independently of the new theorem.
example (x : ℂ) :
    (∑ k ∈ range (2 + 1),
      (-1 : ℂ) ^ (2 - k) * ((2 : ℕ).choose k : ℂ) / (k + 2) / 2 ^ k *
        ((2 * (k + 1)).choose (k + 1) : ℂ) * (1 - x) ^ (2 - k)) = x ^ 2 + 1 / 4 := by
  norm_num [sum_range_succ, Nat.choose]
  ring

example (x : ℂ) :
    (∑ k ∈ range (2 / 2 + 1),
      ((2 : ℕ).choose (2 * k) : ℂ) / (k + 1) / 2 ^ (2 * k) *
        ((2 * k).choose k : ℂ) * x ^ (2 - 2 * k)) = x ^ 2 + 1 / 4 := by
  norm_num [sum_range_succ, Nat.choose]

-- The theorem applies at the point excluded by the rescaling substitution.
example :
    (∑ k ∈ range (2 + 1),
      (-1 : ℂ) ^ (2 - k) * ((2 : ℕ).choose k : ℂ) / (k + 2) / 2 ^ k *
        ((2 * (k + 1)).choose (k + 1) : ℂ) * (1 - 0) ^ (2 - k)) = 1 / 4 := by
  rw [sum_choose_centralBinom_succ_one_sub_pow 2 0]
  norm_num [sum_range_succ, Nat.choose]
