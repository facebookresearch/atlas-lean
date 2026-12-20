/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SmoothNumbers.CountingRecursion

open Finset

-- Removing one copy of the largest prime still allows powers of two in the cofactor.
example : #(Nat.smoothNumbersUpTo 8 3) = 1 + #(Nat.smoothNumbersUpTo 4 3) := by
  have h := Nat.card_smoothNumbersUpTo_eq_one_add_sum 8 2 (by norm_num) (by norm_num)
  have hP : Nat.primesLE 2 = {2} := by decide
  norm_num [hP, Finset.sum_singleton] at h
  exact h

example (x : ℝ) (hx : 1 ≤ x) : #(Nat.smoothNumbersUpTo ⌊x⌋₊ 2) = 1 := by
  have h := Nat.card_smoothNumbersUpTo_eq_one_add_sum x 1 hx le_rfl
  have hm : min ⌊x⌋₊ 1 = 1 := min_eq_right (by simpa using hx)
  simpa [hm] using h
