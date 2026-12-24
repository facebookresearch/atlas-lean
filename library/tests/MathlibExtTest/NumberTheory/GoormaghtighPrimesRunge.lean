/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GoormaghtighPrimesRunge
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open MetaMathlibExt Finset

-- Both possible values occur, already with a second representation of length three.
example : ∑ i ∈ range 5, 2 ^ i = (31 : ℕ) := by
  have h := goormaghtigh_eq_of_gcd_sub_one_gt_one_of_le_fifty 2 5 5 3 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by simp [sum_range_succ])
  exact h.resolve_right (by simp [sum_range_succ])

example : ∑ i ∈ range 13, 2 ^ i = (8191 : ℕ) := by
  have h := goormaghtigh_eq_of_gcd_sub_one_gt_one_of_le_fifty 2 90 13 3 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by simp [sum_range_succ])
  exact h.resolve_left (by simp [sum_range_succ])

-- The upper length endpoint is inclusive, without any primality restriction.
example {x y : ℕ} (hx : 3 ≤ x) (hxy : x < y) :
    ∑ i ∈ range 50, x ^ i ≠ ∑ i ∈ range 8, y ^ i := by
  intro he
  have h := goormaghtigh_eq_of_gcd_sub_one_gt_one_of_le_fifty x y 50 8 (by omega) hxy
    (by decide) (by decide) (by decide) he
  have hpow : 3 ^ 9 ≤ ∑ i ∈ range 50, x ^ i :=
    (Nat.pow_le_pow_left hx 9).trans (single_le_sum (f := fun i => x ^ i)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by decide)))
  omega
