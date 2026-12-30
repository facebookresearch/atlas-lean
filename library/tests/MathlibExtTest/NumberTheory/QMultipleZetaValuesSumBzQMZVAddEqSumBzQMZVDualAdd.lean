/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QMultipleZetaValuesSumBzQMZVAddEqSumBzQMZVDualAdd

open MetaMathlibExt

-- Incrementing [3] once gives two terms on the dual side, whose depth is two.
example : bzQMZV [4] = bzQMZV [2, 2] + bzQMZV [3, 1] := by
  have h := sum_bzQMZV_add_eq_sum_bzQMZV_dual_add [(2, 1)] (by simp) 1
  change (∑ cs ∈ Finset.Nat.antidiagonalTuple 1 1,
      bzQMZV (List.zipWith (· + ·) [3] (List.ofFn cs))) =
    ∑ cs ∈ Finset.Nat.antidiagonalTuple 2 1,
      bzQMZV (List.zipWith (· + ·) [2, 1] (List.ofFn cs)) at h
  rw [Finset.Nat.antidiagonalTuple_one, Finset.sum_singleton,
    show Finset.Nat.antidiagonalTuple 2 1 = {![0, 1], ![1, 0]} by decide,
    Finset.sum_pair (by decide)] at h
  exact h

-- At increment zero, duality reverses the order of the two blocks as well as swapping them.
example : bzQMZV [2, 3] = bzQMZV [2, 1, 2] := by
  have h := sum_bzQMZV_add_eq_sum_bzQMZV_dual_add [(1, 1), (2, 1)] (by simp) 0
  simp only [Finset.Nat.antidiagonalTuple_zero_right, Finset.sum_singleton] at h
  exact h
