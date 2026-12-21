/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.TribonacciWythoffTribonacciLeftmostCarryBoundaryWeight

/-!
# Tests for the boundary and weight under leftmost carrying

Concrete carries before, at and after the improper boundary exercise unchanged and
increased boundary positions, and unchanged and decreased improper weights.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.TribonacciWythoffTribonacciLeftmostCarryBoundaryWeight

open MetaMathlibExt

example :
    5 ≤ ([1, 0, 0, 0, 0, 2] : List ℕ).findIdx (fun d => 2 ≤ d) ∧
      tribonacciImproperWeight [1, 0, 0, 0, 0, 2] ≤ 2 := by
  exact tribonacciLeftmostCarry_boundary_weight [1, 1, 1, 0, 2] [1, 0, 0, 0, 0, 2]
    (by decide) (by decide) (by decide)

example :
    1 ≤ ([1, 2, 0, 0] : List ℕ).findIdx (fun d => 2 ≤ d) ∧
      tribonacciImproperWeight [1, 2, 0, 0] ≤ 5 := by
  exact tribonacciLeftmostCarry_boundary_weight [3, 1, 1] [1, 2, 0, 0]
    (by decide) (by decide) (by decide)

example :
    1 ≤ ([1, 1, 0, 0, 0, 3] : List ℕ).findIdx (fun d => 2 ≤ d) ∧
      tribonacciImproperWeight [1, 1, 0, 0, 0, 3] ≤ 7 := by
  exact tribonacciLeftmostCarry_boundary_weight [2, 1, 1, 0, 3] [1, 1, 0, 0, 0, 3]
    (by decide) (by decide) (by decide)

example :
    1 ≤ ([0, 2, 1, 0, 0, 0, 3] : List ℕ).findIdx (fun d => 2 ≤ d) ∧
      tribonacciImproperWeight [0, 2, 1, 0, 0, 0, 3] ≤ 8 := by
  exact tribonacciLeftmostCarry_boundary_weight [2, 0, 1, 1, 1, 3] [0, 2, 1, 0, 0, 0, 3]
    (by decide) (by decide) (by decide)

example :
    2 ≤ ([1, 0, 2, 0] : List ℕ).findIdx (fun d => 2 ≤ d) ∧
      tribonacciImproperWeight [1, 0, 2, 0] ≤ 5 := by
  exact tribonacciLeftmostCarry_boundary_weight [1, 3, 1] [1, 0, 2, 0]
    (by decide) (by decide) (by decide)

example :
    3 ≤ ([1, 0, 0, 2] : List ℕ).findIdx (fun d => 2 ≤ d) ∧
      tribonacciImproperWeight [1, 0, 0, 2] ≤ 5 := by
  exact tribonacciLeftmostCarry_boundary_weight [1, 1, 3] [1, 0, 0, 2]
    (by decide) (by decide) (by decide)

example :
    4 ≤ ([0, 1, 1, 1, 2, 2, 2] : List ℕ).findIdx (fun d => 2 ≤ d) ∧
      tribonacciImproperWeight [0, 1, 1, 1, 2, 2, 2] ≤ 9 := by
  exact tribonacciLeftmostCarry_boundary_weight [1, 1, 0, 3, 3, 3] [0, 1, 1, 1, 2, 2, 2]
    (by decide) (by decide) (by decide)

end MathlibExtTest.Combinatorics.Enumerative.TribonacciWythoffTribonacciLeftmostCarryBoundaryWeight
