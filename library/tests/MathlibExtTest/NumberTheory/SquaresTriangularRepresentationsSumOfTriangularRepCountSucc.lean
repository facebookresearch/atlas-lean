/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquaresTriangularRepresentationsSumOfTriangularRepCountSucc

/-!
# Tests for the recurrence of the triangular representation numbers

Two instances of `MetaMathlibExt.sumOfTriangularRepCount_succ`: at `n = 0` it says
`t_k(1) = k t_k(0)` for every integer `k`, since `b_1 = 1`; at `k = 1` and `n = 1` both sides
are `0`, and the right side vanishes only because `b_2 = -1/2`.
-/

namespace MathlibExtTest.NumberTheory.SquaresTriangularRepresentationsSumOfTriangularRepCountSucc

open MetaMathlibExt

/-- At $n = 0$ the recurrence reads $t_k(1) = k \, b_1 \, t_k(0) = k \, t_k(0)$, since $b_1 = 1$. -/
example (k : ℤ) : (sumOfTriangularRepCount k 1 : ℚ) = k * sumOfTriangularRepCount k 0 := by
  have hb : triangularLogCoeff 1 = 1 := by
    rw [triangularLogCoeff]
    with_unfolding_all decide
  rw [sumOfTriangularRepCount_succ k 0]
  simp [hb]

/-- At $k = 1$ and $n = 1$ the right side is
$(b_1 \, t_1(1) + 2 \, b_2 \, t_1(0)) / 2 = (1 - 1)/2 = 0$, which is $t_1(2) = 0$: the number $2$ is
not triangular. -/
example : (sumOfTriangularRepCount 1 2 : ℚ) = 0 ∧
    ∑ j ∈ Finset.range (1 + 1), ((1 : ℤ) : ℚ) * (j + 1) * triangularLogCoeff (j + 1) / (1 + 1) *
      sumOfTriangularRepCount 1 (1 - j) = 0 := by
  have ht (m : ℕ) : sumOfTriangularRepCount 1 m = PowerSeries.coeff m triangularThetaSeries := by
    simp [sumOfTriangularRepCount]
  have h2 : (sumOfTriangularRepCount 1 2 : ℚ) = 0 := by
    rw [ht, coeff_triangularThetaSeries_small.2.2.1]
    rfl
  refine ⟨h2, ?_⟩
  rw [← h2]
  exact (sumOfTriangularRepCount_succ 1 1).symm

end MathlibExtTest.NumberTheory.SquaresTriangularRepresentationsSumOfTriangularRepCountSucc
