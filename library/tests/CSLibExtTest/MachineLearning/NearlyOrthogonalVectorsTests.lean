/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.NearlyOrthogonalVectors
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for many nearly orthogonal unit vectors

* $k = 3$, $n = 8$, $\gamma = 1$: as $4 \log 3 \le 8$, there are $3$ unit vectors of
  $\mathbb{R}^8$ with coordinates $\pm 1/\sqrt 8$, no two of them equal or opposite.
* $k = 128$, $n = 78$, $\gamma = 1/2$: as $16 \log 128 = 112 \log 2 \le 78$, there are more unit
  vectors than dimensions, $128$ in $\mathbb{R}^{78}$, with pairwise inner products less than
  $1/2$ in absolute value.

Every hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.NearlyOrthogonalVectorsTests

open Cslib.MachineLearning.Rademacher
open scoped InnerProductSpace

/-- Three unit vectors of $\mathbb{R}^8$ with pairwise inner products less than $1$. -/
example : ∃ v : Fin 3 → EuclideanSpace ℝ (Fin 8), (∀ a, ‖v a‖ = 1) ∧
    (∀ a b, a ≠ b → |⟪v a, v b⟫_ℝ| < 1) ∧
    ∀ a m, v a m = 1 / √8 ∨ v a m = -(1 / √8) := by
  have h := exists_unit_vectors_abs_inner_lt (k := 3) (n := 8) (by norm_num) (by norm_num)
    one_pos (by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      norm_num at this ⊢
      linarith)
  simpa using h

/-- $128$ unit vectors of $\mathbb{R}^{78}$ with pairwise inner products less than $1/2$. -/
example : ∃ v : Fin 128 → EuclideanSpace ℝ (Fin 78), (∀ a, ‖v a‖ = 1) ∧
    (∀ a b, a ≠ b → |⟪v a, v b⟫_ℝ| < 1 / 2) ∧
    ∀ a m, v a m = 1 / √78 ∨ v a m = -(1 / √78) := by
  have hlog : Real.log (128 : ℕ) = 7 * Real.log 2 := by
    rw [show ((128 : ℕ) : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]
    push_cast
    ring
  have h := exists_unit_vectors_abs_inner_lt (k := 128) (n := 78) (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2) (by
      rw [hlog]
      have := Real.log_two_lt_d9
      norm_num at this ⊢
      linarith)
  simpa using h

end CSLibExtTest.MachineLearning.NearlyOrthogonalVectorsTests
