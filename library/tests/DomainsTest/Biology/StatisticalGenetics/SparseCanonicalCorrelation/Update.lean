/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.SparseCanonicalCorrelation.Update
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open WantedExt.Biology.SparseCanonicalCorrelationWanted
open SoftThresholdBlock WithLp

-- Unequal weights on tied maxima, with slack in the Euclidean constraint.
example : IsSparseUpdate ![1, -1] 1 ![1 / 4, -3 / 4] := by
  apply IsSparseUpdate.of_isMaxOn (a := toLp 2 ![1, -1]) (u := toLp 2 ![1 / 4, -3 / 4])
  · norm_num
  · refine ⟨?_, ?_⟩
    · rw [← abs_of_nonneg (norm_nonneg _), ← sq_le_one_iff_abs_le_one,
        EuclideanSpace.real_norm_sq_eq]
      norm_num [Fin.sum_univ_two]
    · norm_num [mass, Fin.sum_univ_two]
  · intro w hw
    have h := hw.2
    simp [mass, Fin.sum_univ_two] at h
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    linarith [le_abs_self (w 0), neg_le_abs (w 1)]

-- Even a nonzero score must return the zero vector at budget zero.
example (z : Fin 2 → ℝ) : IsSparseUpdate z 0 0 := by
  apply IsSparseUpdate.of_isMaxOn (a := toLp 2 z) (u := 0) le_rfl
  · rw [feasible_zero]; exact rfl
  · rw [feasible_zero]
    rintro w rfl
    exact le_rfl
