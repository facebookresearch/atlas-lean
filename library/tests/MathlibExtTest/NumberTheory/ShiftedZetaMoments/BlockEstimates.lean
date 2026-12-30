/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.BlockEstimates

/-! # One constant term and a normalized power on an empty block -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example (β α : Fin 1 → ℝ) (h : ∀ k, 0 ≤ β k) :
    BlockBound ∅ 2 0 (fun t => truncExp 1 (block (cutCoeff β α 1) ∅ t)) := by
  simpa using bound_trunc_block h α one_pos le_rfl one_pos (Finset.empty_subset _) 1

example (β α : Fin 1 → ℝ) (h : ∀ k, 0 ≤ β k) :
    BlockBound ∅ 2 (-1) (fun t => block (cutCoeff β α 1) ∅ t) := by
  simpa using bound_power_block h α one_pos one_pos (Finset.empty_subset _)
    (r := 1) one_pos (A := 1) le_rfl (K := 1) one_pos (by simp)

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
