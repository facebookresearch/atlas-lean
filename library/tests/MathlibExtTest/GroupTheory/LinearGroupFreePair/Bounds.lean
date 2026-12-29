/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LinearGroupFreePair.Bounds

/-!
# A rank-preserving square
-/

open MathlibExt.GroupTheory.LinearGroupFreePair
open Matrix

example {K : Type} [NormedField K] {n : ℕ} (A : Mat n K) (h : (A ^ 2).rank = A.rank) :
    ∃ C : ℝ, ∀ x, ‖A *ᵥ x‖ ≤ C * ‖(A ^ 2) *ᵥ x‖ := by
  rw [sq] at h ⊢
  simpa only [mulVec_mulVec] using norm_of_rank A A h
