/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Sketching.TensorEmbeddingLimit
import Mathlib.Tactic.NormNum

/-! # Equal and unequal shared ranks, and the two substitution-rate endpoints -/

namespace Cslib.Bioinformatics.Sketching.TensorEmbedding.Tests

open Finset Filter Topology

-- Six ordered pairs of two-subsets have union of size three. Only four match ranks.
example : ∑ p : Positions 3 2 × Positions 3 2 with #(p.1.val ∪ p.2.val) = 3,
    sameRank (positions p.1) (positions p.2) = 4 := by
  simpa using sum_sameRank_of_union_card 3 1

example (n : ℕ) : expectedSquaredDistance n 2 4 0 / n.choose 3 = 0 := by
  rw [expectedSquaredDistance_zero_rate n 2 (by decide : 2 ≤ 4), zero_div]

-- At rate one the coefficient for order two on a four-letter alphabet is two.
example : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n,
    expectedSquaredDistance n 2 4 1 / n.choose 3 = (1 + ε n) * 2 := by
  have h := expectedSquaredDistance_asymptotic (by decide : 1 ≤ 2) (by decide : 2 ≤ 4)
    (⟨1, by simp⟩ : Set.Icc (0 : ℝ) 1)
  norm_num at h
  exact h

end Cslib.Bioinformatics.Sketching.TensorEmbedding.Tests
