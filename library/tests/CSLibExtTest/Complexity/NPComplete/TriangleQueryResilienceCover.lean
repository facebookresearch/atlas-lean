/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TriangleQueryResilienceCover

/-! # Tests for vertex covers encoded by triangle deletions -/

namespace CSLibExtTest.Complexity.NPComplete.TriangleQueryResilience

open MetaMathlibExt.Complexity.NPComplete.TriangleQueryResilience

-- Both edges share one diagonal, but their incidences have distinct indices.
example : coverInstance 3 1 [(0, 1), (1, 2)] =
    ([(0, 0), (1, 1), (2, 2), (0, 1), (1, 2)],
      [(0, 0), (1, 1), (1, 0), (2, 1)], [(0, 0), (1, 1), (0, 1), (1, 2)], 3) := rfl

example : TriangleQueryResilienceFeasible (coverInstance 3 1 [(0, 1), (1, 2)]) := by
  refine ((coverInstance_iff (by decide) (by decide) (by simp)).mpr ⟨{1}, ?_, ?_⟩).2 <;> simp

-- The middle triangle alone exhausts the budget when k = 0.
example : ¬ (WellFormed (coverInstance 2 0 [(0, 1)]) ∧
    TriangleQueryResilienceFeasible (coverInstance 2 0 [(0, 1)])) := by
  rw [coverInstance_iff (by decide) (by decide) (by simp)]
  simp

-- With no edges the query is initially false, regardless of the budget.
example (k : ℕ) : ¬ TriangleQueryResilienceFeasible (coverInstance 1 k []) := by
  simp [TriangleQueryResilienceFeasible, satisfies_iff, database, coverInstance]

end CSLibExtTest.Complexity.NPComplete.TriangleQueryResilience
