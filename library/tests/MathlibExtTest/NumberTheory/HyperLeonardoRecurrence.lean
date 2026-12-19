/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperLeonardoRecurrence

namespace MetaMathlibExt

-- At order zero the correction term is `1`: the recurrence is the Leonardo recurrence.
example (n : ℕ) :
    hyperLeonardo 0 (n + 2) = hyperLeonardo 0 (n + 1) + hyperLeonardo 0 n + 1 := by
  have h := (hyperLeonardo_recurrence 0).1 n
  simp at h
  linarith

-- At order one the sum over `1 ≤ j ≤ r - 1` is empty and the correction term is `1 + (n + 1)`.
example (n : ℕ) :
    hyperLeonardo 1 (n + 2) = hyperLeonardo 1 (n + 1) + hyperLeonardo 1 n + n + 2 := by
  have h := (hyperLeonardo_recurrence 1).1 n
  simp at h
  linarith

-- Order three: `Le^{(3)}_0 = 1`, `Le^{(3)}_1 = 4`, and at `n = 2` the correction term is
-- `3 + C(5, 3) + 1 * C(4, 2) + 2 * C(3, 1) = 25`, so `Le^{(3)}_4 = 30 + 12 + 25 = 67`.
example : hyperLeonardo 3 0 = 1 ∧ hyperLeonardo 3 1 = 4 ∧ hyperLeonardo 3 4 = 67 := by
  obtain ⟨h, h₀, h₁⟩ := hyperLeonardo_recurrence 3
  exact ⟨h₀, h₁, h 2⟩

end MetaMathlibExt
