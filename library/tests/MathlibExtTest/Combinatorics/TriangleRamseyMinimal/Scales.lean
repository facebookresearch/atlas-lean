/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TriangleRamseyMinimal.Scales

namespace MathlibExt.Combinatorics.TriangleRamseyMinimal.Scale

example (s : Scale) : s.q 0 = 1 := pow_zero _

example (s : Scale) (i : ℕ) : s.q (i + 1) < s.q i := by
  rw [q, pow_succ]
  exact mul_lt_of_lt_one_right (s.q_pos i) (sub_lt_self _ s.rate_pos)

example (s : Scale) : 1 / (s.m : ℝ) ≤ s.q s.steps := s.q_lower le_rfl

example (s : Scale) : 10 ^ 5 * Real.log s.n ≤ (s.steps : ℝ) / s.N * s.k := by
  rw [s.steps_div]
  exact s.hits

end MathlibExt.Combinatorics.TriangleRamseyMinimal.Scale
