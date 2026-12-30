/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TriangleRamseyMinimal.Budgets
import Mathlib.Tactic.NormNum

namespace MathlibExt.Combinatorics.TriangleRamseyMinimal.Scale

example (s : Scale) :
    line s.steps 0 (s.d / 3) (s.slope 40) (3 * s.n / s.N) (s.unit 125) ≤ 4 * s.d :=
  s.mixed_limit le_rfl

example (s : Scale) : s.target 0 ≤ 0 := by
  have hp : 0 ≤ s.p := (div_pos s.d_pos s.n_pos).le
  simpa [target] using div_nonneg (mul_nonneg hp (sq_nonneg (s.k : ℝ)))
    (show (0 : ℝ) ≤ 200 by norm_num)

example (s : Scale) : s.target 0 ≤ s.target s.steps := by
  have hN := s.N_pos
  rw [target, target, Nat.cast_zero, zero_mul]
  exact sub_le_sub_right (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _)
    (mul_pos (by norm_num) hN).le)) _

end MathlibExt.Combinatorics.TriangleRamseyMinimal.Scale
