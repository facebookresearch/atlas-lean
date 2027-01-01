/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.CrossingBound

/-! # The bound with exponent seven fourths on sets of square cardinality -/

namespace MathlibExt.Geometry.MotionIncidences

example : ∃ C : ℝ, ∀ (S : Finset Line) (n : ℕ), S.card = n ^ 2 →
    ((edges S).card : ℝ) ≤ C * (n : ℝ) ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨C, _, h⟩ := crossing_bound (p := 3 / 4) (by norm_num)
  refine ⟨C, fun S n hn => (h S).trans ?_⟩
  rw [hn, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity : 0 ≤ (n : ℝ))]
  norm_num

end MathlibExt.Geometry.MotionIncidences
