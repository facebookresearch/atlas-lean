/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.TransverseProjection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Transverse bounds on the two sign sheets -/

namespace MathlibExt.Dynamics.IndefiniteValues

example : ∃ a b : ℝ, a ^ 2 - b ^ 2 = 1 ∧ Thick (1 / 2) a b b a := by
  rcases transverse_projection (q := -1) (δ := 1 / 2) (y := 1) (Y := 0) (t := 0) (T := 1)
    (by norm_num) (by norm_num) 0 0 with ⟨a, b, he, hh⟩ | ⟨h, _⟩
  · exact ⟨a, b, by linarith, by simpa using hh⟩
  · norm_num at h

example : ∃ r m n : ℤ, -3 ≤ adapted 1 0 0 (1 / 4) 0 0 4 r m n ∧
    adapted 1 0 0 (1 / 4) 0 0 4 r m n < 0 := by
  rcases transverse_projection (q := 1) (δ := 1 / 2) (y := 1 / 4) (Y := 0) (t := 0) (T := 4)
    (by norm_num) (by norm_num) 0 0 with ⟨a, b, he, hh⟩ | ⟨_, h⟩
  · have hs := hh 1 0 (by simp)
    norm_num [lengthSq, coord] at hs
    linarith
  · norm_num at h ⊢
    exact h

example : 2 * (3 : ℝ) * 4 - 5 ^ 2 = -2 * (3 + (4 - -2 * 3 / 2) / -2) ^ 2 -
    (5 ^ 2 + (4 - -2 * 3 / 2) ^ 2 / -2) := projected _ _ _ _ (by norm_num)

end MathlibExt.Dynamics.IndefiniteValues
