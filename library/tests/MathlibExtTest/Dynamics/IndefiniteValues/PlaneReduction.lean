/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.PlaneReduction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # A shear of the square lattice -/

namespace MathlibExt.Dynamics.IndefiniteValues

example : ∃ i j k l : ℤ, i * l - j * k = 1 ∧
    lengthSq 1 11 0 1 i j ≤ 4 ∧ lengthSq 1 11 0 1 k l ≤ 4 := by
  have h : Thick 1 1 11 0 1 := by
    intro m n hmn
    by_cases hn : n = 0
    · have hm : (1 : ℝ) ≤ |(m : ℝ)| := by
        exact_mod_cast Int.one_le_abs (hmn.resolve_right (by simp [hn]))
      simp [lengthSq, coord, hn]
      nlinarith [sq_abs (m : ℝ)]
    · have hn' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      simp [lengthSq, coord]
      nlinarith [sq_abs (n : ℝ), sq_nonneg ((m : ℝ) + 11 * n)]
  simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using (reduce_plane (by norm_num) h).2

end MathlibExt.Dynamics.IndefiniteValues
