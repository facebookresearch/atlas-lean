/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauEdges

open Complex MetaMathlibExt

-- The pole can approach the real segment from either side.
example : ∃ C : ℝ, ∀ ε : ℝ, ε ≠ 0 →
    ‖∫ t : ℝ in (-1)..1, (2 : ℂ) ^ (t : ℂ) / (t - ε * I)‖ ≤ C := by
  obtain ⟨C, h⟩ := exists_norm_integral_cpow_div_sub_le (x := 2) (by norm_num) (-1) 1
  exact ⟨C, fun ε he ↦ by simpa using h 0 (ε * I) (by simp) (by simp) (by simpa using he.symm)⟩
