/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.ZetaDisks
import Mathlib.Tactic.NormNum

/-! # Tests at the center and on the line of absolute convergence -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments Complex

example : ‖riemannZeta (2 + (32 : ℂ) * I)‖ ≤ 128 ^ 2 := by
  have h := zeta_disk_bounds (T := 128) (v := 32) (s := 2 + (32 : ℂ) * I)
    le_rfl (by norm_num) (by norm_num) (by norm_num [Metric.mem_closedBall])
  exact h.2.2.2

example (t : ℝ) : riemannZeta (2 + t * I) ≠ 0 := by
  obtain ⟨C, _, h⟩ := exists_zeta_bounds (b := 2) (by norm_num)
  have h' := (h (2 + t * I) (by simp)).1
  intro he
  norm_num [he] at h'

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
