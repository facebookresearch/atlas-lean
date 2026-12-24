/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.WeightedJacobiSmoothing
import Mathlib.Tactic.NormNum

/-!
# Tests for weighted Jacobi smoothing

The examples apply `Matrix.dirichletStencil1D_weightedJacobi_smoothing` to small grids: the
upper-half bound for the weight $2/3$ on three interior points, the equal sizes of the extreme
plain Jacobi eigenvalues on four interior points, as in Figure 6.8 of Strang's Section 6.2, and
the largest damping factor $1/2$ of the weight $1/2$ over the upper half of the frequencies.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Numerical.WeightedJacobiSmoothing

open Matrix Real Set

-- On three interior points, the weight `2 / 3` damps the modes `j = 2` and `j = 3` by at most
-- `1 / 3`.
example : |1 - 2 / 3 + 2 / 3 * cos (2 * π / (3 + 1))| ≤ 1 / 3 ∧
    |1 - 2 / 3 + 2 / 3 * cos (3 * π / (3 + 1))| ≤ 1 / 3 := by
  obtain ⟨-, -, -, -, h, -⟩ := dirichletStencil1D_weightedJacobi_smoothing 3 (by norm_num) 1
    ⟨one_pos, le_rfl⟩
  exact ⟨by exact_mod_cast h 2 (by norm_num) (by norm_num),
    by exact_mod_cast h 3 (by norm_num) (by norm_num)⟩

-- On four interior points, plain Jacobi has eigenvalues `cos (j π / 5)`, and the extreme ones
-- have the same size.
example : |cos (4 * π / (4 + 1))| = |cos (1 * π / (4 + 1))| := by
  obtain ⟨-, -, -, -, -, -, -, -, h₁, h₂⟩ := dirichletStencil1D_weightedJacobi_smoothing 4
    (by norm_num) 1 ⟨one_pos, le_rfl⟩
  have e₄ := h₁ 4
  have e₁ := h₁ 1
  push_cast at e₄ e₁ h₂
  rw [← e₄, ← e₁]
  exact h₂

-- For the weight `1 / 2`, the largest damping factor over `[π / 2, π]` is `1 / 2`.
example : IsGreatest ((fun φ => |1 - 1 / 2 + 1 / 2 * cos φ|) '' Icc (π / 2) π) (1 / 2) := by
  obtain ⟨-, -, -, -, -, h, -⟩ := dirichletStencil1D_weightedJacobi_smoothing 1 le_rfl (1 / 2)
    ⟨by norm_num, by norm_num⟩
  convert h using 1
  norm_num

end MathlibExtTest.Analysis.Numerical.WeightedJacobiSmoothing
