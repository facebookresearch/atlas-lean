/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannTimeGrid

/-!
# A two-cell terminal grid

At the midpoint it is the earlier cell that contains the time. Both cells
contribute equal weights in the squared norm.
-/

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

private noncomputable def grid : Grid 1 := ⟨2, 1 / 2, by norm_num, by norm_num⟩

example : (1 / 2 : ℝ) ∉ grid.cell 0 ∧ (1 / 2 : ℝ) ∈ grid.cell 1 := by
  norm_num [Grid.cell, Grid.time, grid]

example {U : Set (E 3)} (v : ℕ → ScalarL2 U) :
    ‖grid.piece v‖ ^ 2 = (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) / 2 := by
  rw [Grid.norm_piece_sq]
  simp [grid, Finset.sum_range_succ]
  ring
