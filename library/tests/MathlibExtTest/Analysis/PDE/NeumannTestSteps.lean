/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannTestSteps

/-!
# One cell with zero terminal datum

Check the temporal sign and the later endpoint in the grid identity.
-/

open Set
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder Neumann

private noncomputable def grid : Grid 1 := ⟨1, 1, one_pos, by norm_num⟩

example {U : Set (E 3)} {ψ : E 3 × ℝ → ℝ} (h : IsSpaceTimeTestFunction (univ ×ˢ Ioi 0) ψ)
    (v : ScalarL2 U) :
    ⟪grid.block 0 v, jointD U 1 h (0, 1)⟫ = ⟪v, test U (section_test h 1)⟫ := by
  simpa [Grid.piece, grid, Grid.time] using
    grid.time_identity h (fun i => if i = 0 then 0 else v)
