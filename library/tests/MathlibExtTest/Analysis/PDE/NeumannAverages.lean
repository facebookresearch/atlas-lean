/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannAverages

/-!
# Cell averages of reconstructed data

Averaging the reconstructed field recovers each spatial datum on the grid.
-/

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

example {U : Set (E 3)} {T : ℝ} (G : Grid T) {i : ℕ} (hi : i < G.count)
    (v w : ℕ → ScalarL2 U) :
    G.average i (G.piece v - G.piece w) = v i - w i := by
  rw [G.piece_sub, G.average_piece hi]
