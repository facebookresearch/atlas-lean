/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Robustness.ReluTriangleProgram

namespace CSLibExtTest.MachineLearning.Robustness.ReluTriangleProgram

open Cslib.MachineLearning.Robustness.ReluTriangleProgram

noncomputable section

example : Triangle (-2) 0 (-1) 0 := by norm_num [Triangle]
example : ¬ Triangle (-2) 0 (-1) (-1) := by norm_num [Triangle]
example : Triangle 0 3 2 2 := by norm_num [Triangle]
example : Triangle (-1) 1 0 (1 / 2) := by norm_num [Triangle]
example : ¬ Triangle (-1) 1 0 (3 / 4) := by norm_num [Triangle]
example : ¬ Triangle (-1) 1 2 2 := by norm_num [Triangle]

-- A hidden bias of 2 followed by multiplication by -1 gives output -2.
private def net : Model (fun _ => 1) 0 where
  width_pos _ _ := zero_lt_one
  W i := Matrix.of fun _ _ => if i.val = 0 then 0 else -1
  b i _ := if i.val = 0 then 2 else 0
  K := {0}
  nonempty := Set.singleton_nonempty _
  compact := isCompact_singleton
  convex := convex_singleton _
  c _ := 1

private def bounds : Bounds net where
  lower _ _ := 2
  upper _ _ := 2
  ordered _ := le_rfl
  sound v hv i j := by
    have hi : i = 0 := by omega
    rw [hv.2.1, hi]
    norm_num [Model.preact, net, Matrix.mulVec, dotProduct]

example : output (net.forwardValues 0) 0 = -2 := by
  rw [Model.output_forwardValues]
  norm_num [net, Cslib.MachineLearning.Backpropagation.Net.forward, Model.toNet,
    Matrix.mulVec, dotProduct]

example : FiniteHalfspaces bounds.Feasible := by
  apply bounds.finiteHalfspaces
  simpa only [net, Set.Icc_self] using finiteHalfspaces_box (0 : Fin 1 → ℝ) 0

private theorem value_eq {v} (hv : bounds.Feasible v) : net.objective v = -2 := by
  have h := hv.2.2 0 0
  rw [hv.2.1] at h
  norm_num [bounds, net, Triangle, Model.preact, Matrix.mulVec, dotProduct] at h
  change net.c ⬝ᵥ v.2 (Fin.last 1) = -2
  rw [hv.2.1]
  norm_num [net, Model.preact, Matrix.mulVec, dotProduct]
  exact h

example : bounds.IsMinimum (-2) := by
  obtain ⟨r, ⟨⟨v, hv, rfl⟩, h⟩⟩ := bounds.exists_minimum
  rw [← value_eq hv]
  exact ⟨⟨v, hv, rfl⟩, h⟩

end

end CSLibExtTest.MachineLearning.Robustness.ReluTriangleProgram
