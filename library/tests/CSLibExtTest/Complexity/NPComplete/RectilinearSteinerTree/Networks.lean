/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Networks

open MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree

-- Two copies of one edge and a loop still certify feasibility, with a negative coordinate.
example : RectilinearSteinerTreeFeasible ([((0, 1), (0, 0)), ((0, 0), (0, 0))], 2) := by
  refine feasible_of_ranked [1, 1, 0] (0, 0) (fun t : ℕ ↦ (-(t : ℤ), 0))
    (fun _ ↦ (0, 0)) id ?_ (fun _ _ ↦ Or.inl rfl) ?_
  · intro v h
    simp [points, toInt] at h
    rcases h with rfl | rfl <;> simp
  · decide
