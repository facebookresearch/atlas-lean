/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Lattice

open MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree

-- The two terminals have a negative ordinate, and filling their gap uses one extra site.
example : RectilinearSteinerTreeFeasible
    ([((0, 1), (0, 2)), ((1, 0), (0, 2))], 2) := by
  apply (feasible_iff_joined (by decide)).mpr
  refine ⟨{(-1, -2), (0, -2), (1, -2)}, by decide, ?_, by decide⟩
  intro p st
  have left := st (-1, -2) (by decide) (0, -2) (by decide) (by decide)
  have right := st (1, -2) (by decide) (0, -2) (by decide) (by decide)
  simp [left, right]
