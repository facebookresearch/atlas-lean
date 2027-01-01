/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.Geometry.EuclideanMST

namespace Cslib.Algorithms.Lean.Geometry.EuclideanMST

open Cslib.Algorithms.Lean.MinimumSpanningTree (IsMinimumSpanningTree)
open MathlibExt.Geometry.SteinerRatio

-- A single planar site already spans itself.
example : IsMinimumSpanningTree ((costs 2).completeEdgeWeight ({0} : Finset Plane)) ⊥ := by
  classical
  rw [isMinimumSpanningTree_iff (by decide) (Finset.singleton_nonempty _)]
  refine ⟨SimpleGraph.IsTree.of_subsingleton, fun U _ => ?_⟩
  exact le_of_eq (congrArg length (Subsingleton.elim _ U))

-- The edge from a unit basis vector to the origin has length one.
example : ((costs 2).edgeCost s(EuclideanSpace.single (0 : Fin 2) (1 : ℝ), 0) : ℝ) = 1 := by
  rw [edgeCost_eq_norm, sub_zero]
  simp

end Cslib.Algorithms.Lean.Geometry.EuclideanMST
