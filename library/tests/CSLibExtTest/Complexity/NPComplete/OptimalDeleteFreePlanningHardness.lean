/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.OptimalDeleteFreePlanningHardness
import CSLibExt.Computability.Complexity.Karp.Clique

/-! # Tests for the reduction to delete-free planning -/

namespace MetaMathlibExt.Complexity.NPComplete.OptimalDeleteFreePlanning

open BitstringEncoding Cslib.Complexity.Karp

-- Incomplete header, short adjacency table, and oversized exact cover.
example : convert [true] = [] := by decide
example : convert (encodeKG 1 2 []) = [] := by decide
example : convert (encodeKG 1 0 []) = [] := by decide

-- A valid empty graph has no goals. A single action covers both edges of a path.
example : convert (encodeKG 0 0 []) = bitEncode (planning 2 [] 0) := by decide
example : convert (encodeKG 1 2 [true]) = bitEncode (planning 6 [(0, 1)] 1) := by decide

example : OptimalDeleteFreePlanningFeasible (planning 3 [(0, 1), (1, 2)] 1) := by
  exact ⟨[⟨1, by decide⟩], by decide, {0, 1}, by decide, by decide⟩

example : ¬ OptimalDeleteFreePlanningFeasible (planning 2 [(0, 1)] 0) := by
  rw [planning_iff _ (by decide)]
  simp

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec optimalDeleteFreePlanningDec :=
  satDec_polyManyOneRed_optimalDeleteFreePlanning

end MetaMathlibExt.Complexity.NPComplete.OptimalDeleteFreePlanning
