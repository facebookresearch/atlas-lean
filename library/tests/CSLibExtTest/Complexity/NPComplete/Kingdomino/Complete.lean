/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Kingdomino.Complete

open MetaMathlibExt.Complexity.NPComplete.Kingdomino Reduction

/-- The instance of the three-vertex triangle is feasible. -/
example : KingdominoFeasible (instanceOf 3 [(0, 1), (1, 2), (2, 0)]) := by
  apply feasible_of_coloring (fun i => ⟨i % 3, Nat.mod_lt _ (by decide)⟩)
  decide
