/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitLengthTreeGridEmbeddingHardness.Coordinates

open MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.Comb Vertex

open MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding

example : UnitLengthTreeGridEmbeddingFeasible (Table.mk 0 0 fun _ _ _ => false).tree := by
  apply Table.sat_feasible
  exact ⟨fun _ => false, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩

example : UnitLengthTreeGridEmbeddingFeasible (Table.mk 1 1 fun _ b _ => b).tree := by
  apply Table.sat_feasible
  exact ⟨fun _ => true, fun _ _ => ⟨0, by decide, rfl⟩⟩
