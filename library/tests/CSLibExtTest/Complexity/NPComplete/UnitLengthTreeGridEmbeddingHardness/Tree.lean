/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitLengthTreeGridEmbeddingHardness.Tree

open MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.Comb Vertex

open MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding

example : WellFormed (Table.mk 0 0 fun _ _ _ => false).tree :=
  Table.wellFormed _

example (t : Table) : UnitLengthTreeGridEmbeddingFeasible t.tree ↔ Nonempty (Drawing t) :=
  ⟨t.drawing, fun ⟨d⟩ => t.feasible d⟩

example : Step (1, 0) (1, -1) ∧ ¬Step (1, 0) (2, -1) := by
  unfold Step
  decide
