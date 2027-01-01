/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitLengthTreeGridEmbeddingHardness.Frame

open MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.Comb Vertex

private def table : Table := ⟨1, 1, fun _ b _ => b⟩

example : table.parent (flag 1 false 0 false) = leaf 1 false 1 false := rfl

example : table.parent (flag 1 true 0 false) = tooth (table.spare 1 true 0 false) true := rfl

example : table.parent (flag 3 true 0 true) = leaf 3 true 1 true := rfl

example : table.tree.2.length = table.size := by
  have h := congrArg List.length table.labels
  simpa [Table.tree] using h
