/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitLengthTreeGridEmbeddingHardness.Flags

open MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.Comb Vertex

open MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding

example : ¬UnitLengthTreeGridEmbeddingFeasible (Table.mk 1 1 fun _ _ _ => false).tree := by
  intro h
  obtain ⟨d⟩ := Table.drawing _ h
  obtain ⟨a, ha⟩ := d.sat
  obtain ⟨i, _, hi⟩ := ha 0 (by decide)
  cases hi
