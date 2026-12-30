/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitLengthTreeGridEmbeddingHardness.Rigid

open MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.Comb Vertex

example (t : Table) (d : Drawing t) :
    ∃ e : Drawing t, ∀ r < t.m + 2,
      e.pos (hub (t.n + 1) false r) = ((station (t.n + 1) : ℤ), (r : ℤ) + 2) := by
  obtain ⟨e, hl, he⟩ := d.orient
  exact ⟨e, e.rod hl (by unfold Table.cols; omega) he⟩
