/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Grid

open MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

example : (202, 330) ∈ chunk 1 2 [] 0 0 :=
  mem_chunk.mpr (.inr (.inl ⟨by decide, false, rfl, rfl⟩))

example : (177, 351) ∈ chunk 2 1 [] 0 0 :=
  mem_chunk.mpr (.inr (.inr ⟨by decide, true, rfl, rfl⟩))

example : (grid 2 0 []).2.1 = [] := by simp [grid, board]
