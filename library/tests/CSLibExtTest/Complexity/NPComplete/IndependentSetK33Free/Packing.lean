/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Packing

open MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

open MetaMathlibExt.Complexity.NPComplete.TriangleFreeIndependentSet

example (m : ℕ) (bits : List Bool) : TriangleFreeIndependentSetFeasible (grid m 0 bits) := by
  apply packing_iff.mpr
  exact ⟨fun _ => false, by simp [Free, grid, board], by simp⟩

example (s : ℕ → Bool) (h : Free 1 2 [] s) (hx : s 202) : ¬ s 330 :=
  h 202 330 (mem_board.mpr ⟨0, by decide, 0, by decide, mem_chunk.mpr
    (.inr (.inl ⟨by decide, false, rfl, rfl⟩))⟩) hx
