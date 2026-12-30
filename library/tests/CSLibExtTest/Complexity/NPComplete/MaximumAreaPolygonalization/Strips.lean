/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Strips
import Mathlib.Tactic.NormNum

/-!
# Two adjacent unit strips

Check the common side, the remote end edge, and the signed area of the
two rectangles together.
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Boundary

private noncomputable def col (x : ℝ) := ((x, (1 : ℝ)), (x, (0 : ℝ)))

private theorem chain : Strips (col 0) [col 1, col 2] := by
  rw [Strips, Strips, Strips]
  refine ⟨by norm_num [Link, Ahead, turn_eq, term, col],
    ⟨by norm_num [Link, Ahead, turn_eq, term, col], trivial, by simp⟩, ?_⟩
  intro r rs he
  obtain ⟨rfl, rfl⟩ := List.cons.inj he
  intro e he f hf
  have hf' : f = col 2 := List.mem_singleton.mp hf
  rw [hf']
  apply separated_segments (p := (col (3 / 2)).swap)
  · simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> norm_num [Ahead, turn_eq, term, col]
  · norm_num [Ahead, turn_eq, term, col]

example : Clear (path (0, 1) (rails [col 1, col 2]) (0, 0)) := chain.clear

example : total (edges ((0, 0) :: (0, 1) :: rails [col 1, col 2])) = -4 := by
  change total (edges ((col 0).2 :: (col 0).1 :: rails [col 1, col 2])) = -4
  rw [chain.area]
  norm_num [col, cost, toll, turn_eq, term]

example : ¬ Link (col 1) (col 0) := by norm_num [Link, Ahead, turn_eq, term, col]
