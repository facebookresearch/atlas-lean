/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Pairs
import Mathlib.Tactic.NormNum

/-!
# A unit square with vertical pairs

Both possible triangulations cost two units of doubled area.
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Boundary

private noncomputable def mate (p : ℝ × ℝ) : ℝ × ℝ := (p.1, 1 - p.2)

private theorem cheap : Paired mate 2 [(0, 1), (0, 0), (1, 1), (1, 0)] := by
  intro x hx y hy z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;> norm_num [Mates, mate, turn_eq, term]

example : cost ((0, 1), (0, 0)) [((1, 1), (1, 0))] = 2 := by
  norm_num [cost, toll, turn_eq, term]

example : ∃ ps, [(1, 1), (1, 0)] = rails ps ∧ (∀ p ∈ ps, Mates mate p.1 p.2) ∧
    cost ((0, 1), (0, 0)) ps ≤ -area (0, 1) [(1, 1), (1, 0)] (0, 0) := by
  have h : Fill (-1) (0, 1) [(1, 1), (1, 0)] (0, 0) := by
    apply Fill.split (l := []) (b := (1, 1)) (r := [(1, 0)]) (.nil _ _)
    · exact Fill.split (.nil _ _) (.nil _ _) (by norm_num [turn_eq, term])
    · norm_num [turn_eq, term]
  exact h.pairs (by norm_num [Mates, mate]) (by decide) (by simp) cheap
    (by norm_num [area, path, total, term])

example {x y : (ℝ × ℝ) × (ℝ × ℝ)} :
    rails [x, y] = [x.1, y.1, y.2, x.2] := rfl
