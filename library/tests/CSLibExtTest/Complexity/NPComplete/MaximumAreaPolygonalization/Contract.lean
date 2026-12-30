/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Contract
import Mathlib.Tactic.NormNum

/-!
# Collapsing a repeated label

Two nearby columns have the same label. The third has a different
label. The budget covers one change of label but excludes two.
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization
open Boundary

private noncomputable def label (p : ℝ × ℝ) := decide (1 < p.1)

private noncomputable def col (x : ℝ) := ((x, (1 : ℝ)), (x, (0 : ℝ)))

example : Spans (· ≠ ·) (label (col 0).1) := by
  apply contract (lab := label) (p := col 0) (ps := [col 1, col 4]) (δ := 6) (t := 8)
  · norm_num [cost, toll, col, turn_eq, term]
  · norm_num
  · norm_num
  · intro j
    cases j
    · exact ⟨col 0, by simp, by norm_num [col, label]⟩
    · exact ⟨col 4, by simp, by norm_num [col, label]⟩
  · intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      norm_num [label, col, toll, turn_eq, term]

example : cost (col 0) [col 4, col 1] > 8 := by
  norm_num [cost, col, toll, turn_eq, term]
