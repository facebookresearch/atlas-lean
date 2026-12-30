/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Pocket
import Mathlib.Tactic.NormNum

/-!
# Cutting and reversing a triangular boundary
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Boundary

private noncomputable def triangle : List (ℝ × ℝ) := [(0, 0), (0, 1), (2, 0)]

example : total (edges triangle) = -2 := by
  norm_num [triangle, edges_cons, path, total, term]

example : total (edges (triangle.rotate 2)) = -2 := by
  unfold total
  rw [((rotate triangle 2).map term).sum_eq]
  norm_num [triangle, edges_cons, path, term]

example : total (edges [(0, 0), (2, 0), (0, 1)]) = 2 := by
  norm_num [edges_cons, path, total, term]
