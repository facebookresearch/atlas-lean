/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.ChildWidths
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.BoundedTernary.Cylinder

-- The second 1 gives equality in the lower bound.
example : ((start 0).child 0).width / 3 = (((start 0).child 0).child 0).width := by
  exact le_antisymm (first_width _) (by norm_num [start, child, width])

example (m : ℕ) : ∑ j ∈ Finset.range m, 1 / (((j : ℝ) + 1) * (j + 1 + 1)) ≤ 1 := by
  simpa [child, width, start] using (start 0).sum_width m
