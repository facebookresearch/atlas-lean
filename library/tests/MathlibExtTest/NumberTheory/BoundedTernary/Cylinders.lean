/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.Cylinders
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.BoundedTernary.Cylinder

-- The child for partial quotient 3 covers the interval between 1/4 and 1/3.
example : ((start 0).child 2).width = 1 / 12 ∧ (start 0).Contains (2 / 7) := by
  refine ⟨by norm_num [width, child, start], contains_of_child _ (k := 2) ?_⟩
  exact ⟨1 / 2, by norm_num, by norm_num, by norm_num [child, start]⟩
