/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.RunWeights
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.BoundedTernary.Cylinder

-- Equality at the width threshold counts a new one.
example : (start 2).advance 1 3 0 = 4 ∧ (start 2).advance 1 3 1 = 0 ∧
    (start 2).advance 2 3 0 = 0 := by
  norm_num [advance, width, start]
