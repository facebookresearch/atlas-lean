/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TriangularQuantileChord
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Both laws have unit support width and peak height two. Check the actual two tail
-- areas of each triangular density, not just their projected gaps.
example :
    let tails := fun (u v : ℚ) => let l := -(3/10)*u
      ((0-l)^2/u^2,(l+1-67/130)^2/v^2,u^2+v^2)
    tails (5/13) (12/13)=(9/100,16/100,1) ∧
      tails (253/325) (204/325)=(9/100,16/100,1) ∧
      (5/13:ℚ)≠253/325 ∧ (12/13:ℚ)≠204/325 := by
  intro tails; norm_num [tails]
