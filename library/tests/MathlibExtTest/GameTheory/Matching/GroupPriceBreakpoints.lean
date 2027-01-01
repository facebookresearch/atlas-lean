/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.GroupPriceBreakpoints
import Mathlib.Tactic

open MathlibExt.GameTheory.GroupPriceBreakpoints

example : ∀ s : ℝ, 0 ≤ s → change 1 (fun i : Bool => if i then 4 else 2) 3 ≤
    change 1 (fun i : Bool => if i then 4 else 2) s := by
  rw [optimal _ _ _ (by norm_num)]; norm_num [Finset.filter_insert]
