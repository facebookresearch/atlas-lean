/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BottomRankSizeShrinkage
import Mathlib.Tactic

open MeasureTheory InformationTheory

-- Fourth rank, six items with independent readings, continuous and uniform on (0,1): the
-- minimax report 2/U has relative risk 2/9.
example : (∫ u in (0:ℝ)..1, u*(1-u)^2*(2-6*u)^2) /
    (36*(∫ u in (0:ℝ)..1, u^3*(1-u)^2)) = 2/9 := by
  have e := (bottom_rank_size_shrinkage 1).2.1 2 2
  norm_num at e ⊢
  exact e
