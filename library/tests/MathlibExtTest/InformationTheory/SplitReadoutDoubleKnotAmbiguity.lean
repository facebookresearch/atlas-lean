/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SplitReadoutDoubleKnotAmbiguity
import Mathlib.Tactic

open InformationTheory

-- Variance four and left distances one and three require an endpoint a quarter
-- unit above the mean to attain doubled-area difference two.
example (s : ℝ) : let F := fun b : ℝ =>
      (4*(max 0 (s+b))^2+(max 0 (b*s-4))^2)/(4+b^2)
    |F 3-F 1|=2 ↔ s=1/4 := by
  intro F
  have h := (split_readout_double_knot_ambiguity 4 1 3 (by norm_num) (by norm_num)
    (by norm_num) s).2
  convert h using 1 <;> norm_num [F]
