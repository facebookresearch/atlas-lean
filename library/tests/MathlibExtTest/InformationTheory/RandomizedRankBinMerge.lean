/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RandomizedRankBinMerge
import Mathlib.Tactic

open MeasureTheory InformationTheory

-- When both exterior discrepancies are 1/8, the best midpoint discrepancy over
-- [−1/8,1/8] in this normalized quadratic is −1/16, not zero or the straight-line value 1/8.
example (z : ℝ) (hz : z∈Set.Icc (-1/8:ℝ) (1/8)) :
    let cell := fun w u v : ℝ => w*(∫ t in (0:ℝ)..1,((1-t)*u+t*v)^2)
    let F := fun b : ℝ => cell (1/2) (1/8) b+cell (1/2) b (1/8)-cell 1 (1/8) (1/8)
    F (-1/16)=F z ↔ z= -1/16 := by
  intro cell F
  have h := (randomized_rank_bin_merge 1 (1/2) (1/8) z (1/8) (by norm_num)).2.2.2.2.2.1
    (-1/8) (1/8) (by norm_num)
  have e := (h.2 z hz).2
  convert e using 1 <;> norm_num [cell,F]
