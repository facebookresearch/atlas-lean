/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlockAverageCovarianceInversion
import Mathlib.Tactic

open Finset Real InformationTheory

-- Even-length blocks do not hide negative dependence: a geometric coefficient
-- -1/2 and signal variance 4 give adjacent-block covariance -1/8.
example : let C := fun h : ℕ => (4:ℝ)/2^2 *
      (∑ i ∈ range 2, ∑ j ∈ range 2, (-1/2:ℝ)^((h+1)*2+j-i))
    C 0 = -1/8 ∧ C 1 / C 0 = 1/4 := by
  intro C
  have h := block_average_covariance_inversion 1 (-1/2) 4 1
    (by norm_num) (by norm_num) (by norm_num)
  have a := h.1 0; have b := h.1 1
  change C 0 = _ at a; change C 1 = _ at b
  rw [a,b]; norm_num [sum_range_succ]
