/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PooledDitherWidthTiebreak
import Mathlib.Tactic

open InformationTheory

-- A noncentral width can have optimum worst-case error but strictly higher mean error.
example (w : ℝ) (bad : w ≠ 1/2) :
    let mean := fun t : ℝ => 1/3 + (2/3)^2*(1-(1-(1/4))*2*t/3)-(2/3)*(1-t^2/3)
    mean (1/2)<mean w := by
  have h := pooled_dither_width_tiebreak 4 (1/10) (by constructor <;> norm_num)
  have q := (h.2.2.2.2.2 w).1
  norm_num [Real.sqrt_div] at q ⊢
  nlinarith only [q,sq_pos_of_ne_zero (sub_ne_zero.mpr bad)]
