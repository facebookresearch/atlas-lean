/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.AllenCahnFront
import Mathlib.Tactic.NormNum

@[expose] public section

open AllenCahn

-- The critical curvature makes the residual vanish along the entire front.
example (a s : ℝ) : deriv (deriv (front (1/4) a)) s + 2 * deriv (front (1/4) a) s +
    reaction (1/4) 2 (front (1/4) a s) = 0 := by
  rw [front_residual (by norm_num)]
  norm_num

-- The opposite sign cannot be classified as a supersolution.
example (a s : ℝ) : ¬ (deriv (deriv (front 1 a)) s + 2 * deriv (front 1 a) s +
    reaction 1 3 (front 1 a s) ≤ 0) := by
  rw [front_residual_nonpos_iff one_pos]
  norm_num
